-- Prove2me | solution 2 for DirectedGlobalMincut.Sampling.flow_rounding_existence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:58:25.038274+00:00
-- url     : https://prove2.me/submissions/fef86e95-408b-4394-bb79-4d0e28d041a8

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace FR

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A]

noncomputable def frac (f : A → ℝ) : Finset A :=
  Finset.univ.filter (fun e => ((⌊f e⌋ : ℤ) : ℝ) ≠ f e)

lemma mem_frac {f : A → ℝ} {e : A} : e ∈ frac f ↔ ((⌊f e⌋ : ℤ) : ℝ) ≠ f e := by
  simp [frac]

lemma not_frac {f : A → ℝ} {e : A} (h : e ∉ frac f) : ((⌊f e⌋ : ℤ) : ℝ) = f e := by
  rw [mem_frac] at h; push Not at h; exact h

lemma balance_lin (H : Network V A) (f δ : A → ℝ) (t : ℝ) (v : V) :
    balance H (fun e => f e + t * δ e) v = balance H f v + t * balance H δ v := by
  unfold balance
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

lemma kernel_exists (H : Network V A) (f : A → ℝ) (hf : DemandFlow H f)
    (hF : (frac f).Nonempty) :
    ∃ δ : A → ℝ, δ ≠ 0 ∧ (∀ e, e ∉ frac f → δ e = 0) ∧ ∀ v, balance H δ v = 0 := by
  set F := frac f with hFdef
  have hFarcs : ∀ e ∈ F, e ∈ H.graph.arcs := by
    intro e he
    by_contra hna
    have := hf.2.1 e hna
    rw [hFdef, mem_frac, this] at he
    simp at he
  by_cases hloop : ∃ e ∈ F, H.graph.tail e = H.graph.head e
  · obtain ⟨e, he, hte⟩ := hloop
    refine ⟨fun a => if a = e then 1 else 0, ?_, ?_, ?_⟩
    · intro h
      have := congrFun h e
      simp at this
    · intro a ha
      have : a ≠ e := fun h => ha (h ▸ he)
      simp [this]
    · intro v
      unfold balance
      rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_filter]
      rw [hte]
      split_ifs <;> simp
  push Not at hloop

  set din : V → ℕ := fun v => (F.filter (fun e => H.graph.head e = v)).card with hdin
  set dout : V → ℕ := fun v => (F.filter (fun e => H.graph.tail e = v)).card with hdout
  by_cases hone : ∃ v, din v + dout v = 1
  · exfalso
    obtain ⟨v, hv⟩ := hone
    have hb := hf.2.2 v
    unfold balance at hb

    have split : ∀ (p : A → Prop) [DecidablePred p],
        ∑ e ∈ H.graph.arcs.filter p, f e =
          ∑ e ∈ F.filter p, f e + ∑ e ∈ (H.graph.arcs.filter p).filter (fun e => e ∉ F),
            ((⌊f e⌋ : ℤ) : ℝ) := by
      intro p _
      rw [← Finset.sum_filter_add_sum_filter_not (H.graph.arcs.filter p) (fun e => e ∈ F)]
      congr 1
      · apply Finset.sum_congr _ (fun _ _ => rfl)
        ext e; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨⟨hFarcs e h2, h1⟩, h2⟩
      · apply Finset.sum_congr rfl
        intro e he
        simp only [Finset.mem_filter] at he
        exact (not_frac he.2).symm
    rw [split, split] at hb
    have hint : ∃ z : ℤ, ∑ e ∈ F.filter (fun e => H.graph.head e = v), f e -
        ∑ e ∈ F.filter (fun e => H.graph.tail e = v), f e = z := by
      refine ⟨H.demand v - ∑ e ∈ (H.graph.arcs.filter (fun e => H.graph.head e = v)).filter
          (fun e => e ∉ F), ⌊f e⌋ + ∑ e ∈ (H.graph.arcs.filter (fun e => H.graph.tail e = v)).filter
          (fun e => e ∉ F), ⌊f e⌋, ?_⟩
      push_cast
      linarith
    obtain ⟨z, hz⟩ := hint
    rcases Nat.add_eq_one_iff.1 hv with ⟨h0, h1⟩ | ⟨h1, h0⟩
    swap
    · simp only [hdin, hdout] at h0 h1
      obtain ⟨e, he⟩ := Finset.card_eq_one.1 h1
      rw [Finset.card_eq_zero] at h0
      rw [he, h0, Finset.sum_singleton, Finset.sum_empty, sub_zero] at hz
      have heF : e ∈ F := by
        have : e ∈ F.filter (fun e => H.graph.head e = v) := by rw [he]; exact Finset.mem_singleton_self e
        exact (Finset.mem_filter.1 this).1
      rw [hFdef, mem_frac] at heF
      apply heF
      rw [hz, Int.floor_intCast]
    · simp only [hdin, hdout] at h0 h1
      obtain ⟨e, he⟩ := Finset.card_eq_one.1 h1
      rw [Finset.card_eq_zero] at h0
      rw [he, h0, Finset.sum_singleton, Finset.sum_empty, zero_sub] at hz
      have heF : e ∈ F := by
        have : e ∈ F.filter (fun e => H.graph.tail e = v) := by rw [he]; exact Finset.mem_singleton_self e
        exact (Finset.mem_filter.1 this).1
      rw [hFdef, mem_frac] at heF
      apply heF
      have : f e = ((-z : ℤ) : ℝ) := by push_cast; linarith
      rw [this, Int.floor_intCast]
  push Not at hone
  set VF := Finset.univ.filter (fun v => din v + dout v ≠ 0) with hVF
  have hdeg2 : ∀ v ∈ VF, 2 ≤ din v + dout v := by
    intro v hv
    simp only [hVF, Finset.mem_filter] at hv
    have := hone v; omega
  have hsumdeg : ∑ v, (din v + dout v) = 2 * F.card := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ v, din v = F.card := by
      simp only [hdin]
      exact (Finset.card_eq_sum_card_fiberwise (fun e _ => Finset.mem_univ (H.graph.head e))).symm
    have h2 : ∑ v, dout v = F.card := by
      simp only [hdout]
      exact (Finset.card_eq_sum_card_fiberwise (fun e _ => Finset.mem_univ (H.graph.tail e))).symm
    rw [h1, h2]; ring
  have hVFcard : VF.card ≤ F.card := by
    have : 2 * VF.card ≤ ∑ v ∈ VF, (din v + dout v) := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hdeg2
    have h2 : ∑ v ∈ VF, (din v + dout v) = ∑ v, (din v + dout v) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ hv
      simp only [hVF, Finset.mem_filter, not_and, not_not] at hv
      exact hv (Finset.mem_univ _)
    omega
  obtain ⟨e0, he0⟩ := hF
  have hv0 : H.graph.head e0 ∈ VF := by
    simp only [hVF, Finset.mem_filter, Finset.mem_univ, true_and]
    have : 0 < din (H.graph.head e0) :=
      Finset.card_pos.2 ⟨e0, Finset.mem_filter.2 ⟨he0, rfl⟩⟩
    omega
  set v0 := H.graph.head e0

  let L : (↥F → ℝ) →ₗ[ℝ] (↥(VF.erase v0) → ℝ) :=
    { toFun := fun x v => ∑ e : ↥F, ((if H.graph.head e.1 = v.1 then x e else 0) -
          (if H.graph.tail e.1 = v.1 then x e else 0))
      map_add' := by
        intro x y; funext v; simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro e _
        split_ifs <;> ring
      map_smul' := by
        intro c x; funext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _
        split_ifs <;> ring }
  have hlt : Module.finrank ℝ (↥(VF.erase v0) → ℝ) < Module.finrank ℝ (↥F → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_coe, Finset.card_erase_of_mem hv0]
    have : 0 < VF.card := Finset.card_pos.2 ⟨v0, hv0⟩
    omega
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := L) hlt
  obtain ⟨x, hxk, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker] at hxk
  refine ⟨fun e => if h : e ∈ F then x ⟨e, h⟩ else 0, ?_, ?_, ?_⟩
  · intro h
    apply hx0
    funext e
    have := congrFun h e.1
    simp only [dif_pos e.2] at this
    simpa using this
  · intro e he; simp [he]
  ·
    have hbal : ∀ v, balance H (fun e => if h : e ∈ F then x ⟨e, h⟩ else 0) v =
        ∑ e : ↥F, ((if H.graph.head e.1 = v then x e else 0) -
          (if H.graph.tail e.1 = v then x e else 0)) := by
      intro v
      unfold balance
      rw [Finset.sum_sub_distrib]
      have conv : ∀ (p : A → Prop) [DecidablePred p],
          ∑ e ∈ H.graph.arcs.filter p, (if h : e ∈ F then x ⟨e, h⟩ else 0) =
            ∑ e : ↥F, (if p e.1 then x e else 0) := by
        intro p _
        rw [← Finset.sum_filter_add_sum_filter_not (H.graph.arcs.filter p) (fun e => e ∈ F)]
        rw [Finset.sum_eq_zero (s := (H.graph.arcs.filter p).filter (fun e => e ∉ F))]
        · rw [add_zero]
          have hset : (H.graph.arcs.filter p).filter (fun e => e ∈ F) = F.filter p := by
            ext e
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h2, h1⟩
            · rintro ⟨h2, h1⟩; exact ⟨⟨hFarcs e h2, h1⟩, h2⟩
          rw [hset, Finset.sum_filter]
          have hR : ∑ e : ↥F, (if p e.1 then x e else 0) =
              ∑ e ∈ F, (if h : e ∈ F then (if p e then x ⟨e, h⟩ else 0) else 0) := by
            rw [← Finset.sum_coe_sort F]
            apply Finset.sum_congr rfl; intro e _; rw [dif_pos e.2]
          rw [hR]
          apply Finset.sum_congr rfl; intro e he
          rw [dif_pos he, dif_pos he]
        · intro e he; simp only [Finset.mem_filter] at he; rw [dif_neg he.2]
      rw [conv, conv, ← Finset.sum_sub_distrib]
    intro v
    rw [hbal]
    by_cases hvF : v ∈ VF
    · by_cases hv : v = v0
      ·
        have htot : ∑ u, ∑ e : ↥F, ((if H.graph.head e.1 = u then x e else 0) -
            (if H.graph.tail e.1 = u then x e else 0)) = 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_eq_zero; intro e _
          rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
          simp
        have hothers : ∀ u, u ≠ v0 → ∑ e : ↥F, ((if H.graph.head e.1 = u then x e else 0) -
            (if H.graph.tail e.1 = u then x e else 0)) = 0 := by
          intro u hu
          by_cases huF : u ∈ VF
          · have := congrFun hxk ⟨u, Finset.mem_erase.2 ⟨hu, huF⟩⟩
            simpa [L] using this
          · simp only [hVF, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at huF
            have hin : din u = 0 := by omega
            have hout : dout u = 0 := by omega
            apply Finset.sum_eq_zero; intro e _
            have h1 : H.graph.head e.1 ≠ u := by
              intro h
              have : e.1 ∈ F.filter (fun e => H.graph.head e = u) := Finset.mem_filter.2 ⟨e.2, h⟩
              rw [Finset.card_eq_zero.1 hin] at this; simp at this
            have h2 : H.graph.tail e.1 ≠ u := by
              intro h
              have : e.1 ∈ F.filter (fun e => H.graph.tail e = u) := Finset.mem_filter.2 ⟨e.2, h⟩
              rw [Finset.card_eq_zero.1 hout] at this; simp at this
            simp [h1, h2]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0)] at htot
        rw [Finset.sum_eq_zero (fun u hu => hothers u (Finset.ne_of_mem_erase hu)), add_zero] at htot
        rw [hv]; exact htot
      · have := congrFun hxk ⟨v, Finset.mem_erase.2 ⟨hv, hvF⟩⟩
        simpa [L] using this
    · simp only [hVF, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hvF
      have hin : din v = 0 := by omega
      have hout : dout v = 0 := by omega
      apply Finset.sum_eq_zero; intro e _
      have h1 : H.graph.head e.1 ≠ v := by
        intro h
        have : e.1 ∈ F.filter (fun e => H.graph.head e = v) := Finset.mem_filter.2 ⟨e.2, h⟩
        rw [Finset.card_eq_zero.1 hin] at this; simp at this
      have h2 : H.graph.tail e.1 ≠ v := by
        intro h
        have : e.1 ∈ F.filter (fun e => H.graph.tail e = v) := Finset.mem_filter.2 ⟨e.2, h⟩
        rw [Finset.card_eq_zero.1 hout] at this; simp at this
      simp [h1, h2]

lemma push_step (f δ : A → ℝ) (hδ : δ ≠ 0) (hsupp : ∀ e, e ∉ frac f → δ e = 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ e, (⌊f e⌋ : ℝ) ≤ f e + t * δ e ∧ f e + t * δ e ≤ (⌈f e⌉ : ℝ)) ∧
      (frac (fun e => f e + t * δ e)).card < (frac f).card := by
  set S := Finset.univ.filter (fun e => δ e ≠ 0) with hS
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hδ; funext e
    by_contra he
    have : e ∈ S := by rw [hS, Finset.mem_filter]; exact ⟨Finset.mem_univ _, he⟩
    rw [h] at this; simp at this
  have hSF : ∀ e ∈ S, e ∈ frac f := by
    intro e he
    by_contra h
    rw [hS, Finset.mem_filter] at he
    exact he.2 (hsupp e h)

  let room : A → ℝ := fun e => if 0 < δ e then ((⌈f e⌉ : ℝ) - f e) / δ e
    else ((⌊f e⌋ : ℝ) - f e) / δ e
  have hfl : ∀ e ∈ S, (⌊f e⌋ : ℝ) < f e ∧ f e < (⌈f e⌉ : ℝ) := by
    intro e he
    have h := mem_frac.1 (hSF e he)
    have h1 : (⌊f e⌋ : ℝ) < f e := lt_of_le_of_ne (Int.floor_le _) h
    refine ⟨h1, lt_of_le_of_ne (Int.le_ceil _) ?_⟩
    intro hc
    apply h
    have : ((⌈f e⌉ : ℤ) : ℝ) = f e := hc.symm
    rw [← this, Int.floor_intCast]
  have hroom : ∀ e ∈ S, 0 < room e := by
    intro e he
    have hd := (Finset.mem_filter.1 he).2
    obtain ⟨h1, h2⟩ := hfl e he
    simp only [room]
    split_ifs with hpos
    · exact div_pos (by linarith) hpos
    · have hneg : δ e < 0 := lt_of_le_of_ne (not_lt.1 hpos) hd
      exact div_pos_of_neg_of_neg (by linarith) hneg
  set t := (S.image room).min' (hSne.image room) with ht
  obtain ⟨e1, he1S, he1⟩ : ∃ e1 ∈ S, room e1 = t := by
    have := Finset.min'_mem (S.image room) (hSne.image room)
    rw [← ht, Finset.mem_image] at this; exact this
  have htle : ∀ e ∈ S, t ≤ room e := fun e he =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem room he)
  have htpos : 0 < t := by rw [← he1]; exact hroom e1 he1S
  refine ⟨t, htpos, ?_, ?_⟩
  · intro e
    by_cases heS : e ∈ S
    · obtain ⟨h1, h2⟩ := hfl e heS
      have hd := (Finset.mem_filter.1 heS).2
      have hr := htle e heS
      simp only [room] at hr
      split_ifs at hr with hpos
      · rw [le_div_iff₀ hpos] at hr
        constructor <;> nlinarith
      · have hneg : δ e < 0 := lt_of_le_of_ne (not_lt.1 hpos) hd
        rw [le_div_iff_of_neg hneg] at hr
        constructor <;> nlinarith
    · have : δ e = 0 := by
        by_contra h; exact heS (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      rw [this, mul_zero, add_zero]
      exact ⟨Int.floor_le _, Int.le_ceil _⟩
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨e1, hSF e1 he1S, ?_⟩
      rw [mem_frac, not_not]
      have hd := (Finset.mem_filter.1 he1S).2
      have hr : room e1 = t := he1
      simp only [room] at hr
      split_ifs at hr with hpos
      · have : f e1 + t * δ e1 = (⌈f e1⌉ : ℝ) := by
          rw [← hr]; field_simp; ring
        rw [this, Int.floor_intCast]
      · have : f e1 + t * δ e1 = (⌊f e1⌋ : ℝ) := by
          rw [← hr]; field_simp; ring
        rw [this, Int.floor_intCast]
    · intro e he
      by_contra hn
      have : δ e = 0 := hsupp e hn
      rw [mem_frac, this, mul_zero, add_zero] at he
      exact hn (mem_frac.2 he)

theorem decomp (H : Network V A) : ∀ N, ∀ f : A → ℝ, (frac f).card = N → DemandFlow H f →
    ∃ (k : ℕ) (c : Fin k → ℝ) (g : Fin k → A → ℤ), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      (∀ i, DemandFlow H (fun e => (g i e : ℝ)) ∧ ∀ e, ⌊f e⌋ ≤ g i e ∧ g i e ≤ ⌈f e⌉) ∧
      ∀ e, ∑ i, c i * (g i e : ℝ) = f e := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro f hN hf
  by_cases hF : (frac f).Nonempty
  · obtain ⟨δ, hδ0, hδs, hδb⟩ := kernel_exists H f hf hF

    have pushed : ∀ (σ : ℝ) (δ' : A → ℝ), δ' ≠ 0 → (∀ e, e ∉ frac f → δ' e = 0) →
        (∀ v, balance H δ' v = 0) →
        ∃ t : ℝ, 0 < t ∧ (∀ e, (⌊f e⌋ : ℝ) ≤ f e + t * δ' e ∧ f e + t * δ' e ≤ (⌈f e⌉ : ℝ)) ∧
          (frac (fun e => f e + t * δ' e)).card < N ∧
          DemandFlow H (fun e => f e + t * δ' e) := by
      intro _ δ' h0 hs hb
      obtain ⟨t, htp, hb', hc⟩ := push_step f δ' h0 hs
      refine ⟨t, htp, hb', hN ▸ hc, ?_, ?_, ?_⟩
      · intro e
        have h1 := (hb' e).1
        have h2 : (0 : ℝ) ≤ (⌊f e⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.2 (hf.1 e)
        linarith
      · intro e he
        have hfe := hf.2.1 e he
        have : e ∉ frac f := by rw [mem_frac, hfe]; simp
        show f e + t * δ' e = 0
        rw [hfe, hs e this]; ring
      · intro v; rw [balance_lin, hb, hf.2.2 v]; ring
    obtain ⟨t1, ht1, hb1, hc1, hd1⟩ := pushed 1 δ hδ0 hδs hδb
    obtain ⟨t2, ht2, hb2, hc2, hd2⟩ := pushed 1 (fun e => -δ e)
      (by intro h; apply hδ0; funext e; have := congrFun h e; simpa using this)
      (by intro e he; rw [hδs e he]; ring)
      (by intro v; have h := hδb v
          unfold balance at h ⊢; simp only [Finset.sum_neg_distrib]; linarith)
    obtain ⟨k1, c1, g1, hc1p, hc1s, hg1, hm1⟩ := ih _ hc1 _ rfl hd1
    obtain ⟨k2, c2, g2, hc2p, hc2s, hg2, hm2⟩ := ih _ hc2 _ rfl hd2
    have hsum : 0 < t1 + t2 := by linarith
    set α := t2 / (t1 + t2) with hα
    set β := t1 / (t1 + t2) with hβ
    refine ⟨k1 + k2, Fin.append (fun i => α * c1 i) (fun i => β * c2 i), Fin.append g1 g2,
      ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]; exact mul_nonneg (div_nonneg ht2.le hsum.le) (hc1p i)
      · rw [Fin.append_right]; exact mul_nonneg (div_nonneg ht1.le hsum.le) (hc2p i)
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      rw [← Finset.mul_sum, ← Finset.mul_sum, hc1s, hc2s, hα, hβ]
      field_simp; ring
    · intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]
        refine ⟨(hg1 i).1, fun e => ?_⟩
        obtain ⟨l, u⟩ := (hg1 i).2 e
        refine ⟨le_trans (Int.le_floor.2 (hb1 e).1) l, le_trans u (Int.ceil_le.2 (hb1 e).2)⟩
      · rw [Fin.append_right]
        refine ⟨(hg2 i).1, fun e => ?_⟩
        obtain ⟨l, u⟩ := (hg2 i).2 e
        refine ⟨le_trans (Int.le_floor.2 (hb2 e).1) l, le_trans u (Int.ceil_le.2 (hb2 e).2)⟩
    · intro e
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      have e1 : ∑ i, α * c1 i * (g1 i e : ℝ) = α * (f e + t1 * δ e) := by
        rw [← hm1 e, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      have e2 : ∑ i, β * c2 i * (g2 i e : ℝ) = β * (f e + t2 * -δ e) := by
        rw [← hm2 e, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      rw [e1, e2, hα, hβ]
      field_simp; ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    have hint : ∀ e, ((⌊f e⌋ : ℤ) : ℝ) = f e := by
      intro e; apply not_frac; rw [hF]; simp
    refine ⟨1, fun _ => 1, fun _ e => ⌊f e⌋, fun _ => zero_le_one, by simp, ?_, ?_⟩
    · intro _
      have : (fun e => ((⌊f e⌋ : ℤ) : ℝ)) = f := funext hint
      rw [this]
      exact ⟨hf, fun e => ⟨le_refl _, Int.floor_le_ceil _⟩⟩
    · intro e; simp [hint e]

end FR

theorem solution {V A : Type} [Fintype V] [DecidableEq V] [Fintype A]
    (H : Network V A) (f : A → ℝ) (hf : DemandFlow H f) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (g : Fin k → A → ℤ), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      (∀ i, DemandFlow H (fun e => (g i e : ℝ)) ∧ ∀ e, ⌊f e⌋ ≤ g i e ∧ g i e ≤ ⌈f e⌉) ∧
      ∀ e, ∑ i, c i * (g i e : ℝ) = f e :=
  FR.decomp H _ f rfl hf
