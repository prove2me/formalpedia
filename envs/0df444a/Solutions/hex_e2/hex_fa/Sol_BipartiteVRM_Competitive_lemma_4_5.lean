-- Prove2me | solution 1 for BipartiteVRM.Competitive.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:35:57.659861+00:00
-- url     : https://prove2.me/submissions/c68d0110-8d1a-4229-92d7-cfafadfb7ba2

import Theorems.hex_66.hex_b7.Thm_BipartiteVRM_Competitive_Proof_stable_facts
import Theorems.hex_df.hex_31.Thm_BipartiteVRM_Competitive_Proof_walk_facts
import Theorems.hex_e7.hex_fd.Thm_BipartiteVRM_Competitive_lemma_2_1

import Theorems.hex_44.hex_dc.Thm_BipartiteVRM_Competitive_Proof_charge_integral

set_option autoImplicit false

open Classical MeasureTheory
open BipartiteVRM.Competitive

namespace WBM

theorem lastEdge_mem_pathEdges (P : List Vertex) (e : Edge) (h : lastEdge P = some e) :
    e ∈ pathEdges P := by
  unfold lastEdge at h
  unfold pathEdges
  rw [List.mem_toFinset, List.mem_filterMap]
  cases hx : (P.zip P.tail).getLast? with
  | none => simp [hx] at h
  | some x =>
    simp only [hx, Option.bind_some] at h
    exact ⟨x, List.mem_of_getLast? hx, h⟩

theorem edgeDistance_nonneg {X : Type*} [MetricSpace X] (I : Input X) (e : Edge) :
    0 ≤ edgeDistance I e := by
  unfold edgeDistance taDistance; positivity

theorem arr_le {X : Type*} [MetricSpace X] (I : Input X) (e : Edge) :
    |I.arrival (.inl e.1) - I.arrival (.inr e.2)| ≤ edgeDistance I e := by
  unfold edgeDistance taDistance
  linarith [dist_nonneg (x := I.location (.inl e.1)) (y := I.location (.inr e.2))]

noncomputable def h1 {X : Type*} (I : Input X) (e : Edge) (t : ℝ) : ℝ :=
  if I.arrival (.inl e.1) ≤ t ∧ t < I.arrival (.inr e.2) then (1 : ℝ) else 0

noncomputable def g {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (e : Edge) (t : ℝ) : ℝ :=
  if I.arrival (.inl e.1) < t ∧ t ≤ I.arrival (.inl e.1) + (γ + 1) * OPT I then
    min 1 ((γ + 1) * edgeDistance I e / (t - I.arrival (.inl e.1))) else 0

theorem h1_meas {X : Type*} (I : Input X) (e : Edge) : Measurable (h1 I e) := by
  unfold h1
  exact Measurable.ite ((measurableSet_le measurable_const measurable_id).inter
    (measurableSet_lt measurable_id measurable_const)) measurable_const measurable_const

theorem h1_nonneg {X : Type*} (I : Input X) (e : Edge) (t : ℝ) : 0 ≤ h1 I e t := by
  unfold h1; split_ifs <;> norm_num

theorem g_nonneg {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (hγ : 1 < γ)
    (e : Edge) (t : ℝ) : 0 ≤ g I γ e t := by
  unfold g
  split_ifs with h
  · refine le_min zero_le_one (div_nonneg ?_ (sub_pos.2 h.1).le)
    have := edgeDistance_nonneg I e
    have : 0 ≤ γ + 1 := by linarith
    positivity
  · exact le_rfl

theorem h1_lintegral {X : Type*} [MetricSpace X] (I : Input X) (e : Edge) :
    ∫⁻ t, ENNReal.ofReal (h1 I e t) ≤ ENNReal.ofReal (edgeDistance I e) := by
  have hfun : (fun t => ENNReal.ofReal (h1 I e t)) =
      (Set.Ico (I.arrival (.inl e.1)) (I.arrival (.inr e.2))).indicator (1 : ℝ → ENNReal) := by
    funext t
    unfold h1
    by_cases h : I.arrival (.inl e.1) ≤ t ∧ t < I.arrival (.inr e.2)
    · simp [h, Set.mem_Ico]
    · simp [h, Set.mem_Ico]
  rw [hfun, lintegral_indicator_one measurableSet_Ico, Real.volume_Ico]
  apply ENNReal.ofReal_le_ofReal
  have := le_abs_self (I.arrival (Sum.inr e.2) - I.arrival (Sum.inl e.1))
  rw [abs_sub_comm] at this
  linarith [arr_le I e]

theorem sum_le_of_unique (F : Finset ℕ) (f : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ r ∈ F, f r ≤ B) (huniq : ∀ r ∈ F, ∀ r' ∈ F, f r ≠ 0 → f r' ≠ 0 → r = r') :
    ∑ r ∈ F, f r ≤ B := by
  by_cases h : ∃ r ∈ F, f r ≠ 0
  · obtain ⟨r0, hr0, hne⟩ := h
    rw [Finset.sum_eq_single_of_mem r0 hr0 (fun r hr hrr => by
      by_contra hc; exact hrr (huniq r hr r0 hr0 hc hne))]
    exact hf r0 hr0
  · push Not at h
    rw [Finset.sum_eq_zero h]; exact hB

theorem paths_disjoint {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (hγ : 1 < γ)
    (tie : TieRule) (Mstar : Matching) (hMstar : IsOptimal I Mstar) (t : ℝ) (ht : 0 ≤ t)
    (r r' : ℕ) (hr : r ∈ freeAt I γ tie t) (hr' : r' ∈ freeAt I γ tie t) (hne : r ≠ r') :
    Disjoint (pathEdges (optimalPath I γ tie Mstar t r))
      (pathEdges (optimalPath I γ tie Mstar t r')) := by
  have hrF := hr
  have hrF' := hr'
  simp only [freeAt, Finset.mem_filter] at hrF hrF'
  have hC := (Proof.stable_facts I γ hγ tie t ht).2.2.1
  obtain ⟨hMsM, hRs, hSs⟩ := hMstar.1
  have hW := Proof.walk_facts I.requests I.servers (stateAt I γ tie t).off Mstar hC hMsM hRs
    hSs r hrF.1 hrF.2.2
  exact hW.2.2.2.2.2.2.2.2 r' hrF'.1 hrF'.2.2 (Ne.symm hne)

theorem case1_fact {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (hγ : 1 < γ)
    (tie : TieRule) (Mstar : Matching) (hMstar : IsOptimal I Mstar) (t : ℝ)
    (ht : 0 ≤ t) (r : ℕ) (hr : r ∈ freeAt I γ tie t) (e : Edge)
    (hc1 : CaseOne I γ tie Mstar t r) (hle : lastEdge (optimalPath I γ tie Mstar t r) = some e) :
    I.arrival (.inl e.1) ≤ t ∧ t < I.arrival (.inr e.2) := by
  classical
  obtain ⟨hA, hB, hC, hD, hE, -⟩ := Proof.stable_facts I γ hγ tie t ht
  have hrF := hr
  unfold freeAt at hrF
  rw [Finset.mem_filter] at hrF
  obtain ⟨hrR, hra, hrfree⟩ := hrF
  obtain ⟨hMsM, hRs, hSs⟩ := hMstar.1
  obtain ⟨hnd, hhead, hlen, ⟨s, hlast, hterm, hsS, hsfree, hverts, p, hle', hpsM, hpP⟩, -⟩ :=
    Proof.walk_facts I.requests I.servers (stateAt I γ tie t).off Mstar hC hMsM hRs hSs r hrR
      hrfree
  have hP : optimalPath I γ tie Mstar t r =
      optimalWalk (stateAt I γ tie t).off Mstar (I.requests.card + 1) r := rfl
  rw [hP] at hle
  rw [hle] at hle'
  cases hle'
  obtain ⟨s', hs', hts'⟩ := hc1
  rw [hP, hterm] at hs'
  cases hs'
  have hsatins : ∀ v, saturated (stateAt I γ tie t).off v → v ∈ (stateAt I γ tie t).inserted := by
    intro v hv
    cases v with
    | inl q =>
      simp only [saturated, Finset.mem_image] at hv
      obtain ⟨e, he, rfl⟩ := hv
      exact (hD e he).1
    | inr q =>
      simp only [saturated, Finset.mem_image] at hv
      obtain ⟨e, he, rfl⟩ := hv
      exact (hD e he).2
  refine ⟨?_, hts'⟩
  rcases hverts _ hpP with h | h | h
  · cases h; exact hra
  · cases h
  · exact (hB _ (hsatins _ h)).2

theorem case2_bound {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (hγ : 1 < γ)
    (tie : TieRule) (Mstar : Matching) (hMstar : IsOptimal I Mstar) (t : ℝ)
    (ht : stable I γ tie t) (r : ℕ) (hr : r ∈ freeAt I γ tie t)
    (hc2 : CaseTwo I γ tie Mstar t r) (e : Edge) (he : e ∈ optimalPart I γ tie Mstar t r) :
    edgeDistance I e / optimalLength I γ tie Mstar t r ≤ g I γ e t := by
  classical
  obtain ⟨hA, hB, hC, hD, hE, -⟩ := Proof.stable_facts I γ hγ tie t ht.1
  have hrF := hr
  unfold freeAt at hrF
  rw [Finset.mem_filter] at hrF
  obtain ⟨hrR, hra, hrfree⟩ := hrF
  obtain ⟨hMsM, hRs, hSs⟩ := hMstar.1
  obtain ⟨hnd, hhead, hlen, ⟨s, hlast, hterm, hsS, hsfree, hverts, p, hle, hpsM, hpP⟩, hsub,
    hchain, hends, htri, -⟩ :=
    Proof.walk_facts I.requests I.servers (stateAt I γ tie t).off Mstar hC hMsM hRs hSs r hrR
      hrfree
  have hP : optimalPath I γ tie Mstar t r =
      optimalWalk (stateAt I γ tie t).off Mstar (I.requests.card + 1) r := rfl
  have hpart : optimalPart I γ tie Mstar t r =
      pathEdges (optimalWalk (stateAt I γ tie t).off Mstar (I.requests.card + 1) r) ∩ Mstar := rfl
  have hlenD : optimalLength I γ tie Mstar t r =
      ∑ e ∈ pathEdges (optimalWalk (stateAt I γ tie t).off Mstar (I.requests.card + 1) r) ∩ Mstar,
        edgeDistance I e := rfl
  rw [hpart] at he
  rw [hlenD]
  obtain ⟨s', hs', hs⟩ := hc2
  rw [hP, hterm] at hs'
  cases hs'
  set b := stateAt I γ tie t with hb
  set P := optimalWalk b.off Mstar (I.requests.card + 1) r with hPdef
  have hsatins : ∀ v, saturated b.off v → v ∈ b.inserted := by
    intro v hv
    cases v with
    | inl q =>
      simp only [saturated, Finset.mem_image] at hv
      obtain ⟨e, he, rfl⟩ := hv
      exact (hD e he).1
    | inr q =>
      simp only [saturated, Finset.mem_image] at hv
      obtain ⟨e, he, rfl⟩ := hv
      exact (hD e he).2
  have hrItem : (Sum.inl r : Vertex) ∈ I.items := by simp [Input.items, hrR]
  have hsItem : (Sum.inr s : Vertex) ∈ I.items := by simp [Input.items, hsS]
  have hins : ∀ v ∈ P, v ∈ b.inserted := by
    intro v hv
    rcases hverts v hv with h | h | h
    · subst h; exact hA _ hrItem hra
    · subst h; exact hA _ hsItem hs
    · exact hsatins v h
  have hAug : Augmenting b.inserted b.off r P :=
    ⟨hnd, hhead, hrfree, ⟨s, hlast, hsfree⟩, hchain _ hins, hlen⟩
  have hlt := hE r hr P hAug
  set D := edgeDistance I with hDdef
  have hsd : pathEdges P \ b.off = pathEdges P ∩ Mstar := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨he, hn⟩
      refine ⟨he, ?_⟩
      have := hsub he
      simp only [Finset.mem_union, Finset.mem_sdiff] at this
      tauto
    · rintro ⟨he, hm⟩
      refine ⟨he, ?_⟩
      intro hM
      have := hsub he
      simp only [Finset.mem_union, Finset.mem_sdiff] at this
      tauto
  set Ds := ∑ e ∈ pathEdges P ∩ Mstar, D e with hDs
  set Dm := ∑ e ∈ pathEdges P ∩ b.off, D e with hDm
  have hnc : netCost D γ b.off P = γ * Ds - Dm := by
    unfold netCost; rw [hsd]
  rw [hnc] at hlt
  have hDm0 : 0 ≤ Dm := Finset.sum_nonneg (fun e _ => edgeDistance_nonneg I e)
  have hsplit : ∑ e ∈ pathEdges P, D e = Ds + Dm := by
    rw [hDs, hDm, ← hsd, ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _),
      Finset.sdiff_union_inter]
  have hra' : I.arrival (.inl r) < t := lt_of_le_of_ne hra (ht.2.1 _ hrItem)
  have hγ0 : 0 < γ := by linarith
  have hDspos : t - I.arrival (.inl r) < Ds := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hDs0 : 0 < Ds := by linarith
  have hOPT : OPT I = ∑ e ∈ Mstar, D e := lemma_2_1 I Mstar hMstar
  have hDsOPT : Ds ≤ OPT I := by
    rw [hOPT]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun e _ _ => edgeDistance_nonneg I e)
  have hePe := (Finset.mem_inter.mp he).1
  have hv := (hends e hePe).1
  have hvins := hins _ hv
  obtain ⟨hvItem, hva⟩ := hB _ hvins
  have hva' : I.arrival (.inl e.1) < t := lt_of_le_of_ne hva (ht.2.1 _ hvItem)
  have htr := htri I.arrival _ hv
  have htr2 : ∑ e' ∈ pathEdges P, |I.arrival (.inl e'.1) - I.arrival (.inr e'.2)| ≤
      ∑ e' ∈ pathEdges P, D e' := Finset.sum_le_sum (fun e' _ => arr_le I e')
  have hab := le_abs_self (I.arrival (.inl r) - I.arrival (.inl e.1))
  have hage : t - I.arrival (.inl e.1) < (γ + 1) * Ds := by nlinarith
  have hDe : D e ≤ Ds := Finset.single_le_sum (fun e _ => edgeDistance_nonneg I e) he
  have hDe0 : 0 ≤ D e := edgeDistance_nonneg I e
  unfold g
  rw [if_pos (show I.arrival (.inl e.1) < t ∧ t ≤ I.arrival (.inl e.1) + (γ + 1) * OPT I by
    constructor
    · exact hva'
    · nlinarith)]
  apply le_min
  · rw [div_le_one hDs0]; exact hDe
  · have h1 : 0 < t - I.arrival (.inl e.1) := by linarith
    rw [div_le_div_iff₀ hDs0 h1]
    nlinarith

end WBM

theorem solution {X : Type*} [MetricSpace X] (I : Input X)
    (γ : ℝ) (hγ : 1 < γ) (tie : TieRule) (Mstar : Matching)
    (hMstar : IsOptimal I Mstar) (e : Edge) (he : e ∈ Mstar) :
    edgeCharge I γ tie Mstar e ≤
      ENNReal.ofReal ((γ + 1) * (OPT I / (I.size : ℝ) +
        edgeDistance I e * Real.log (I.size : ℝ))) := by
  have hOPT0 : 0 ≤ OPT I := by
    rw [lemma_2_1 I Mstar hMstar]
    exact Finset.sum_nonneg (fun e _ => WBM.edgeDistance_nonneg I e)
  have hm : 1 ≤ I.size := by
    by_contra h0
    have h0' : I.requests = ∅ := Finset.card_eq_zero.mp (by unfold Input.size at h0; omega)
    have := hMstar.1.2.1
    rw [h0', Finset.image_eq_empty] at this
    rw [this] at he
    simp at he
  have hpt : ∀ t, chargeRate I γ tie Mstar e t ≤ WBM.g I γ e t := by
    intro t
    unfold chargeRate
    split_ifs with hst
    · apply WBM.sum_le_of_unique _ _ _ (WBM.g_nonneg I γ hγ e t)
      · intro r hr
        split_ifs with hc
        · exact WBM.case2_bound I γ hγ tie Mstar hMstar t hst r hr hc.1 e hc.2
        · exact WBM.g_nonneg I γ hγ e t
      · intro r hr r' hr' h1 h2
        split_ifs at h1 with hc1
        split_ifs at h2 with hc2
        by_contra hne
        have hd := WBM.paths_disjoint I γ hγ tie Mstar hMstar t hst.1 r r' hr hr' hne
        exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hc1.2).1
          (Finset.mem_inter.mp hc2.2).1
        all_goals simp at h2
        all_goals simp at h1
    · exact WBM.g_nonneg I γ hγ e t
  unfold edgeCharge
  calc ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (chargeRate I γ tie Mstar e t)
      ≤ ∫⁻ t, ENNReal.ofReal (chargeRate I γ tie Mstar e t) := setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ t, ENNReal.ofReal (WBM.g I γ e t) :=
        lintegral_mono (fun t => ENNReal.ofReal_le_ofReal (hpt t))
    _ ≤ ENNReal.ofReal ((γ + 1) * OPT I / (I.size : ℕ) +
          (γ + 1) * edgeDistance I e * Real.log (I.size : ℕ)) :=
        Proof.charge_integral (I.arrival (.inl e.1)) ((γ + 1) * OPT I)
          ((γ + 1) * edgeDistance I e) I.size (mul_nonneg (by linarith) hOPT0)
          (mul_nonneg (by linarith) (WBM.edgeDistance_nonneg I e)) hm
    _ = _ := by congr 1; ring
