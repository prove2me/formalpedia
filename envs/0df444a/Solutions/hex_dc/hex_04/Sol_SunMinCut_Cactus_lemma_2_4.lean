-- Prove2me | solution 1 for SunMinCut.Cactus.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:01:13.266636+00:00
-- url     : https://prove2.me/submissions/ec1a7d4c-0544-4cda-b8ba-9bf4f5cdfb05

import Mathlib
import Definitions.hex_cc.hex_e6.Def_SunMinCut_Cactus_Graph
import Theorems.hex_0c.hex_c1.Thm_SunMinCut_Cactus_partition_strength_bounds

section
open CombOpt.MinCut

namespace SunMinCut.Dev.L24
open SunMinCut.Cactus
open scoped Classical

variable {n m : ℕ} {α : Type}

noncomputable def crossF (G : Graph n m) (f : Fin n → α) : Finset (Fin m) :=
  Finset.univ.filter fun e => ∃ a ∈ G.ends e, ∃ b ∈ G.ends e, f a ≠ f b

noncomputable def kerPart (f : Fin n → α) : Partition n := Finpartition.ofSetoid (Setoid.ker f)

lemma kerPart_part (f : Fin n → α) (a b : Fin n) :
    (kerPart f).part a = (kerPart f).part b ↔ f a = f b := by
  constructor
  · intro h
    have hb : b ∈ (kerPart f).part b := (kerPart f).mem_part_self.2 (Finset.mem_univ b)
    rw [← h] at hb
    exact (Finpartition.mem_part_ofSetoid_iff_rel (s := Setoid.ker f)).1 hb
  · intro h
    ext c
    have e1 : c ∈ (kerPart f).part a ↔ f a = f c :=
      Finpartition.mem_part_ofSetoid_iff_rel (s := Setoid.ker f)
    have e2 : c ∈ (kerPart f).part b ↔ f b = f c :=
      Finpartition.mem_part_ofSetoid_iff_rel (s := Setoid.ker f)
    rw [e1, e2, h]

lemma kerPart_card [DecidableEq α] (f : Fin n → α) : (kerPart f).parts.card = (Finset.univ.image f).card := by
  have : (kerPart f).parts = (Finset.univ.image f).image
      (fun y => Finset.univ.filter fun b => f b = y) := by
    unfold kerPart
    rw [Finpartition.ofSetoid, Finpartition.ofSetSetoid_parts]
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Setoid.ker, Setoid.comap]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨f a, ⟨a, rfl⟩, by ext b; simp [Setoid.ker, Function.onFun, eq_comm]⟩
    · rintro ⟨y, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, by ext b; simp [Setoid.ker, Function.onFun, eq_comm]⟩
  rw [this]
  apply Finset.card_image_of_injOn
  intro y hy y' hy' h
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_univ, true_and, Finset.mem_coe] at hy hy'
  obtain ⟨a, rfl⟩ := hy
  have : a ∈ Finset.univ.filter fun b => f b = f a := by simp
  have h' : (Finset.univ.filter fun b => f b = f a) = Finset.univ.filter fun b => f b = y' := h
  rw [h'] at this
  exact (Finset.mem_filter.1 this).2

lemma crossesPart_iff (G : Graph n m) (f : Fin n → α) (e : Fin m) :
    CrossesPart G (kerPart f) e ↔ e ∈ crossF G f := by
  simp only [CrossesPart, crossF, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [ne_eq, kerPart_part]

lemma partCut_ker (G : Graph n m) (f : Fin n → α) :
    partCut G (kerPart f) = ∑ e ∈ crossF G f, G.u e := by
  unfold partCut
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext e
  simp [crossesPart_iff]

lemma exists_min (G : Graph n m) (hn : 2 ≤ n) :
    ∃ S, Nontriv S ∧ cutw G S = lam G ∧ ∀ S', Nontriv S' → lam G ≤ cutw G S' := by
  have hne : (Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty ∧ S ≠ Finset.univ)).Nonempty := by
    refine ⟨{⟨0, by omega⟩}, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.singleton_nonempty, true_and]
    intro h
    have h1 : (⟨1, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    rw [← h] at h1
    simp [Fin.ext_iff] at h1
  obtain ⟨S, hS, hSeq⟩ := Finset.exists_mem_eq_inf _ hne (fun S => ((cutw G S : ℝ) : WithTop ℝ))
  have hlam : G.globalMinCut = ((cutw G S : ℝ) : WithTop ℝ) := by
    unfold CapGraph.globalMinCut; convert hSeq using 2 <;> first | rfl | (ext; simp [Nontriv]) | skip
  have hl : lam G = cutw G S := by
    unfold lam; rw [hlam]; rfl
  have hS2 := (Finset.mem_filter.1 hS).2
  refine ⟨S, hS2, hl.symm, ?_⟩
  intro S' hS'
  have : G.globalMinCut ≤ ((cutw G S' : ℝ) : WithTop ℝ) := by
    unfold CapGraph.globalMinCut
    convert Finset.inf_le (f := fun S => ((cutw G S : ℝ) : WithTop ℝ))
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS'⟩) using 2 <;> first | rfl | (ext; simp [Nontriv]) | skip
  rw [hlam] at this
  rw [hl]
  exact_mod_cast this

lemma cutw_nonneg (G : Graph n m) (hpos : Positive G) (S : Finset (Fin n)) : 0 ≤ cutw G S :=
  by unfold cutw CapGraph.uSum; exact Finset.sum_nonneg fun e _ => (hpos e).le

lemma cutw_capped_le (G : Graph n m) (c0 : ℝ) (S : Finset (Fin n)) :
    cutw (capped G c0) S ≤ cutw G S := by
  unfold cutw CapGraph.uSum
  apply Finset.sum_le_sum
  intro e _
  exact min_le_left _ _

lemma lam_capped (G : Graph n m) (hn : 2 ≤ n) (c0 : ℝ) (hpos : Positive G)
    (hc : CoarseCut G c0) : lam (capped G c0) = lam G := by
  obtain ⟨S0, hS0, hS0eq, hmin⟩ := exists_min G hn
  obtain ⟨T0, hT0, hT0eq, hmin'⟩ := exists_min (capped G c0) hn
  have hlc := hc.2.1
  obtain ⟨S1, -, hS1⟩ := hc.1
  have hc0 : 0 ≤ c0 := hS1 ▸ cutw_nonneg G hpos S1
  have h1 : ∀ S, Nontriv S → lam G ≤ cutw (capped G c0) S := by
    intro S hS
    by_cases hall : ∀ e ∈ G.delta S, G.u e ≤ c0
    · have : cutw (capped G c0) S = cutw G S := by
        unfold cutw CapGraph.uSum
        apply Finset.sum_congr rfl
        intro e he
        show min (G.u e) c0 = G.u e
        exact min_eq_left (hall e he)
      rw [this]; exact hmin S hS
    · push Not at hall
      obtain ⟨e, he, hlt⟩ := hall
      have : min (G.u e) c0 ≤ cutw (capped G c0) S := by
        unfold cutw CapGraph.uSum
        exact Finset.single_le_sum (f := fun e => (capped G c0).u e)
          (fun e' _ => le_min (hpos e').le hc0) he
      rw [min_eq_right hlt.le] at this
      linarith
  apply le_antisymm
  · calc lam (capped G c0) ≤ cutw (capped G c0) S0 := hmin' S0 hS0
      _ ≤ cutw G S0 := cutw_capped_le G c0 S0
      _ = lam G := hS0eq
  · rw [← hT0eq]; exact h1 T0 hT0


lemma card_image_part (P : Partition n) :
    (Finset.univ.image P.part).card = P.parts.card := by
  congr 1
  ext t
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    exact P.part_mem.2 (Finset.mem_univ a)
  · intro ht
    have hne : t.Nonempty := Finset.nonempty_iff_ne_empty.2 (fun h => P.bot_notMem (by rw [Finset.bot_eq_empty, ← h]; exact ht))
    obtain ⟨a, ha⟩ := hne
    exact ⟨a, P.part_eq_of_mem ht ha⟩

lemma crossF_part (G : Graph n m) (P : Partition n) :
    crossF G P.part = Finset.univ.filter (CrossesPart G P) := by
  ext e; simp [crossF, CrossesPart]

lemma merge_main [DecidableEq α] (G : Graph n m) (hpos : Positive G) (c0 σ : ℝ) (hc0 : 0 ≤ c0) (hσ : σ ≤ c0)
    (hbase : ∀ f : Fin n → α, 2 ≤ (Finset.univ.image f).card →
      σ * (((Finset.univ.image f).card : ℝ) - 1) ≤ ∑ e ∈ crossF G f, G.u e) :
    ∀ k : ℕ, ∀ f : Fin n → α, (Finset.univ.image f).card = k → 2 ≤ k →
      σ * ((k : ℝ) - 1) ≤ ∑ e ∈ crossF G f, min (G.u e) c0 := by
  intro k
  induction k with
  | zero => intro f _ h; omega
  | succ k ih =>
    intro f hk hk2
    by_cases hall : ∀ e ∈ crossF G f, G.u e ≤ c0
    · have : ∑ e ∈ crossF G f, min (G.u e) c0 = ∑ e ∈ crossF G f, G.u e :=
        Finset.sum_congr rfl fun e he => min_eq_left (hall e he)
      rw [this, ← hk]
      exact hbase f (hk ▸ hk2)
    · push Not at hall
      obtain ⟨e, he, hlt⟩ := hall
      obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep (G.ends e)
      have hxy' : G.ends e = s(x, y) := hxy.symm
      have hfxy : f x ≠ f y := by
        have : ∃ a ∈ G.ends e, ∃ b ∈ G.ends e, f a ≠ f b := by
          simpa only [crossF, Finset.mem_filter, Finset.mem_univ, true_and] using he
        rw [hxy'] at this
        obtain ⟨a, ha, b, hb, hab⟩ := this
        rw [Sym2.mem_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact hab
        · exact fun h => hab h.symm
        · exact absurd rfl hab
      let f' : Fin n → α := fun v => if f v = f x then f y else f v
      have himg : Finset.univ.image f' = (Finset.univ.image f).erase (f x) := by
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, f']
        constructor
        · rintro ⟨v, rfl⟩
          by_cases h : f v = f x
          · rw [if_pos h]; exact ⟨fun h2 => hfxy h2.symm, y, rfl⟩
          · rw [if_neg h]; exact ⟨h, v, rfl⟩
        · rintro ⟨hz, v, rfl⟩
          exact ⟨v, by rw [if_neg hz]⟩
      have hcard' : (Finset.univ.image f').card = k := by
        rw [himg, Finset.card_erase_of_mem (by simp)]
        omega
      have hsub : crossF G f' ⊆ (crossF G f).erase e := by
        intro e' he'
        simp only [Finset.mem_erase, crossF, Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
        obtain ⟨a, ha, b, hb, hab⟩ := he'
        have hfab : f a ≠ f b := by
          intro h; apply hab; simp only [f', h]
        refine ⟨?_, a, ha, b, hb, hfab⟩
        rintro rfl
        rw [hxy', Sym2.mem_iff] at ha hb
        have hx : f' x = f y := by simp [f']
        have hy : f' y = f y := by simp only [f']; rw [if_neg (fun h => hfxy h.symm)]
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
      have hmin : min (G.u e) c0 = c0 := min_eq_right hlt.le
      have hnn : ∀ e', 0 ≤ min (G.u e') c0 := fun e' => by
        exact le_min (hpos e').le hc0
      have hsplit := Finset.add_sum_erase (crossF G f) (fun e => min (G.u e) c0) he
      have hA : 0 ≤ ∑ e' ∈ (crossF G f).erase e, min (G.u e') c0 :=
        Finset.sum_nonneg fun e' _ => hnn e'
      rw [hmin] at hsplit
      by_cases hk1 : k = 1
      · subst hk1
        norm_num
        linarith
      · have ih' := ih f' hcard' (by omega)
        have h3 : ∑ e' ∈ crossF G f', min (G.u e') c0 ≤
            ∑ e' ∈ (crossF G f).erase e, min (G.u e') c0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun e' _ _ => hnn e'
        push_cast
        nlinarith

lemma partCut_nonneg (G : Graph n m) (hpos : ∀ e, 0 ≤ G.u e) (P : Partition n) : 0 ≤ partCut G P :=
  Finset.sum_nonneg fun e _ => hpos e

lemma sigma_le (G : Graph n m) (hpos : ∀ e, 0 ≤ G.u e) (P : Partition n) (h : 2 ≤ P.parts.card) :
    sigma G * ((P.parts.card : ℝ) - 1) ≤ partCut G P := by
  have hb : BddBelow {x | ∃ P : Partition n, 2 ≤ P.parts.card ∧
      x = partCut G P / ((P.parts.card : ℝ) - 1)} := by
    refine ⟨0, ?_⟩
    rintro x ⟨Q, hQ, rfl⟩
    have : (0 : ℝ) < (Q.parts.card : ℝ) - 1 := by
      have : (2 : ℝ) ≤ Q.parts.card := by exact_mod_cast hQ
      linarith
    exact div_nonneg (partCut_nonneg G hpos Q) this.le
  have h1 : sigma G ≤ partCut G P / ((P.parts.card : ℝ) - 1) :=
    csInf_le hb ⟨P, h, rfl⟩
  have hpos' : (0 : ℝ) < (P.parts.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ P.parts.card := by exact_mod_cast h
    linarith
  rw [le_div_iff₀ hpos'] at h1
  exact h1

lemma exists_part2 (hn : 2 ≤ n) : ∃ P : Partition n, 2 ≤ P.parts.card := by
  refine ⟨kerPart (id : Fin n → Fin n), ?_⟩
  rw [kerPart_card]
  simpa using hn

lemma sigma_capped (G : Graph n m) (hn : 2 ≤ n) (hpos : Positive G) (hconn : Connected G)
    (c0 : ℝ) (hc : CoarseCut G c0) : sigma (capped G c0) = sigma G := by
  obtain ⟨S1, -, hS1⟩ := hc.1
  have hc0 : 0 ≤ c0 := hS1 ▸ cutw_nonneg G hpos S1
  have hnnc : ∀ e, 0 ≤ (capped G c0).u e := fun e => le_min (hpos e).le hc0
  have hnn : ∀ e, 0 ≤ G.u e := fun e => (hpos e).le
  obtain ⟨P0, hP0⟩ := exists_part2 (n := n) hn
  have hsl := (partition_strength_bounds n m hn G hpos hconn).2
  obtain ⟨S0, -, hS0eq, -⟩ := exists_min G hn
  have hσc : sigma G ≤ c0 := hsl.trans hc.2.1
  apply le_antisymm
  · refine le_csInf ⟨_, P0, hP0, rfl⟩ ?_
    rintro x ⟨P, hP, rfl⟩
    have h1 := sigma_le (capped G c0) hnnc P hP
    have h2 : partCut (capped G c0) P ≤ partCut G P := by
      unfold partCut
      exact Finset.sum_le_sum fun e _ => min_le_left _ _
    have hpos' : (0 : ℝ) < (P.parts.card : ℝ) - 1 := by
      have : (2 : ℝ) ≤ P.parts.card := by exact_mod_cast hP
      linarith
    rw [le_div_iff₀ hpos']
    linarith
  · refine le_csInf ⟨_, P0, hP0, rfl⟩ ?_
    rintro x ⟨P, hP, rfl⟩
    have hpos' : (0 : ℝ) < (P.parts.card : ℝ) - 1 := by
      have : (2 : ℝ) ≤ P.parts.card := by exact_mod_cast hP
      linarith
    have hbase : ∀ f : Fin n → Finset (Fin n), 2 ≤ (Finset.univ.image f).card →
        sigma G * (((Finset.univ.image f).card : ℝ) - 1) ≤ ∑ e ∈ crossF G f, G.u e := by
      intro f hf
      have := sigma_le G hnn (kerPart f) (by rw [kerPart_card]; exact hf)
      rwa [partCut_ker, kerPart_card] at this
    have hm := merge_main G hpos c0 (sigma G) hc0 hσc hbase P.parts.card P.part
      (card_image_part P) hP
    rw [crossF_part] at hm
    rw [le_div_iff₀ hpos']
    exact hm

lemma lam_pos (G : Graph n m) (hn : 2 ≤ n) (hpos : Positive G) (c0 : ℝ) (hc : CoarseCut G c0) :
    0 < lam G := by
  obtain ⟨S1, -, hS1⟩ := hc.1
  have hc0 : 0 ≤ c0 := hS1 ▸ cutw_nonneg G hpos S1
  have := hc.2.2
  have h2 := hc.2.1
  by_contra h
  push Not at h
  linarith

end SunMinCut.Dev.L24

namespace SunMinCut.Cactus
open SunMinCut.Dev.L24

theorem chk_lemma_2_4 (n m : ℕ) (hn : 2 ≤ n) (G : Graph n m) (hpos : Positive G)
    (hconn : Connected G) (hagg : Aggregated G) (c0 : ℝ) (hc0 : CoarseCut G c0) :
    lam (capped G c0) = lam G ∧ sigma (capped G c0) = sigma G ∧
    2 / 9 < rho G c0 ∧ rho G c0 ≤ 1 ∧
    (∀ P : Partition n, rho G c0 * ((P.parts.card : ℝ) - 1) ≤ partCut (rates G c0) P) ∧
    ∀ S : Finset (Fin n), IsMinCut G S → cutw (rates G c0) S ≤ 2 * rho G c0 := by
  have hlam := lam_pos G hn hpos c0 hc0
  have hbd := partition_strength_bounds n m hn G hpos hconn
  have hlc := hc0.2.1
  have hlt := hc0.2.2
  have hcpos : 0 < c0 := by linarith
  have hrho1 : 2 / 9 < rho G c0 := by
    unfold rho
    rw [lt_div_iff₀ hcpos]
    linarith [hbd.1]
  refine ⟨lam_capped G hn c0 hpos hc0, sigma_capped G hn hpos hconn c0 hc0, hrho1, ?_, ?_, ?_⟩
  · unfold rho
    rw [div_le_one hcpos]
    linarith [hbd.2]
  · intro P
    have hrn : ∀ e, 0 ≤ (rates G c0).u e := fun e =>
      div_nonneg (le_min (hpos e).le hcpos.le) hcpos.le
    have hnn := partCut_nonneg (rates G c0) hrn P
    by_cases hP : 2 ≤ P.parts.card
    · have hsum : partCut (rates G c0) P = partCut (capped G c0) P / c0 := by
        unfold partCut
        rw [Finset.sum_div]
        rfl
      have hnnc : ∀ e, 0 ≤ (capped G c0).u e := fun e => le_min (hpos e).le hcpos.le
      have h1 := sigma_le (capped G c0) hnnc P hP
      rw [sigma_capped G hn hpos hconn c0 hc0] at h1
      rw [hsum]
      unfold rho
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h1 hcpos.le
    · have : ((P.parts.card : ℝ) - 1) ≤ 0 := by
        have : P.parts.card ≤ 1 := by omega
        have : (P.parts.card : ℝ) ≤ 1 := by exact_mod_cast this
        linarith
      have hr : 0 ≤ rho G c0 := by linarith
      nlinarith
  · intro S hS
    have hl : cutw G S = lam G := by
      have := hS.2
      unfold lam
      rw [← this]; rfl
    have : cutw (rates G c0) S ≤ cutw G S / c0 := by
      unfold cutw CapGraph.uSum
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro e _
      exact div_le_div_of_nonneg_right (min_le_left _ _) hcpos.le
    refine this.trans ?_
    unfold rho
    rw [hl, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [hbd.1]) hcpos.le

end SunMinCut.Cactus
end

open SunMinCut.Cactus in
theorem solution : type_of% @SunMinCut.Cactus.chk_lemma_2_4 := @SunMinCut.Cactus.chk_lemma_2_4
