-- Prove2me | solution 1 for KDistinctLB.corollary_6_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:12:06.999809+00:00
-- url     : https://prove2.me/submissions/61bcf612-411f-4ca3-92f9-64199827c70f

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Definitions.hex_31.hex_02.Def_KDistinctLB_Highlighted
import Theorems.hex_01.hex_66.Thm_KDistinctLB_lemma_6_6
import Theorems.hex_93.hex_e7.Thm_KDistinctLB_claim_6_5

open Classical

universe u v w

open KDistinctLB

namespace KD67

variable {n : ℕ}

section Split

variable (μ : Setoid (Fin n)) (i : Fin n)

lemma blk_split_eq_iff (j k : Fin n) :
    blk (splitSetoid μ i) j = blk (splitSetoid μ i) k ↔ (blk μ j = blk μ k ∧ (j = i ↔ k = i)) := by
  simp only [blk, Quotient.eq]
  unfold splitSetoid
  rw [Setoid.inf_iff_and, Setoid.ker_def]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa using h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa using h2

lemma blk_split_ne (j : Fin n) (hj : j ≠ i) : blk (splitSetoid μ i) j ≠ blk (splitSetoid μ i) i := by
  intro h
  rw [blk_split_eq_iff] at h
  exact hj (h.2.mpr rfl)

/-- The block map `Quotient (split μ i) → Quotient μ`. -/
def proj : Quotient (splitSetoid μ i) → Quotient μ :=
  Quotient.lift (fun j => blk μ j) (fun a b h => Quotient.sound (Setoid.inf_iff_and.mp h).1)

lemma proj_blk (j : Fin n) : proj μ i (blk (splitSetoid μ i) j) = blk μ j := rfl

lemma blockSet_split_self : blockSet (splitSetoid μ i) (blk (splitSetoid μ i) i) = {i} := by
  ext k
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rw [blk_split_eq_iff]
  constructor
  · rintro ⟨_, h⟩
    exact h.mpr rfl
  · rintro rfl
    exact ⟨rfl, Iff.rfl⟩

lemma blockSet_split_ne (j : Fin n) (hj : j ≠ i) :
    blockSet (splitSetoid μ i) (blk (splitSetoid μ i) j) = (blockSet μ (blk μ j)).erase i := by
  ext k
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  rw [blk_split_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun hk => hj (h2.mp hk), h1⟩
  · rintro ⟨hk, h1⟩
    exact ⟨h1, ⟨fun h => absurd h hk, fun h => absurd h hj⟩⟩

end Split

lemma hier_facts (k : ℕ) (h : HPart n) (hhl : IsHighlighted h) (hk : h.2.card = k) :
    ∀ j, j ≤ k - 1 →
      IsHighlighted (splitMax^[j] h) ∧ (splitMax^[j] h).2.card = k - j ∧
      (splitMax^[j] h).2 ⊆ h.2 ∧
      ∀ x, x ∉ h.2 → blockSet (splitMax^[j] h).1 (blk (splitMax^[j] h).1 x) =
        blockSet h.1 (blk h.1 x) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨hhl, ?_, subset_refl _, fun x _ => rfl⟩
    simpa using hk
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    set H := splitMax^[j] h with hH
    have hne : H.2.Nonempty := Finset.card_pos.mp (by omega)
    set m := H.2.max' hne with hmdef
    have hm : m ∈ H.2 := Finset.max'_mem _ _
    have hsplit : splitMax^[j + 1] h = splitOff H m := by
      rw [Function.iterate_succ_apply', ← hH, splitMax, dif_pos hne]
    rw [hsplit]
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨j0, hj0, hne0⟩ := Finset.exists_mem_ne (by omega : 1 < H.2.card) m
      refine ⟨blk (splitSetoid H.1 m) j0, ?_⟩
      show H.2.erase m = blockSet (splitSetoid H.1 m) (blk (splitSetoid H.1 m) j0)
      rw [blockSet_split_ne H.1 m j0 hne0]
      congr 1
      obtain ⟨b, hb⟩ := h1
      rw [hb] at hj0 ⊢
      have : blk H.1 j0 = b := (Finset.mem_filter.mp hj0).2
      rw [this]
    · show (H.2.erase m).card = k - (j + 1)
      rw [Finset.card_erase_of_mem hm]
      omega
    · exact (Finset.erase_subset m H.2).trans h3
    · intro x hx
      have hxm : x ≠ m := fun hxm => hx (h3 (hxm ▸ hm))
      show blockSet (splitSetoid H.1 m) (blk (splitSetoid H.1 m) x) = _
      rw [blockSet_split_ne H.1 m x hxm, h4 x hx]
      apply Finset.erase_eq_of_notMem
      intro hmx
      apply hx
      obtain ⟨b, hb⟩ := hhl
      have hmh : m ∈ h.2 := h3 hm
      rw [hb] at hmh ⊢
      have e1 : blk h.1 m = b := (Finset.mem_filter.mp hmh).2
      have e2 : blk h.1 m = blk h.1 x := (Finset.mem_filter.mp hmx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e2 ▸ e1⟩

lemma hier_succ (k ℓ : ℕ) (h : HPart n) (hℓ : ℓ ≤ k - 1) (hℓ1 : 1 ≤ ℓ)
    (hne : (hier h k (ℓ + 1)).2.Nonempty) :
    hier h k ℓ = splitOff (hier h k (ℓ + 1)) ((hier h k (ℓ + 1)).2.max' hne) := by
  unfold hier
  have : k - ℓ = (k - (ℓ + 1)) + 1 := by omega
  rw [this, Function.iterate_succ_apply', splitMax]
  unfold hier at hne
  rw [dif_pos hne]

end KD67

open KD67 in
/-- **Corollary 6.7** (arXiv:2604.05133v2, p. 37). -/
theorem solution :
    ∀ (k : ℕ), 2 ≤ k → ∀ c₀ : ℝ, 0 < c₀ → ∃ C : ℝ, 0 < C ∧
      ∀ (n q : ℕ) [NeZero q], ∀ (h : HPart n), IsKDistBase k c₀ h →
      ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 →
      ∀ (W : Type u) [Fintype W] [DecidableEq W] (ψ : EuclideanSpace ℂ (Inp n q × Reg n q W)),
        ‖app ((hlUniform (q := q) (Mcoll h k (ℓ + 1))).psiDel (W := W)
            (hlKS (Mcoll h k (ℓ + 1)))) ψ‖ ≤
          C / Real.sqrt n *
            ‖app (liftA ((hlUniform (q := q) (Mcoll h k ℓ)).knowOp (hlKS (Mcoll h k ℓ)))) ψ‖ := by
  intro k hk2 c₀ hc₀
  obtain ⟨c, hc, hcount⟩ := claim_6_5 k hk2 c₀ hc₀
  refine ⟨1 / Real.sqrt c, one_div_pos.mpr (Real.sqrt_pos.mpr hc), ?_⟩
  intro n q _ h hbase ℓ hℓ1 hℓ W _ _ ψ
  have hcnt := (hcount n h hbase ℓ hℓ1 hℓ).1
  obtain ⟨hhl, hk, _, _⟩ := hbase
  -- `n > 0`
  have hn : 0 < n := by
    by_contra hn0
    have : n = 0 := by omega
    subst this
    have : h.2.card = 0 := by
      rw [Finset.card_eq_zero]
      exact Finset.eq_empty_of_isEmpty _
    omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- the two highlighted partitions
  have hF1 := hier_facts k h hhl hk (k - (ℓ + 1)) (by omega)
  have hHl : IsHighlighted (hier h k (ℓ + 1)) := hF1.1
  have hHc : (hier h k (ℓ + 1)).2.card = ℓ + 1 := by
    rw [show hier h k (ℓ + 1) = splitMax^[k - (ℓ + 1)] h from rfl, hF1.2.1]
    omega
  have hne : (hier h k (ℓ + 1)).2.Nonempty := Finset.card_pos.mp (by omega)
  have hm : (hier h k (ℓ + 1)).2.max' hne ∈ (hier h k (ℓ + 1)).2 := Finset.max'_mem _ _
  have hsucc := hier_succ k ℓ h hℓ hℓ1 hne
  have h66 := lemma_6_6 (q := q) (hier h k (ℓ + 1)) (hier h k ℓ) ((hier h k (ℓ + 1)).2.max' hne)
    hHl ⟨by omega, hm, hsucc⟩ ψ
  -- the orbit sizes
  have hM1pos : (0 : ℝ) < (Mcoll h k (ℓ + 1)).card := by
    have hmem : hier h k (ℓ + 1) ∈ Mcoll h k (ℓ + 1) := by
      simp only [Mcoll, horbit, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨1, ?_⟩
      unfold permHPart permPart
      refine Prod.ext ?_ ?_
      · ext x y
        simp only [Setoid.comap_rel]
        rfl
      · ext y
        simp only [Finset.mem_map_equiv]
        rfl
    exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩
  have hratio : ((Mcoll h k ℓ).card : ℝ) / (Mcoll h k (ℓ + 1)).card ≤ 1 / (c * n) := by
    rw [div_le_div_iff₀ hM1pos (by positivity)]
    nlinarith [hcnt]
  have hsq : Real.sqrt (((Mcoll h k ℓ).card : ℝ) / (Mcoll h k (ℓ + 1)).card) ≤
      1 / Real.sqrt c / Real.sqrt n := by
    calc Real.sqrt (((Mcoll h k ℓ).card : ℝ) / (Mcoll h k (ℓ + 1)).card)
        ≤ Real.sqrt (1 / (c * n)) := Real.sqrt_le_sqrt hratio
      _ = 1 / Real.sqrt c / Real.sqrt n := by
        rw [Real.sqrt_div' 1 (by positivity : (0 : ℝ) ≤ c * n), Real.sqrt_one,
          Real.sqrt_mul hc.le, div_div]
  calc ‖app ((hlUniform (q := q) (Mcoll h k (ℓ + 1))).psiDel (W := W)
        (hlKS (Mcoll h k (ℓ + 1)))) ψ‖
      ≤ Real.sqrt (((Mcoll h k ℓ).card : ℝ) / (Mcoll h k (ℓ + 1)).card) *
        ‖app (liftA ((hlUniform (q := q) (Mcoll h k ℓ)).knowOp (hlKS (Mcoll h k ℓ)))) ψ‖ := h66
    _ ≤ 1 / Real.sqrt c / Real.sqrt n *
        ‖app (liftA ((hlUniform (q := q) (Mcoll h k ℓ)).knowOp (hlKS (Mcoll h k ℓ)))) ψ‖ :=
      mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
