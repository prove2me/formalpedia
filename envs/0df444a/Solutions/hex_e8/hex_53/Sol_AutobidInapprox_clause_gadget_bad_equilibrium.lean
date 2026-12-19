-- Prove2me | solution 1 for AutobidInapprox.clause_gadget_bad_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:42:06.549019+00:00
-- url     : https://prove2.me/submissions/dce15c75-10ed-4892-b21b-ec306dbb61fa

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_36.hex_5c.Def_AutobidInapprox_ClauseGadget
import Theorems.hex_fb.hex_d2.Thm_AutobidInapprox_clause_gadget_msafe_others

noncomputable section
open Classical
open AutobidInapprox

namespace CGB

variable (k : ℕ) (ε M : ℝ)

lemma one_ne : (1 : Fin (k + 2)) ≠ 0 := by simp [Fin.ext_iff]

lemma vC0 : (clauseGadget k ε M).val 0 0 = 1 + ε := by simp [clauseGadget]
lemma vC1 : (clauseGadget k ε M).val 0 1 = (1 + ε) / M := by simp [clauseGadget]
lemma vI0 : (clauseGadget k ε M).val 1 0 = 0 := by simp [clauseGadget, one_ne k]
lemma vI1 : (clauseGadget k ε M).val 1 1 = 1 := by simp [clauseGadget, one_ne k]
lemma vL0 (i : Fin (k + 2)) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    (clauseGadget k ε M).val i 0 = 1 / M := by simp [clauseGadget, h0, h1]
lemma vL1 (i : Fin (k + 2)) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    (clauseGadget k ε M).val i 1 = 0 := by simp [clauseGadget, h0, h1]

def mm : Fin (k + 2) → ℝ := fun i => if i = 0 then M else 1
def xx : Fin (k + 2) → Fin 2 → ℝ := fun i _ => if i = 0 then 1 else 0

lemma m0 : mm k M 0 = M := by simp [mm]
lemma mO (i : Fin (k + 2)) (h0 : i ≠ 0) : mm k M i = 1 := by simp [mm, h0]
lemma x0 (j : Fin 2) : xx k 0 j = 1 := by simp [xx]
lemma xO (i : Fin (k + 2)) (h0 : i ≠ 0) (j : Fin 2) : xx k i j = 0 := by simp [xx, h0]

lemma ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ B) :
    I.highestOther m i j ≤ B := by
  unfold Instance.highestOther
  refine (Finset.fold_max_le B).2 ⟨hB, fun k hk => h k ?_⟩
  simp at hk; exact hk

lemma sum_only0 (f : Fin (k + 2) → ℝ) (hf : ∀ i, i ≠ 0 → f i = 0) : ∑ i, f i = f 0 := by
  rw [Finset.sum_eq_single 0 (fun b _ hb => hf b hb) (by simp)]

end CGB

theorem solution (k : ℕ) (ε M : ℝ) (hε : 0 < ε) (hM : 1 + ε < M) :
    ∃ (m : Fin (k + 2) → ℝ) (x : Fin (k + 2) → Fin 2 → ℝ),
      (clauseGadget k ε M).IsEquilibrium m x ∧
      (clauseGadget k ε M).welfare x = (1 + ε) * (1 + 1 / M) ∧
      ∀ μ : ℝ, μ < 1 - 1 / M → ∀ l : Fin (k + 2), l ≠ 0 → l ≠ 1 →
        m l < (clauseGadget k ε M).msafe μ l := by
  set I := clauseGadget k ε M with hI
  have hM0 : 0 < M := by linarith
  have hM1 : 1 < M := by linarith
  have bid : ∀ i j, I.bid (CGB.mm k M) i j = CGB.mm k M i * I.val i j := fun _ _ => rfl
  -- all competing bids on item 0 are at most `1/M`, on item 1 at most `1`
  have b0 : ∀ i, i ≠ 0 → I.bid (CGB.mm k M) i 0 ≤ 1 / M := by
    intro i h0
    rw [bid, CGB.mO k M i h0]
    by_cases h1 : i = 1
    · subst h1; rw [CGB.vI0, mul_zero]; positivity
    rw [CGB.vL0 k ε M i h0 h1]; linarith
  have b1 : ∀ i, i ≠ 0 → I.bid (CGB.mm k M) i 1 ≤ 1 := by
    intro i h0
    rw [bid, CGB.mO k M i h0]
    by_cases h1 : i = 1
    · subst h1; rw [CGB.vI1]; linarith
    rw [CGB.vL1 k ε M i h0 h1]; linarith
  have bC0 : I.bid (CGB.mm k M) 0 0 = M * (1 + ε) := by rw [bid, CGB.m0, CGB.vC0]
  have bC1 : I.bid (CGB.mm k M) 0 1 = 1 + ε := by rw [bid, CGB.m0, CGB.vC1]; field_simp
  have hres : ∀ i j, I.effReserve i j = 0 := by
    intro i j; simp [Instance.effReserve, hI, clauseGadget]
  have price : ∀ i j, I.price (CGB.mm k M) i j = max 0 (I.highestOther (CGB.mm k M) i j) := by
    intro i j; simp only [Instance.price, hres]
  have hoC0 : I.highestOther (CGB.mm k M) 0 0 ≤ 1 / M :=
    CGB.ho_le I _ 0 0 _ (by positivity) b0
  have hoC1 : I.highestOther (CGB.mm k M) 0 1 ≤ 1 :=
    CGB.ho_le I _ 0 1 _ zero_le_one b1
  have pC0 : I.price (CGB.mm k M) 0 0 ≤ 1 / M := by
    rw [price]; exact max_le (by positivity) hoC0
  have pC1 : I.price (CGB.mm k M) 0 1 ≤ 1 := by rw [price]; exact max_le zero_le_one hoC1
  have hIM : I.M = M := rfl
  have heq : I.IsEquilibrium (CGB.mm k M) (CGB.xx k) := by
    refine ⟨fun i => ?_, fun i j => ?_, fun i j hx => ?_, fun j => ?_, fun i => ?_, fun i hi => ?_⟩
    · rw [hIM]
      by_cases h0 : i = 0
      · subst h0; rw [CGB.m0]; exact ⟨hM1.le, le_rfl⟩
      rw [CGB.mO k M i h0]; exact ⟨le_rfl, hM1.le⟩
    · by_cases h0 : i = 0
      · subst h0; rw [CGB.x0]; exact ⟨zero_le_one, le_rfl⟩
      rw [CGB.xO k i h0]; exact ⟨le_rfl, zero_le_one⟩
    · by_cases h0 : i = 0
      · subst h0
        rw [hres]
        have hj01 : j = 0 ∨ j = 1 := by fin_cases j <;> simp
        rcases hj01 with rfl | rfl
        · refine ⟨fun i' => ?_, by rw [bC0]; positivity⟩
          rw [bC0]
          by_cases h' : i' = 0
          · subst h'; rw [bC0]
          · have := b0 i' h'
            have : 1 / M ≤ 1 := by rw [div_le_one hM0]; linarith
            nlinarith
        · refine ⟨fun i' => ?_, by rw [bC1]; linarith⟩
          rw [bC1]
          by_cases h' : i' = 0
          · subst h'; rw [bC1]
          · have := b1 i' h'; linarith
      rw [CGB.xO k i h0] at hx; exact absurd hx (lt_irrefl 0)
    · have hs : ∑ i, CGB.xx k i j = 1 := by
        rw [CGB.sum_only0 k _ (fun i h0 => CGB.xO k i h0 j), CGB.x0]
      exact ⟨le_of_eq hs, fun h => absurd hs (ne_of_lt h)⟩
    · simp only [Fin.sum_univ_two]
      by_cases h0 : i = 0
      · subst h0
        rw [CGB.x0, CGB.x0, CGB.vC0, CGB.vC1]
        have : 1 / M ≤ (1 + ε) / M := by
          apply div_le_div_of_nonneg_right _ hM0.le; linarith
        linarith
      rw [CGB.xO k i h0, CGB.xO k i h0]; simp
    · simp only [Fin.sum_univ_two]
      by_cases h0 : i = 0
      · subst h0; exfalso; apply hi; rw [CGB.m0, hIM]
      rw [CGB.xO k i h0, CGB.xO k i h0]; simp
  refine ⟨CGB.mm k M, CGB.xx k, heq, ?_, ?_⟩
  · unfold Instance.welfare
    rw [CGB.sum_only0 k _ (fun i h0 => by simp [CGB.xO k i h0])]
    simp only [Fin.sum_univ_two, CGB.x0]
    rw [CGB.vC0, CGB.vC1]
    field_simp
  · intro μ hμ l hl0 hl1
    rw [(clause_gadget_msafe_others k ε μ M hε hM).2 l hl0 hl1, CGB.mO k M l hl0]
    have : 1 / M * M = 1 := by field_simp
    nlinarith
