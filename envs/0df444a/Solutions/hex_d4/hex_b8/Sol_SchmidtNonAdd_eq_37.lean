-- Prove2me | solution 1 for SchmidtNonAdd.eq_37
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T17:12:49.400039+00:00
-- url     : https://prove2.me/submissions/2ad7fba9-b7f3-45f4-bf0f-b84d29a24b44

import Mathlib
import Definitions.hex_97.hex_8d.Def_SchmidtNonAdd_Entanglement
import Theorems.hex_fb.hex_12.Thm_SchmidtNonAdd_theorem_2

open Filter Topology SchmidtNonAdd
open QAlgorithms.Papers.Independent.Information100.P80 (groupedPower)
open scoped Matrix ComplexOrder

noncomputable section

private def mcLift {ι : Type*} [DecidableEq ι] (ρ : Matrix ι ι ℂ) :
    Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then ρ p.1 q.1 else 0

private def mcVec {ι : Type*} [DecidableEq ι] (v : ι → ℂ) : ι × ι → ℂ :=
  fun p => if p.1 = p.2 then v p.1 else 0

private lemma rank_diagonal_eq_coherenceRankVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℂ) :
    (Matrix.diagonal v).rank = coherenceRankVec v := by
  classical
  let S : Submodule ℂ (ι → ℂ) :=
    { carrier := {y : ι → ℂ | ∀ i, v i = 0 → y i = 0}
      add_mem' := fun hx hy i hi => by simp [hx i hi, hy i hi]
      zero_mem' := fun i _ => rfl
      smul_mem' := fun c x hx i hi => by simp [hx i hi] }
  have hrange' : LinearMap.range (Matrix.diagonal v).mulVecLin = S := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩ i hi
      simp [Matrix.mulVec_diagonal, hi]
    · intro hy
      refine ⟨fun i => if v i = 0 then 0 else y i / v i, ?_⟩
      funext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]
      by_cases hi : v i = 0
      · simp [hi, hy i hi]
      · simp [hi, mul_div_cancel₀ _ hi]
  let e : S ≃ₗ[ℂ] (Function.support v → ℂ) :=
    { toFun := fun y i => y.1 i.1
      invFun := fun z => ⟨fun i => if h : v i ≠ 0 then z ⟨i, h⟩ else 0, by
        intro i hi; simp [hi]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun y => by
        ext i
        by_cases h : v i = 0
        · simp [h, y.2 i h]
        · simp [h]
      right_inv := fun z => by
        ext ⟨i, hi⟩
        simp [Function.mem_support.mp hi] }
  letI : Fintype (Function.support v) := Set.Finite.fintype (Set.toFinite _)
  rw [Matrix.rank, hrange', e.finrank_eq, Module.finrank_fintype_fun_eq_card,
    coherenceRankVec, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

private lemma schmidtNumber_mcLift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) :
    schmidtNumber (mcLift ρ) = coherenceNumber ρ := by
  unfold schmidtNumber coherenceNumber
  congr 1
  ext k
  constructor
  · rintro ⟨m, w, hrank, hsum⟩
    have hoff : ∀ a i j, i ≠ j → w a (i, j) = 0 := by
      intro a i j hij
      have hdiag : (∑ b, proj (w b)) (i, j) (i, j) = 0 := by
        rw [← hsum]
        simp [mcLift, hij]
      have hre : ∑ b : Fin m, Complex.normSq (w b (i, j)) = 0 := by
        have h0 := congrArg Complex.re hdiag
        simp only [Matrix.sum_apply, proj, Matrix.of_apply, Complex.re_sum,
          Complex.zero_re] at h0
        convert h0 using 1
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
        Complex.normSq_nonneg (w b (i, j)))).mp hre a (Finset.mem_univ a)
      exact Complex.normSq_eq_zero.mp hzero
    refine ⟨m, fun a i => w a (i, i), ?_, ?_⟩
    · intro a
      have hmat : Matrix.of (fun i j => w a (i, j)) = Matrix.diagonal (fun i => w a (i, i)) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.diagonal, hij, hoff a i j hij]
      have hr : schmidtRank (w a) = coherenceRankVec (fun i => w a (i, i)) := by
        rw [schmidtRank, hmat, rank_diagonal_eq_coherenceRankVec]
      linarith [hrank a]
    · ext i j
      have h := congrFun (congrFun hsum (i, i)) (j, j)
      simpa [mcLift, proj, Matrix.sum_apply] using h
  · rintro ⟨m, v, hrank, hsum⟩
    refine ⟨m, fun a => mcVec (v a), ?_, ?_⟩
    · intro a
      have hmat : Matrix.of (fun i j => mcVec (v a) (i, j)) = Matrix.diagonal (v a) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [mcVec]
        · simp [mcVec, Matrix.diagonal, hij]
      rw [schmidtRank, hmat, rank_diagonal_eq_coherenceRankVec]
      exact hrank a
    · ext ⟨i, j⟩ ⟨i', j'⟩
      by_cases h : i = j ∧ i' = j'
      · obtain ⟨rfl, rfl⟩ := h
        have h' := congrFun (congrFun hsum i) i'
        simpa [mcLift, mcVec, proj, Matrix.sum_apply] using h'
      · have hzero : ∀ a : Fin m, mcVec (v a) (i, j) * star (mcVec (v a) (i', j')) = 0 := by
          intro a
          by_cases h1 : i = j
          · have h2 : i' ≠ j' := fun h2 => h ⟨h1, h2⟩
            simp [mcVec, h2]
          · simp [mcVec, h1]
        simp only [mcLift, h, ite_false, proj, Matrix.of_apply, Matrix.sum_apply]
        symm
        exact Finset.sum_eq_zero fun a _ => hzero a

private lemma omegaHat_eq_mcLift (α : ℝ) :
    omegaHat α = mcLift (omega α) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [omegaHat, omega, mcLift, maxCoh, maxEntVec2, proj]

private lemma groupedPower_mcLift {ι : Type*} [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) (n : ℕ) :
    groupedPower (mcLift ρ) n = mcLift (tensorPow ρ n) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [groupedPower, mcLift, tensorPow, Matrix.of_apply]
  by_cases h : a = b ∧ a' = b'
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [if_neg h]
    have hex : ∃ k : Fin n, ¬ (a k = b k ∧ a' k = b' k) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext fun k => (hall k).1, funext fun k => (hall k).2⟩
    obtain ⟨k, hk⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

private lemma entCostSeq_omegaHat (α : ℝ) :
    entCostSeq (omegaHat α) = cohCostSeq (omega α) := by
  funext n
  simp only [entCostSeq, cohCostSeq]
  rw [omegaHat_eq_mcLift, groupedPower_mcLift, schmidtNumber_mcLift]

private lemma regEntCost_omegaHat (α : ℝ) :
    regEntCost (omegaHat α) = regCoherenceCost (omega α) := by
  simp only [regEntCost, regCoherenceCost, entCostSeq_omegaHat]

theorem solution (α : ℝ) (hα0 : 0 < α) (hα : α ≤ Real.sqrt 2 - 1) :
    Tendsto (entCostSeq (omegaHat α)) atTop (𝓝 (regEntCost (omegaHat α))) ∧
      1 / (⌊1 / Real.logb 2 (α + 1)⌋ : ℝ) ≥ regEntCost (omegaHat α) ∧
      regEntCost (omegaHat α) ≥ Real.logb 2 (α + 1) ∧
      ((∃ m : ℤ, 1 / Real.logb 2 (α + 1) = m) →
        regEntCost (omegaHat α) = Real.logb 2 (α + 1)) := by
  rw [entCostSeq_omegaHat, regEntCost_omegaHat]
  obtain ⟨hlim, hup, hlo⟩ := SchmidtNonAdd.theorem_2 α hα0 hα
  refine ⟨hlim, hup, hlo, ?_⟩
  rintro ⟨m, hm⟩
  have hfl : (⌊1 / Real.logb 2 (α + 1)⌋ : ℝ) = 1 / Real.logb 2 (α + 1) := by
    rw [hm, Int.floor_intCast]
  rw [hfl, one_div_one_div] at hup
  exact le_antisymm hup hlo
