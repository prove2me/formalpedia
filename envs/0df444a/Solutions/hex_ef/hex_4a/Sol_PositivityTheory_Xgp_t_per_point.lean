-- Prove2me | solution 1 for PositivityTheory.Xgp.t_per_point
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:26:59.15012+00:00
-- url     : https://prove2.me/submissions/254c4196-f171-416f-bd5f-5685f65e7911

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_8b.hex_69.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LeviDiagonalOfIsPeriodChart
import Definitions.hex_e9.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDensityDiagonalLeviStatement
import Definitions.hex_74.hex_4d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPerPoint
import Theorems.hex_30.hex_19.Thm_PositivityTheory_Xgp_per_diag_levi_diagonal_of_isPeriodChart
import Theorems.hex_e9.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_PB_MaDiag_maDens_diag_levi
import Theorems.hex_f9.hex_c7.Thm_PositivityTheory_Xgp_per_point_levi_sum
import Theorems.hex_4f.hex_05.Thm_PositivityTheory_Xgp_per_point_card_pairs
import Theorems.hex_35.hex_18.Thm_PositivityTheory_Xgp_per_point_prod_pairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open PositivityTheory.Xgp.per_point

open Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB
open GroundTheory.Heights₂.Heights

set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

 theorem solution :
    ∀ (e : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas e X)
      (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ), j ≤ N →
      ∀ (pot : Ψ × Fin N → LocPot X) (x : X) (V : Set X)
        (g : Ψ → X → Matrix (Fin N) (Fin N) ℂ),
      IsPeriodChart A j pot x V g → e = antisymDegree Ψ N →
      ∀ k, x ∈ (A.chart k).source → ∃ ν : ℝ, 0 ≤ ν ∧
        (IsFlagImmersionAt A g x → 0 < ν) ∧ ∀ c : Ψ × Fin N → ℝ,
        locDens A (fun _ => sumPot c pot) k (A.chart k x) =
          ν * ∏ τ : Ψ, ∏ i : Fin N, ∏ l ∈ Finset.Ioi i,
            ∑ m ∈ Finset.Ico i l, c (τ, m) := by
  intro e X _ A Ψ _ _ N j hj pot x V g hP hdim k hx
  classical
  obtain ⟨Lm, hcd, hlev, hinj⟩ :=
    PositivityTheory.Xgp.per_diag.levi_diagonal_of_isPeriodChart
      e X A Ψ N j hj pot x V g hP k hx
  let ε : Fin e ≃ Ψ × Pairs N := Fintype.equivOfCardEq (by
    simpa only [Fintype.card_fin, Fintype.card_prod,
      PositivityTheory.Xgp.per_point.card_pairs, antisymDegree] using hdim)
  let B : (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ) :=
    { toFun := fun v i => Lm v (ε i)
      map_add' := by intro v w; funext i; simp
      map_smul' := by intro c v; funext i; simp }
  let M : Matrix (Fin e) (Fin e) ℂ := LinearMap.toMatrix' B
  have hMv (v : Fin e → ℂ) (i : Fin e) : (M *ᵥ v) i = Lm v (ε i) := by
    simp [M, B]
  let ν : ℝ := (e.factorial : ℝ) * (2 / Real.pi) ^ e * (1 / 2 : ℝ) ^ e * ‖M.det‖ ^ 2
  have hfac : 0 < (e.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos e
  refine ⟨ν, ?_, ?_, ?_⟩
  · dsimp [ν]
    positivity
  · intro himm
    have hM : Function.Injective M.mulVec := by
      intro v w hvw
      apply hinj himm
      funext q
      obtain ⟨i, rfl⟩ := ε.surjective q
      simpa only [hMv] using congrFun hvw i
    have hdet : M.det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp hM)).ne_zero
    dsimp [ν]
    positivity
  · intro c
    let f : (Ψ × Fin N) → (Fin e → ℂ) → ℝ :=
      fun p => (pot p).φ x ∘ (A.chart k).symm
    let φ : (Fin e → ℂ) → ℝ := fun y => ∑ p, c p * f p y
    let a : Ψ × Pairs N → ℝ :=
      fun q => ∑ m ∈ Finset.Ico q.2.1.1 q.2.1.2, c (q.1, m)
    let dd : Fin e → ℝ := fun i => (1 / 2 : ℝ) * a (ε i)
    have hφ := PositivityTheory.Xgp.per_point.levi_sum Finset.univ c f (A.chart k x) hcd
    have hweight (v : Fin e → ℂ) :
        (∑ p : Ψ × Fin N, c p * ∑ q : Pairs N,
          if q.1.1 ≤ p.2 ∧ p.2 < q.1.2
            then (1 / 2 : ℝ) * ‖Lm v (p.1, q)‖ ^ 2 else 0) =
        ∑ q : Ψ × Pairs N, a q * ((1 / 2 : ℝ) * ‖Lm v q‖ ^ 2) := by
      simp only [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      calc
        _ = ∑ m : Fin N, if m ∈ Finset.Ico q.1.1 q.1.2
            then c (τ, m) * ((1 / 2 : ℝ) * ‖Lm v (τ, q)‖ ^ 2) else 0 := by
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [Finset.mem_Ico, mul_ite, mul_zero]
        _ = (∑ m ∈ Finset.Ico q.1.1 q.1.2, c (τ, m)) *
            ((1 / 2 : ℝ) * ‖Lm v (τ, q)‖ ^ 2) := by
          simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_mul]
        _ = _ := rfl
    have hdiag (v : Fin e → ℂ) : levi φ (A.chart k x) v =
        ∑ i, dd i * ‖(M *ᵥ v) i‖ ^ 2 := by
      change levi (fun y => ∑ p, c p * f p y) (A.chart k x) v = _
      rw [hφ.2 v]
      simp_rw [show ∀ p, levi (f p) (A.chart k x) v =
          ∑ q : Pairs N, if q.1.1 ≤ p.2 ∧ p.2 < q.1.2
            then (1 / 2 : ℝ) * ‖Lm v (p.1, q)‖ ^ 2 else 0 from fun p => hlev p v]
      rw [hweight v, ← ε.sum_comp (fun q => a q * ((1 / 2 : ℝ) * ‖Lm v q‖ ^ 2))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hMv]
      dsimp [dd]
      ring
    have hprod : (∏ i, dd i) = (1 / 2 : ℝ) ^ e *
        ∏ τ : Ψ, ∏ i : Fin N, ∏ l ∈ Finset.Ioi i,
          ∑ m ∈ Finset.Ico i l, c (τ, m) := by
      simp only [dd, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [ε.prod_comp a, Fintype.prod_prod_type]
      exact Finset.prod_congr rfl fun τ _ =>
        PositivityTheory.Xgp.per_point.prod_pairs (fun i l => ∑ m ∈ Finset.Ico i l, c (τ, m))
    simp only [locDens, sumPot, (A.chart k).left_inv hx]
    change maDens (fun (_ : Fin e) y =>
      ∑ p, c p * (pot p).φ x ((A.chart k).symm y)) (A.chart k x) = _
    change maDens (fun _ => φ) (A.chart k x) = _
    rw [GlobalTheory.CompanionTheory.Ar.PB.MaDiag.maDens_diag_levi
      e φ (A.chart k x) dd M hφ.1 hdiag, hprod]
    dsimp [ν]
    ring

