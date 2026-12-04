-- Prove2me | solution 2 for PositivityTheory.Xgp.t_per_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:35:54.666595+00:00
-- url     : https://prove2.me/submissions/0c07805c-aad0-4eb1-947d-a9484e0dfd68

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_8b.hex_69.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LeviDiagonalOfIsPeriodChart
import Definitions.hex_e9.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDensityDiagonalLeviStatement
import Definitions.hex_74.hex_4d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPerPoint
import Theorems.hex_f9.hex_c7.Thm_PositivityTheory_Xgp_per_point_levi_sum
import Theorems.hex_35.hex_18.Thm_PositivityTheory_Xgp_per_point_prod_pairs
import Theorems.hex_4f.hex_05.Thm_PositivityTheory_Xgp_per_point_card_pairs
import Theorems.hex_43.hex_6e.Thm_GlobalTheory_T_monge_ampere_density_diagonal_levi
import Theorems.hex_fd.hex_d7.Thm_PositivityTheory_Xgp_per_diag_PerDiag_PlurRe_congr
import Theorems.hex_30.hex_19.Thm_PositivityTheory_Xgp_per_diag_levi_diagonal_of_isPeriodChart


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
namespace PositivityTheory.Xgp
theorem _root_.solution : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas e X) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ), j ≤ N → ∀ (pot : Ψ × Fin N → LocPot X) (x : X) (V : Set X) (g : Ψ → X → Matrix (Fin N) (Fin N) ℂ), IsPeriodChart A j pot x V g → e = antisymDegree Ψ N → ∀ k, x ∈ (A.chart k).source → ∃ ν : ℝ, 0 ≤ ν ∧ (IsFlagImmersionAt A g x → 0 < ν) ∧ ∀ c : Ψ × Fin N → ℝ, locDens A (fun _ => sumPot c pot) k (A.chart k x) = ν * ∏ τ : Ψ, ∏ i : Fin N, ∏ l ∈ Finset.Ioi i, ∑ m ∈ Finset.Ico i l, c (τ, m) := by
  intro e X _ A Ψ _ _ N j hj pot x V g hP he k hx
  obtain ⟨Lm, hcd, hlevi, hinj⟩ :=
    per_diag.levi_diagonal_of_isPeriodChart e X A Ψ N j hj pot x V g hP k hx
  have hcard : Fintype.card (Ψ × Pairs N) = e := by
    rw [Fintype.card_prod, card_pairs, he, antisymDegree]
  let eq : Fin e ≃ Ψ × Pairs N := (Fintype.equivFinOfCardEq hcard).symm
  let M : Matrix (Fin e) (Fin e) ℂ :=
    LinearMap.toMatrix' ((LinearMap.funLeft ℂ ℂ (eq : Fin e → Ψ × Pairs N)) ∘ₗ Lm)
  have hM : ∀ v, M *ᵥ v = fun r => Lm v (eq r) := by
    intro v
    simp [M, LinearMap.toMatrix'_mulVec, LinearMap.funLeft]
    rfl
  refine ⟨(e.factorial : ℝ) * (2 / Real.pi) ^ e * (1 / 2) ^ e * ‖M.det‖ ^ 2, by positivity, ?_, ?_⟩
  · intro hI
    have hinjM : Function.Injective M.mulVec := by
      intro v w h
      apply hinj hI
      funext t
      have h1 := congrFun h (eq.symm t)
      simpa [hM] using h1
    have hu : IsUnit M := Matrix.mulVec_injective_iff_isUnit.1 hinjM
    have hdet : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).1 hu).ne_zero
    have hpos : 0 < ‖M.det‖ := norm_pos_iff.2 hdet
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  · intro c
    let f : Ψ × Fin N → (Fin e → ℂ) → ℝ := fun p => (pot p).φ x ∘ (A.chart k).symm
    have hx' : (A.chart k).symm (A.chart k x) = x := (A.chart k).left_inv hx
    have hloc : locDens A (fun _ => sumPot c pot) k (A.chart k x)
        = maDens (fun _ => fun y => ∑ p ∈ Finset.univ, c p * f p y) (A.chart k x) := by
      unfold locDens
      rw [hx']
      rfl
    obtain ⟨hC, hL⟩ := levi_sum Finset.univ c f (A.chart k x) (fun p => hcd p)
    let dd : Fin e → ℝ := fun r => 1 / 2 * ∑ m ∈ Finset.Ico (eq r).2.1.1 (eq r).2.1.2, c ((eq r).1, m)
    have hprod : ∏ r, dd r = (1 / 2) ^ e *
        ∏ τ : Ψ, ∏ i : Fin N, ∏ l ∈ Finset.Ioi i, ∑ m ∈ Finset.Ico i l, c (τ, m) := by
      rw [Fintype.prod_equiv eq dd (fun t => 1 / 2 * ∑ m ∈ Finset.Ico t.2.1.1 t.2.1.2, c (t.1, m))
        (fun r => rfl)]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard, Fintype.prod_prod_type]
      congr 1
      refine Finset.prod_congr rfl (fun τ _ => ?_)
      exact prod_pairs (fun i l => ∑ m ∈ Finset.Ico i l, c (τ, m))
    rw [hloc, GlobalTheory.T.monge_ampere_density_diagonal_levi e _ (A.chart k x) dd M hC ?_]
    · rw [hprod]
      ring
    · intro v
      rw [hL v, hM v]
      have h2 : ∀ p, levi (f p) (A.chart k x) v = ∑ q : Pairs N,
          if q.1.1 ≤ p.2 ∧ p.2 < q.1.2 then 1 / 2 * ‖Lm v (p.1, q)‖ ^ 2 else 0 := fun p => hlevi p v
      simp_rw [h2]
      rw [Fintype.sum_equiv eq (fun r => dd r * ‖Lm v (eq r)‖ ^ 2)
        (fun t => 1 / 2 * (∑ m ∈ Finset.Ico t.2.1.1 t.2.1.2, c (t.1, m)) * ‖Lm v t‖ ^ 2) (fun r => rfl)]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      simp_rw [mul_ite, mul_zero]
      rw [← Finset.sum_filter]
      have hI : Finset.univ.filter (fun m : Fin N => q.1.1 ≤ m ∧ m < q.1.2) = Finset.Ico q.1.1 q.1.2 := by
        ext m
        simp [Finset.mem_Ico]
      rw [hI, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      ring
end PositivityTheory.Xgp
