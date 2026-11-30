-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_Flat_Bound__abs_ep_le_c4974550d733
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:54:52.868219+00:00
-- url     : https://prove2.me/submissions/c5918868-b863-4067-8a94-f700d11be5d6

import Mathlib
import Definitions.hex_7f.hex_ff.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PropFTop
import Definitions.hex_92.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HBBound
import Definitions.hex_b0.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DegreeOfIsIntersectionSystem
import Definitions.hex_b2.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_MetricLocal
import Definitions.hex_25.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PrimeLogSum
import Definitions.hex_59.hex_2f.Def_Development_AutomorphicSpectrum_RootSurvey_GeometrySurvey_ExistsTopDegreeCoefficientFormAndEqOnTopForms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Bound₂
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
variable (T : RootTower Ψ N) (II : IntersectionSystem)
omit [Fintype Ψ] [DecidableEq Ψ]
namespace GlobalTheory.CompanionTheory.Ar.Flat.Bound₂
theorem _root_.solution {j p : ℕ} (hj : j ≤ N) (hp : 2 ≤ p) (fr : ℕ → Ψ ⊕ Ψ) : |ep N j p fr| ≤ N / ((p : ℝ) - 1) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hj' : (j : ℝ) ≤ N := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hr0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hr1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hg : HasSum (fun n : ℕ => ((p : ℝ)⁻¹) ^ (n + 1) * N) (N / ((p : ℝ) - 1)) := by
    have := ((hasSum_geometric_of_lt_one hr0 hr1).mul_right (p : ℝ)⁻¹).mul_right (N : ℝ)
    have e : (1 - (p : ℝ)⁻¹)⁻¹ * (p : ℝ)⁻¹ * N = N / ((p : ℝ) - 1) := by
      have : (p : ℝ) ≠ 0 := by linarith
      have := h1.ne'
      field_simp
    rw [e] at this
    simpa only [pow_succ] using this
  have hrk : ∀ s : Ψ ⊕ Ψ, 0 ≤ rk N j s ∧ rk N j s ≤ N := by
    rintro (s | s) <;> simp only [rk] <;> constructor <;> linarith
  have hle : ∀ n : ℕ, ((p : ℝ)⁻¹) ^ (n + 1) * rk N j (fr n) ≤ ((p : ℝ)⁻¹) ^ (n + 1) * N := fun n =>
    mul_le_mul_of_nonneg_left (hrk _).2 (by positivity)
  have hnn : ∀ n : ℕ, 0 ≤ ((p : ℝ)⁻¹) ^ (n + 1) * rk N j (fr n) := fun n => mul_nonneg (by positivity) (hrk _).1
  have hs := Summable.of_nonneg_of_le hnn hle hg.summable
  have hU := hs.tsum_le_tsum hle hg.summable
  rw [hg.tsum_eq] at hU
  have hL : 0 ≤ ∑' n : ℕ, ((p : ℝ)⁻¹) ^ (n + 1) * rk N j (fr n) := tsum_nonneg hnn
  have a1 : (j : ℝ) / ((p : ℝ) - 1) ≤ N / ((p : ℝ) - 1) := by gcongr
  have a2 : 0 ≤ (j : ℝ) / ((p : ℝ) - 1) := by positivity
  unfold ep
  exact abs_le.2 ⟨by linarith, by linarith⟩
end GlobalTheory.CompanionTheory.Ar.Flat.Bound₂
