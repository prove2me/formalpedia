-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.slope_lower_of_base_settings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:42:14.541893+00:00
-- url     : https://prove2.me/submissions/3cb3b11f-9afc-4dea-9a1d-920598c01316

import Mathlib
import Definitions.hex_f7.hex_e3.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasBaseDegreeSettingStrict
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2a.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialShiftTotalStatement
import Definitions.hex_61.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PZhangLowerX
import Definitions.hex_f5.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SlopeLowerBaseSettings
import Theorems.hex_aa.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_Top_ppc_lower_of_setting
import Theorems.hex_0a.hex_c1.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_bad


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
namespace GlobalTheory.CompanionTheory.Ar.Top
theorem _root_.solution : ZhangLowerX.Statement → ∀ II : IntersectionSystem, IsIntersectionSystem II →
    ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) [Nonempty Ψ] (T : RootTower Ψ N) (Ch Cu rd Lval : ℝ),
    T.Proportional → 3 * (N - T.j) + 1 ≤ N →
    (∀ B : ℕ, 128 ≤ B → 4 * Fintype.card Ψ * N ^ 2 ≤ B → T.bad.card ≤ B → ∀ c,
      T.HasBaseDegreeSettingStrict II Ch Cu rd Lval B c) →
    T.SlopeLower II (Ch + Cu / 2) rd Lval := by
  intro hZ II hII Ψ _ _ N _ T Ch Cu rd Lval hP hN hset B hB1 hB2 hB3
  rw [RootTower.PPt, RootTower.volT, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ => ppc_lower_of_setting hZ hII T hP.1 hN hB2 (hset B hB1 hB2 hB3 c)
end GlobalTheory.CompanionTheory.Ar.Top
