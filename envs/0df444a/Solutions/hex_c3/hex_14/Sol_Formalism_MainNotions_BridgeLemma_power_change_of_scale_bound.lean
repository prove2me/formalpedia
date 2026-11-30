-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.power_change_of_scale_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:56:33.306053+00:00
-- url     : https://prove2.me/submissions/85ed69c6-60fb-4546-9ee9-68eb41b29ca8

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Theorems.hex_ad.hex_5c.Thm_Formalism_MainNotions_BridgeLemma_one_le_max_self_inv
import Theorems.hex_80.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_pow_le_max_inv_pow
import Theorems.hex_e0.hex_b9.Thm_Formalism_MainNotions_BridgeLemma_inv_pow_le_max_inv_pow
import Theorems.hex_9a.hex_39.Thm_Formalism_MainNotions_BridgeLemma_one_le_pow_mul_max_inv_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.Cnt MeasureTheory
open scoped ENNReal
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (d d' τ F' : ℝ) (E E' e0 s K : ℕ) (hd : 0 < d) (hτ : 0 < τ) (hd' : d' = d * τ) (hF : 0 ≤ F')
    (h1 : E = 2 * e0 + (2 * s + 4)) (h2 : 2 * e0 + 4 = E' + 2 * s) (hK : 2 * s + 4 ≤ K) :
    F' * d' ^ E' ≤ (τ ^ (2 * e0) * F') * d ^ E * (max d' d'⁻¹) ^ K * (max d d⁻¹) ^ K := by
  have hd0 : 0 < d' := by rw [hd']; positivity
  have A : 1 ≤ d ^ (2 * s + 4) * (max d d⁻¹) ^ K := one_le_pow_mul_max_inv_pow hd hK
  have hmu := one_le_max_self_inv hd0
  have B : d' ^ E' ≤ d' ^ (2 * e0) * (max d' d'⁻¹) ^ K := by
    have e : d' ^ E' = d' ^ (2 * e0) * (d' ^ 4 * (d'⁻¹) ^ (2 * s)) := by
      have : d' ^ E' * d' ^ (2 * s) = d' ^ (2 * e0) * d' ^ 4 := by rw [← pow_add, ← pow_add, h2]
      have h3 : d' ^ (2 * s) * (d'⁻¹) ^ (2 * s) = 1 := by rw [← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow]
      calc d' ^ E' = d' ^ E' * (d' ^ (2 * s) * (d'⁻¹) ^ (2 * s)) := by rw [h3, mul_one]
        _ = (d' ^ E' * d' ^ (2 * s)) * (d'⁻¹) ^ (2 * s) := by ring
        _ = _ := by rw [this]; ring
    rw [e]
    have h4 : d' ^ 4 * (d'⁻¹) ^ (2 * s) ≤ (max d' d'⁻¹) ^ K := by
      calc d' ^ 4 * (d'⁻¹) ^ (2 * s) ≤ (max d' d'⁻¹) ^ 4 * (max d' d'⁻¹) ^ (2 * s) :=
            mul_le_mul (pow_le_max_inv_pow hd0 4) (inv_pow_le_max_inv_pow hd0 _) (by positivity) (by positivity)
        _ = (max d' d'⁻¹) ^ (4 + 2 * s) := by rw [pow_add]
        _ ≤ (max d' d'⁻¹) ^ K := pow_le_pow_right₀ hmu (by omega)
    gcongr
  have e2 : (τ ^ (2 * e0) * F') * d ^ E * (max d' d'⁻¹) ^ K * (max d d⁻¹) ^ K =
      F' * (d' ^ (2 * e0) * (max d' d'⁻¹) ^ K) * (d ^ (2 * s + 4) * (max d d⁻¹) ^ K) := by
    rw [h1, pow_add, hd', mul_pow]; ring
  rw [e2]
  have n1 : 0 ≤ F' * (d' ^ (2 * e0) * (max d' d'⁻¹) ^ K) := by positivity
  calc F' * d' ^ E' ≤ F' * (d' ^ (2 * e0) * (max d' d'⁻¹) ^ K) := by gcongr
    _ = F' * (d' ^ (2 * e0) * (max d' d'⁻¹) ^ K) * 1 := by ring
    _ ≤ _ := by gcongr
end Formalism.MainNotions.BridgeLemma
