-- Prove2me | solution 1 for Formalism.L2.Th1.Top.theta_additive_homogeneous_homothety
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:12:33.609152+00:00
-- url     : https://prove2.me/submissions/9442b9fc-da51-4a63-934c-f575f9e8b34f

import Definitions.hex_90.hex_7b.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementM
import Definitions.hex_d9.hex_e2.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormTwelveCubedEqOneOfFiveLePrime
import Definitions.hex_62.hex_14.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_Taylor
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_b7.hex_be.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThetaAdditiveHomogeneousHomothety
import Theorems.hex_db.hex_27.Thm_Formalism_L2_Th1_Top_ThetaHomothety_rescale_thetaProd
import Theorems.hex_ce.hex_9a.Thm_Formalism_L2_Th1_Top_ThetaHomothety_taylor0_scale
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_fc.hex_9e.Thm_Formalism_L2_Th1_F_Universal_IsU_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.CM (HasCMBy jInv)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.InvariantFactorPaths.G7 (at1)
namespace Formalism.L2.Th1.Top
theorem _root_.solution : ThetaZScale := by
  unfold ThetaZScale
  intro p _ L ι c hc ω₀ _ κ n _ _ r s
  unfold thetaZ
  rw [ThetaHomothety.rescale_thetaProd]
  congr 1
  funext k i
  ext m
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map, PowerSeries.coeff_map,
    ← ThetaHomothety.taylor0_scale L c hc ω₀ (s k i), PowerSeries.coeff_rescale, map_mul, map_pow]
  rfl
end Formalism.L2.Th1.Top
