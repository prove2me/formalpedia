-- Prove2me | solution 1 for Formalism.L2.Th1.Top.ThetaHomothety.herm_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:14:03.371207+00:00
-- url     : https://prove2.me/submissions/5ed21087-c402-4f54-a2e8-e71cb6c7086f

import Definitions.hex_90.hex_7b.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementM
import Definitions.hex_d9.hex_e2.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormTwelveCubedEqOneOfFiveLePrime
import Definitions.hex_62.hex_14.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_Taylor
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_b7.hex_be.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThetaAdditiveHomogeneousHomothety
import Theorems.hex_39.hex_91.Thm_Formalism_L2_Th1_F_Homog_herm_scale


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
open Formalism.L2.Th1.Top.ThetaHomothety
open Formalism.L2.Th1.F (scalePair opU herm th0 area taylor0 sgStar)
namespace Formalism.L2.Th1.Top.ThetaHomothety
theorem _root_.solution (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) (z x : ℂ) :
    herm (scalePair L c hc) (c * z) (c * x) = herm L z x := by
  exact Formalism.L2.Th1.F.Homog.herm_scale (L := L) (c := c) (hc := hc) z x
end Formalism.L2.Th1.Top.ThetaHomothety
