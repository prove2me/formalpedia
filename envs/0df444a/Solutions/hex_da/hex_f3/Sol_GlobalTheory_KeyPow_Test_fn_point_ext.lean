-- Prove2me | solution 1 for GlobalTheory.KeyPow.Test.fn_point_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:07:24.692371+00:00
-- url     : https://prove2.me/submissions/ed1c5c95-d795-46f0-bb18-42ccfdddd90b

import Mathlib
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_85.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsDiffSumSmulOfIsLieComb
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_8f.hex_ef.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_IsLocalModelOfIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyPow GlobalTheory.KeyPow.Test
namespace GlobalTheory.KeyPow.Test
theorem _root_.solution (V : (Sp ℂ).Opens) (f g : Γ(Sp ℂ, V))
    (h : ⊤ ≤ V → valAt' (𝟙 (Sp ℂ)) V f = valAt' (𝟙 (Sp ℂ)) V g) : f = g := by
  by_cases hV : ⊤ ≤ V
  · exact (TorusAlg.valAt'_id_bijective V (top_unique hV)).1.1 (h hV)
  · have : V = ⊥ := eq_bot_iff.2 fun x hx => hV fun y _ => by
      rwa [show y = x from Subsingleton.elim (α := PrimeSpectrum ℂ) _ _]
    subst this
    exact Subsingleton.elim _ _
end GlobalTheory.KeyPow.Test
