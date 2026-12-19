-- Prove2me | solution 1 for GlobalTheory.HilbertThetaSeries.CmpP.pint_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T16:33:37.728432+00:00
-- url     : https://prove2.me/submissions/45ba4887-0b5f-4612-90bb-063b8d65e5bb

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_7a.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ScalarStabilizers_FinSupp
import Definitions.hex_5c.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_IsDelNeZeroCoprimeDenominatorsDifferentGenerator
import Definitions.hex_b0.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsDifferentGeneratorTotallyPositiveTranslate
import Definitions.hex_62.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_MaximalCompactGL2FiniteAdeleCharacterization
import Definitions.hex_d1.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_NotDvdAbsNormOfNotMem
import Definitions.hex_20.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsInGScalarMulAndAbsNormDetMulAbsFEq
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_15.hex_2e.Thm_GlobalTheory_ClassMin_map_add_le
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.CmpP
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.HilbertThetaSeries.CmpP
theorem _root_.solution {p : ℕ} {x y : F} (hx : PInt p x) (hy : PInt p y) : PInt p (x + y) := fun w hw =>
  Valuation.map_add_le _ (hx w hw) (hy w hw)
end GlobalTheory.HilbertThetaSeries.CmpP
