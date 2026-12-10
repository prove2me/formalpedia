-- Prove2me | solution 1 for GlobalTheory.StripBorel.eFin_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T04:47:51.364365+00:00
-- url     : https://prove2.me/submissions/3d3e658b-f863-4ac5-a4a8-8b71b37247e9

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_5b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicInfFinSplitPeriodsUnimodular
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_14.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicStripSetMeasurableReadOnRealPart
import Theorems.hex_c0.hex_58.Thm_GlobalTheory_StripBorel_finPart_tmul
import Theorems.hex_30.hex_c6.Thm_P2M_GlobalTheory_StripBorel__Fin_tmul_800e12a5eda9
import Theorems.hex_7a.hex_85.Thm_GlobalTheory_StripBorel_eFin_mul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a9.hex_b3.Thm_GlobalTheory_LatOpen_finPart_tmul
import Theorems.hex_d4.hex_48.Thm_GlobalTheory_LatVac_finPart_tmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
noncomputable section
open GlobalTheory GlobalTheory.StripBorel
variable {D : D7}
namespace GlobalTheory.StripBorel
theorem _root_.solution : eFin D * eFin D = eFin D := by
  rw [eFin_mul, eFin, finPart_tmul, ιFin_tmul]
  rfl
end GlobalTheory.StripBorel
