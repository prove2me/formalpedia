-- Prove2me | solution 1 for Formalism.MainNotions.J.no_gain_condition_of_pairing_sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:59:44.512204+00:00
-- url     : https://prove2.me/submissions/d448177e-9ee6-403d-8734-b476c62f3130

import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_cb.hex_37.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSm
import Definitions.hex_4e.hex_bf.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSy
import Theorems.hex_cd.hex_87.Thm_Formalism_MainNotions_WeightDegreeSizes_fourth_complement_of_pairing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.J
theorem _root_.solution {K : Consts} {Dx : DivX D} {T : TwForms D} {lev : LevelData D} {Xe : ErrX D} {ce : ErrC}
    (hP : Formalism.MainNotions.WeightDegreeSizes.PairingAtEveryPlace D Dx T) (hE : ErrDefs D L Xe lev K ce) (hF : L.FDef)
    (h : Formalism.MainNotions.WeilJacquetShalikaLaw.ColumnValuationAwayFromTypePrimes D L K Dx T lev Xe ce 1) {C1 C2 : ℝ} (hCL : Formalism.MainNotions.LiftErrorLocal.PropositionCLatticeBound D L Xe C1 C2)
    (hSg : Formalism.MainNotions.WeightDegreeSizes.SgAtG D L Xe C1) : Formalism.MainNotions.LocalQuadraticParts.adm12 D L :=
  Formalism.MainNotions.WeightDegreeSizes.fourth_complement_of_pairing hP hE hF h hCL hSg
end Formalism.MainNotions.J
