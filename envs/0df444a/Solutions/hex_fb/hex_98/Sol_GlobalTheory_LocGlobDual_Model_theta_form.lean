-- Prove2me | solution 1 for GlobalTheory.LocGlobDual.Model.theta_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:56:32.503197+00:00
-- url     : https://prove2.me/submissions/14c6d398-ebc5-4171-b03a-2f25c1bb3369

import Mathlib
import Definitions.hex_60.hex_24.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__CaraianiLocalGlobalDual_a8c68f830737d6c3
import Definitions.hex_d8.hex_d9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GelfandKazhdanDual_95b1c2ca7179b087
import Definitions.hex_ee.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__NotCompatCyc_f43d8d53c697238b
import Definitions.hex_a3.hex_59.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedPairLineIff
import Definitions.hex_79.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DualIsConjOfIsCsd_cc7e0bf2c57fe70a
import Theorems.hex_45.hex_42.Thm_GlobalTheory_LocGlobDual_Model_dualIsConj_of_isCsd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.LocGlobAll.Model
open GlobalTheory GlobalTheory.LocGlobDual GlobalTheory.LocGlobDual.Model
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {a : ℕ}
namespace GlobalTheory.LocGlobDual.Model
theorem _root_.solution (hG : GlobalTheory.Published.GelfandKazhdanDual) (H : GlobalTheory.Published.CaraianiLocalGlobalDual) :
    GlobalTheory.Published.CaraianiLocalGlobal := fun E Ω _ _ _ _ _ _ l _ ι a ha π hc hcoh =>
  H E Ω l ι a ha π (dualIsConj_of_isCsd (hG E a π) hc) hcoh
end GlobalTheory.LocGlobDual.Model
