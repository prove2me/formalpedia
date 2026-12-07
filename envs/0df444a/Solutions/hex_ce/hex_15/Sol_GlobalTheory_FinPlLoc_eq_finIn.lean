-- Prove2me | solution 1 for GlobalTheory.FinPlLoc.eq_finIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:50:33.874656+00:00
-- url     : https://prove2.me/submissions/63bdfe91-9d17-4ec1-8ea9-782e6c50f3d6

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Theorems.hex_0c.hex_af.Thm_GlobalTheory_FinPlLoc_infPart_finIn
import Theorems.hex_d2.hex_d7.Thm_GlobalTheory_FinPlLoc_compAt_finIn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.FinPlLoc
variable {D : D7}
namespace GlobalTheory.FinPlLoc
theorem _root_.solution {a : AE D} (h : infPart D a = 0) : a = finIn D (finPart D a) := by
  rw [← sub_eq_zero]
  apply eq_zero_of_comp
  · rw [map_sub, h, infPart_finIn, sub_zero]
  · intro w
    rw [map_sub, compAt_finIn]
    unfold GlobalTheory.FinPl.compAt
    rw [RingHom.comp_apply, sub_self]
end GlobalTheory.FinPlLoc
