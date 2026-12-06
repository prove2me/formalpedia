-- Prove2me | solution 1 for GlobalTheory.EulerTw.Comm.cFin_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T19:46:42.623571+00:00
-- url     : https://prove2.me/submissions/6f3e68b7-11f5-4af7-91df-da7a68b07c4a

import Mathlib
import Definitions.hex_1c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceFiniteAdeleRing
import Definitions.hex_fd.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteOfCommuteSeparableCharpoly
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_47.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSrcMemOrb
import Theorems.hex_8e.hex_7e.Thm_GlobalTheory_EulerTw_Comm_pLoc_idem
import Theorems.hex_d0.hex_65.Thm_GlobalTheory_EulerTw_Comm_conjSrc_mem_orb
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_d6.hex_18.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_idem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.EulerTw GlobalTheory.EulerTw.Comm
open GlobalTheory.EulerTw
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.EulerTw.Comm
theorem _root_.solution (u : Pl E) : GlobalTheory.ThetaPull.cFin E (idem E (orb E u)) = idem E (orb E u) :=
  FiniteAdeleRing.ext _ fun v => by
    show conjLoc _ v (pLoc E _ (idem E _)) = pLoc E v (idem E _)
    rw [pLoc_idem, pLoc_idem]
    by_cases h : v ∈ orb E u
    · rw [if_pos ((conjSrc_mem_orb u v).2 h), if_pos h, map_one]
    · rw [if_neg (mt (conjSrc_mem_orb u v).1 h), if_neg h, map_zero]
end GlobalTheory.EulerTw.Comm
