-- Prove2me | solution 1 for GlobalTheory.Mem.SRe.ColRe.exists_colsTiedSym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:48:18.295153+00:00
-- url     : https://prove2.me/submissions/60f0e638-396e-457c-9f18-e287f95af53c

import Mathlib
import Definitions.hex_99.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RedivisionStructureEq
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_be.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormsRe
import Definitions.hex_e1.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermRe
import Definitions.hex_34.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColsTiedSym
import Theorems.hex_e1.hex_70.Thm_GlobalTheory_Mem_SRe_ColRe_sameF_colsRe
import Theorems.hex_21.hex_95.Thm_Formalism_L2_Forms_Joint_to0
import Theorems.hex_99.hex_56.Thm_Formalism_MainNotions_S_ThB_LocOk_to0
import Theorems.hex_9a.hex_7e.Thm_Formalism_MainNotions_S_ThB_StdHyp_to0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SRe GlobalTheory.Mem.SRe.ColRe
open Formalism.BasicNotions Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.SRe NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (Z : New D)
set_option maxHeartbeats 4000000
namespace GlobalTheory.Mem.SRe.ColRe
theorem _root_.solution (D : D7) (Z : New D) (C : ColsTiedSym D) :
    ∃ C' : ColsTiedSym (reD D Z), SameForms0LevelsAndValues Z (fun u => (C.forms u).to0) (fun u => (C'.forms u).to0) :=
  ⟨colsRe Z C, sameF_colsRe Z C⟩
end GlobalTheory.Mem.SRe.ColRe
