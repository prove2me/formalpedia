-- Prove2me | solution 1 for UpperTheory.N.locAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T08:18:26.381075+00:00
-- url     : https://prove2.me/submissions/de4975d0-8180-46f8-ac1c-aaef061821d4

import Mathlib
import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_3e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConstantsFromAdmittedLocalGaloisStatementsStatement
import Definitions.hex_43.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLatticeWachModuleExistsProofStatement
import Definitions.hex_eb.hex_b3.Def_Development_AutomorphicArithmetic_ResidueCharacters_LocAllOf
import Definitions.hex_4f.hex_19.Def_Development_AutomorphicArithmetic_ResidueCharacters_LocAll
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc
import Theorems.hex_7f.hex_3a.Thm_GlobalTheory_T_crystallineLatticeWachModuleExists_proof
import Theorems.hex_e8.hex_52.Thm_GlobalTheory_T_localConstants_from_admitted_local_Galois_statements
import Theorems.hex_69.hex_3f.Thm_UpperTheory_N_locAll_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
namespace UpperTheory.N
theorem _root_.solution : Hypotheses₂ → ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (_ : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime],
    UpperTheory.N.LiftK (D.loc l) ∧ UpperTheory.N.InvariantsKilledOverCyclotomic (D.loc l) ∧ UpperTheory.N.TBK (D.loc l) :=
  fun hP D HW F Cm l _ => UpperTheory.N.locAll_of hP.bk hP.tate hP.euler D HW F Cm l
    (GlobalTheory.T.localConstants_from_admitted_local_Galois_statements hP.bk hP.tate hP.euler D HW F Cm).2.2.2.2.2.2.2 (GlobalTheory.T.crystallineLatticeWachModuleExists_proof D HW F Cm l)
end UpperTheory.N
