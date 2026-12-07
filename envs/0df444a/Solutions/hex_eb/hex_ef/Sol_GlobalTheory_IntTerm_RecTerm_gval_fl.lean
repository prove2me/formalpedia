-- Prove2me | solution 1 for GlobalTheory.IntTerm.RecTerm.gval_fl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:58:15.740079+00:00
-- url     : https://prove2.me/submissions/e8c6ffb7-2f4b-4398-8be2-09baebe07d25

import Mathlib
import Definitions.hex_78.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoordinatesFlagVector
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfSignature
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_f2.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AlgebraMapGFEqGval
import Theorems.hex_00.hex_f5.Thm_GlobalTheory_IntTerm_gvalL_eq
import Theorems.hex_a2.hex_b3.Thm_GlobalTheory_IntTerm_RecTerm_zhatL_fl
import Theorems.hex_e2.hex_f7.Thm_GlobalTheory_IntTerm_isFrame_recFrame
import Theorems.hex_28.hex_15.Thm_GlobalTheory_IntTerm_normOf_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntPair Formalism.BasicNotions
open Formalism.MainNotions.S (FlagG ZhatOM IsInCell ptMat)
open Formalism.MainNotions.S.Lat (LFlag hS Tu gS)
open GlobalTheory GlobalTheory.IntTerm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u u' : D.what₂.Word}
open GlobalTheory.IntTerm.RecTerm
variable (t : RecTerm D u u')
namespace GlobalTheory.IntTerm.RecTerm
theorem _root_.solution : Formalism.MainNotions.S.Lat.Gval t.fl t.fl' = t.G := by
  rw [gvalL_eq, zhatL_fl, Term.G, normOf_eq (isFrame_recFrame D u)]; rfl
end GlobalTheory.IntTerm.RecTerm
