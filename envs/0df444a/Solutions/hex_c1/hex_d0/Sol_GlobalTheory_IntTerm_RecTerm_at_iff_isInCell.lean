-- Prove2me | solution 1 for GlobalTheory.IntTerm.RecTerm.at_iff_isInCell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:38.984469+00:00
-- url     : https://prove2.me/submissions/0430e6a6-eb83-49d8-91cf-6a503581df76

import Mathlib
import Definitions.hex_78.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoordinatesFlagVector
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfSignature
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_f2.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AlgebraMapGFEqGval
import Theorems.hex_33.hex_a3.Thm_GlobalTheory_IntTerm_liesAt_iff_isInCell
import Theorems.hex_a2.hex_b3.Thm_GlobalTheory_IntTerm_RecTerm_zhatL_fl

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
theorem _root_.solution (w : Formalism.MainNotions.S.Point D.host.E (D.R.rS + 1)) :
    t.At w ↔ IsInCell (ZhatOM (Formalism.MainNotions.S.Lat.ZhatL t.fl t.fl')) w := by
  rw [zhatL_fl]; exact liesAt_iff_isInCell w _
end GlobalTheory.IntTerm.RecTerm
