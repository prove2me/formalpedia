-- Prove2me | solution 1 for GlobalTheory.T.matrix_row_norm_pos_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T21:40:51.517488+00:00
-- url     : https://prove2.me/submissions/c920964b-2b50-4a39-9f38-a92c98b69245

import Mathlib
import Definitions.hex_e2.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRowNormPosOfUnit
import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_6a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRowNormPosOfUnitStatement
import Theorems.hex_92.hex_f4.Thm_GlobalTheory_TriFrame_matNorm_pos_of_isUnit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.Vert GlobalTheory.TriFrame GlobalTheory.FlagCell
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (C : Type) [NontriviallyNormedField C] (r : ℕ) (M : Matrix (Fin r) (Fin r) C), IsUnit M → ∀ i, 0 < matNorm M i := by
  first | exact @GlobalTheory.TriFrame.matNorm_pos_of_isUnit | exact GlobalTheory.TriFrame.matNorm_pos_of_isUnit | (intros; apply GlobalTheory.TriFrame.matNorm_pos_of_isUnit <;> assumption)
end _root_.GlobalTheory.T
