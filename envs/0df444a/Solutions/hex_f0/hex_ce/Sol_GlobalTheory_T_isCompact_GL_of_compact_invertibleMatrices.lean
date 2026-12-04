-- Prove2me | solution 1 for GlobalTheory.T.isCompact_GL_of_compact_invertibleMatrices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:05:04.216112+00:00
-- url     : https://prove2.me/submissions/12607d57-22b4-4021-a979-7828ca8976b1

import Mathlib
import Definitions.hex_bd.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactGLOfCompactInvertibleMatrices
import Definitions.hex_ee.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperDiagEqSdM
import Definitions.hex_e6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactGLOfCompactInvertibleMatricesStatement
import Theorems.hex_79.hex_6f.Thm_GlobalTheory_WhitBump_isCompact_GL_of_invSet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix MeasureTheory GlobalTheory.WhitBump
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (T : Set (Lie E n)), IsCompact T → T ⊆ invSet E n → IsCompact {y : GL (Fin n) (Cinf E) | toL (y : Matrix (Fin n) (Fin n) (Cinf E)) ∈ T} := by
  first | exact @GlobalTheory.WhitBump.isCompact_GL_of_invSet | exact GlobalTheory.WhitBump.isCompact_GL_of_invSet | (intros; apply GlobalTheory.WhitBump.isCompact_GL_of_invSet <;> assumption)
end _root_.GlobalTheory.T
