-- Prove2me | Theorems.hex_2d.hex_ba.Thm_GlobalTheory_Doubling_row_apply
-- name    : GlobalTheory.Doubling.row_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:53:01.997473+00:00
-- url     : https://prove2.me/theorems/2dba382d-2d22-435e-9241-7ca612ae9cf8
-- title:
--   Doubling: row apply
-- statement:
--   The Doubling construction uses the row apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MaximalIsotropicDoubled.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MaximalIsotropicDoubled.lean#L48-L52

import Mathlib
import Definitions.hex_b0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaximalIsotropicDoubled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.Doubling
variable {E : Type} [Field E] {r : ℕ}

theorem GlobalTheory.Doubling.row_apply (c : E ≃+* E) (J : Matrix (Fin r) (Fin r) E) (x v : Fin r → E) :
    (Matrix.toLin' (Matrix.of fun (_ : Unit) j => ∑ i, c (x i) * J i j)) v () =
      (fun i => c (x i)) ⬝ᵥ J.mulVec v := by sorry
