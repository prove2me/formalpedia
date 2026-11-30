-- Prove2me | Theorems.hex_01.hex_95.Thm_GlobalTheory_FrameDual_adjugate_int
-- name    : GlobalTheory.FrameDual.adjugate_int
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:35:18.74425+00:00
-- url     : https://prove2.me/theorems/01956cbd-3f49-4f32-9b52-22f2a0543148
-- title:
--   Frame Dual: adjugate int
-- statement:
--   The Frame Dual construction uses the adjugate int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameDual.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameDual.lean#L27-L35

import Mathlib
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_64.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FrameDual
open Matrix Finset
variable {C : Type} [Field C]

theorem GlobalTheory.FrameDual.adjugate_int (v : AddValuation C (WithTop ℝ)) {n : ℕ} (M : Matrix (Fin n) (Fin n) C)
    (hM : ∀ a b, IsIntV v (M a b)) (a b : Fin n) : IsIntV v (M.adjugate a b) := by sorry
