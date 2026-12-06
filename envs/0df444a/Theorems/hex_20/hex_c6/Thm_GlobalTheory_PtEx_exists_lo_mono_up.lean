-- Prove2me | Theorems.hex_20.hex_c6.Thm_GlobalTheory_PtEx_exists_lo_mono_up
-- name    : GlobalTheory.PtEx.exists_lo_mono_up
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:21:26.229589+00:00
-- url     : https://prove2.me/theorems/20c605a1-1af6-584c-9298-d465637399ca
-- title:
--   Pt Ex: exists lo mono up
-- statement:
--   The Pt Ex construction uses the exists lo mono up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetNeZeroOfSignature.lean#L102-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetNeZeroOfSignature.lean#L102-L116

import Mathlib
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfSignature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntTerm
open GlobalTheory GlobalTheory.PtEx
variable {E : Type} [Field E]

theorem GlobalTheory.PtEx.exists_lo_mono_up {n : ℕ} {Z : Matrix (Fin n) (Fin n) E} (hZ : Z.det ≠ 0) :
    ∃ (l u : Matrix (Fin n) (Fin n) E) (w : Equiv.Perm (Fin n)) (d : Fin n → E), IsLo l ∧ IsUp u ∧
      (∀ a, d a ≠ 0) ∧ Z = l * (Matrix.of fun a b => if a = w b then d b else 0) * u := by sorry
