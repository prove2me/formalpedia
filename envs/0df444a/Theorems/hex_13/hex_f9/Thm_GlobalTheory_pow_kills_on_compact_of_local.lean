-- Prove2me | Theorems.hex_13.hex_f9.Thm_GlobalTheory_pow_kills_on_compact_of_local
-- name    : GlobalTheory.pow_kills_on_compact_of_local
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:34:30.28126+00:00
-- url     : https://prove2.me/theorems/13f9a0e1-ff89-4eab-976c-90aa0cc3c4c0
-- title:
--   Global Theory: pow kills on compact of local
-- statement:
--   The Global Theory construction uses the pow kills on compact of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowKillsOnCompactOfLocal.lean#L6-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowKillsOnCompactOfLocal.lean#L6-L31

import Mathlib
import Definitions.hex_e5.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowKillsOnCompactOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace
open GlobalTheory

theorem GlobalTheory.pow_kills_on_compact_of_local : ∀ (S : Scheme.{0}) (Φ : ∀ (T : Scheme.{0}), (T ⟶ S) → Prop) (W : S.Opens), IsCompact (W : Set S) → ∀ (s c : Γ(S, W)), (∀ y ∈ W, ∃ (V : S.Opens) (hV : V ≤ W), y ∈ V ∧ ∃ n : ℕ, ∀ (T : Scheme.{0}) (t : T ⟶ S), Φ T t → (t.app V).hom ((S.presheaf.map (homOfLE hV).op).hom (s ^ n * c)) = 0) → ∃ n : ℕ, ∀ (T : Scheme.{0}) (t : T ⟶ S), Φ T t → (t.app W).hom (s ^ n * c) = 0 := by sorry
