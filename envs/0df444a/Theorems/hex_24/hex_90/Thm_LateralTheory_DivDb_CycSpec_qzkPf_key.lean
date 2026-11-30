-- Prove2me | Theorems.hex_24.hex_90.Thm_LateralTheory_DivDb_CycSpec_qzkPf_key
-- name    : LateralTheory.DivDb.CycSpec_qzkPf.key
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:52:09.593009+00:00
-- url     : https://prove2.me/theorems/2490271f-7430-5328-b745-077684e0cecf
-- title:
--   Cyc Spec qzk Pf: key
-- statement:
--   The Cyc Spec qzk Pf construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CycSpecQzkPf.lean#L49-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CycSpecQzkPf.lean#L49-L94

import Definitions.hex_9e.hex_e4.Def_Development_EtaleCohomology_DivisorCycles_CycleCountPf
import Definitions.hex_6e.hex_50.Def_Development_EtaleCohomology_DivisorCycles_CycSpecQzkPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.CycSpec_qzkPf
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}

theorem LateralTheory.DivDb.CycSpec_qzkPf.key {p : Fin n → Mat C N} {y : Mat C N} {π : Equiv.Perm (Fin n)} (hp : Sys p)
    (h : ∀ j, y * p j = p (π j) * y) (r : Fin n) (v : Fin N → C) (β l : C) (hv : p r *ᵥ v = v) (hv0 : v ≠ 0)
    (hβ : y ^ Function.minimalPeriod π r *ᵥ v = β • v) (hl : l ^ Function.minimalPeriod π r = β) (hl0 : l ≠ 0) :
    ∃ w : Fin N → C, w ≠ 0 ∧ y *ᵥ w = l • w ∧ ∀ q, (∀ m : ℕ, q ≠ (π ^ m) r) → p q *ᵥ w = 0 := by sorry
