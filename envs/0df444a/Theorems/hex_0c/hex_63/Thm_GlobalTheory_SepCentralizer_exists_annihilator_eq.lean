-- Prove2me | Theorems.hex_0c.hex_63.Thm_GlobalTheory_SepCentralizer_exists_annihilator_eq
-- name    : GlobalTheory.SepCentralizer.exists_annihilator_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:19:28.405512+00:00
-- url     : https://prove2.me/theorems/0c63d053-47b0-4ba6-98b2-540a6b7e2822
-- title:
--   Sep Centralizer: exists annihilator eq
-- statement:
--   The Sep Centralizer construction uses the exists annihilator eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqAevalOfCommuteOfSeparable.lean#L40-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqAevalOfCommuteOfSeparable.lean#L40-L102

import Mathlib
import Definitions.hex_83.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqAevalOfCommuteOfSeparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.SepCentralizer

theorem GlobalTheory.SepCentralizer.exists_annihilator_eq {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (g : Module.End K V) (hs : g.charpoly.Separable) (d : K[X]) :
    d ∣ g.charpoly → ∃ e : V, aeval g d e = 0 ∧ ∀ q : K[X], aeval g q e = 0 → d ∣ q := by sorry
