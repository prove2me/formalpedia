-- Prove2me | Theorems.hex_31.hex_68.Thm_GlobalTheory_AbsolutelyIrreduciblePullback_exists_comp_eq
-- name    : GlobalTheory.AbsolutelyIrreduciblePullback.exists_comp_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:10:23.21854+00:00
-- url     : https://prove2.me/theorems/316862ba-0668-5315-9eb4-2163251a8e05
-- title:
--   Absolutely Irreducible Pullback: exists comp eq
-- statement:
--   The Absolutely Irreducible Pullback construction uses the exists comp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsCompEq.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsCompEq.lean#L36-L39

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_96.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCompEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AbsolutelyIrreduciblePullback
open Formalism.MainNotions.N

theorem GlobalTheory.AbsolutelyIrreduciblePullback.exists_comp_eq {K L : Type} [Field K] [Field L] (f : K →+* L) (hf : Function.Surjective f)
    {n : ℕ} (w : Fin n → L) : ∃ v : Fin n → K, f ∘ v = w := by sorry
