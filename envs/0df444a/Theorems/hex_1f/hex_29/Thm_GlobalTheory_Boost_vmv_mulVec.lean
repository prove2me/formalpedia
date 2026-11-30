-- Prove2me | Theorems.hex_1f.hex_29.Thm_GlobalTheory_Boost_vmv_mulVec
-- name    : GlobalTheory.Boost.vmv_mulVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:33:41.824888+00:00
-- url     : https://prove2.me/theorems/1f297679-6416-5b78-b45e-efee1107764d
-- title:
--   Boost: vmv mul Vec
-- statement:
--   The Boost construction uses the vmv mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIndefiniteUnitaryBoostHilbertSchmidt.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIndefiniteUnitaryBoostHilbertSchmidt.lean#L9-L12

import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_85.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIndefiniteUnitaryBoostHilbertSchmidt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL GlobalTheory.SepReal
noncomputable section
open GlobalTheory GlobalTheory.Boost

theorem GlobalTheory.Boost.vmv_mulVec {m : ℕ} (u v w : Fin m → ℂ) : vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by sorry
