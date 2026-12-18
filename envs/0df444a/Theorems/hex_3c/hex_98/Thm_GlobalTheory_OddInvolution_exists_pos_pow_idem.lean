-- Prove2me | Theorems.hex_3c.hex_98.Thm_GlobalTheory_OddInvolution_exists_pos_pow_idem
-- name    : GlobalTheory.OddInvolution.exists_pos_pow_idem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T10:39:56.521035+00:00
-- url     : https://prove2.me/theorems/3c980bcb-b4ee-505a-acc4-fed13121e590
-- title:
--   Odd Involution: exists pos pow idem
-- statement:
--   The Odd Involution construction uses the exists pos pow idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsUnitOfForallMaximal.lean#L8-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsUnitOfForallMaximal.lean#L8-L30

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_ed.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsUnitOfForallMaximal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.OddInvolution

theorem GlobalTheory.OddInvolution.exists_pos_pow_idem {M : Type} [Monoid M] [Finite M] (x : M) :
    ∃ m : ℕ, 0 < m ∧ IsIdempotentElem (x ^ m) := by sorry
