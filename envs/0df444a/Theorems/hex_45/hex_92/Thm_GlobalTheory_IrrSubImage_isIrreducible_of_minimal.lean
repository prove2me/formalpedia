-- Prove2me | Theorems.hex_45.hex_92.Thm_GlobalTheory_IrrSubImage_isIrreducible_of_minimal
-- name    : GlobalTheory.IrrSubImage.isIrreducible_of_minimal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:40:08.655738+00:00
-- url     : https://prove2.me/theorems/4592642c-410b-5e7c-8869-9c2b96833b79
-- title:
--   Irr Sub Image: is Irreducible of minimal
-- statement:
--   The Irr Sub Image construction uses the is Irreducible of minimal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubquotientSemisimpleRestriction.lean#L11-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubquotientSemisimpleRestriction.lean#L11-L45

import Mathlib
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsUnitarisableOfCharIff
import Definitions.hex_03.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientSemisimpleRestriction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL
open GlobalTheory GlobalTheory.IrrSubImage
variable {k H V Y Q : Type} [Field k] [Group H] [AddCommGroup V] [Module k V] [AddCommGroup Y]
  [Module k Y] [AddCommGroup Q] [Module k Q]

theorem GlobalTheory.IrrSubImage.isIrreducible_of_minimal {η : Representation k H Y} (R : Subrepresentation η)
    (hne : R.toSubmodule ≠ ⊥)
    (h : ∀ U : Subrepresentation η, U.toSubmodule ≤ R.toSubmodule →
      U.toSubmodule = ⊥ ∨ R.toSubmodule ≤ U.toSubmodule) :
    R.toRepresentation.IsIrreducible := by sorry
