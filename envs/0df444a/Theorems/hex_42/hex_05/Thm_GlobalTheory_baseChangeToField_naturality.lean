-- Prove2me | Theorems.hex_42.hex_05.Thm_GlobalTheory_baseChangeToField_naturality
-- name    : GlobalTheory.baseChangeToField_naturality
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:31:35.663064+00:00
-- url     : https://prove2.me/theorems/42052894-502f-522d-97d4-dfa2b1dcbbff
-- title:
--   Global Theory: base Change To Field naturality
-- statement:
--   The Global Theory construction uses the base Change To Field naturality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/MapSpanBaseChangeEquivSubmoduleOf.lean#L128-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/MapSpanBaseChangeEquivSubmoduleOf.lean#L128-L134

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory
variable {R : Type*} (K S L : Type*) [CommRing R] [Field K] [CommRing S] [CommRing L]
  [Algebra R K] [Algebra K L] [Algebra S L]
variable {V V' : Type*} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
  [AddCommGroup V'] [Module K V'] [Module R V'] [IsScalarTower R K V']
variable [Algebra R S] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R S L]

theorem GlobalTheory.baseChangeToField_naturality (f : V →ₗ[K] V') (x : S ⊗[R] V) :
    f.baseChange L (baseChangeToField R K S L V x) =
      baseChangeToField R K S L V' ((f.restrictScalars R).baseChange S x) := by sorry
