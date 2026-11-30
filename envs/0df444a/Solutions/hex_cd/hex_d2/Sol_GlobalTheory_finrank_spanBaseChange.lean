-- Prove2me | solution 1 for GlobalTheory.finrank_spanBaseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:01:13.611971+00:00
-- url     : https://prove2.me/submissions/8ee4090d-e53d-4ea0-bd67-c187cbf3af71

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
variable [IsFractionRing R K] [FaithfulSMul S L]
variable [Module.Flat R S]
namespace GlobalTheory
theorem _root_.solution [NoZeroDivisors S] [FaithfulSMul R S] (M : Submodule R V) :
    Module.finrank S (spanBaseChange K S L M) = Module.finrank R M := by
  rw [← (spanBaseChangeEquiv K S L M).finrank_eq]
  exact (TensorProduct.isBaseChange R M S).finrank_eq
end GlobalTheory
