-- Prove2me | solution 1 for GlobalTheory.spanBaseChange_inf_subspace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:39:25.149814+00:00
-- url     : https://prove2.me/submissions/63221384-b146-4c18-8200-556ead74c543

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Theorems.hex_4a.hex_b8.Thm_GlobalTheory_baseChange_inf
import Theorems.hex_93.hex_ea.Thm_GlobalTheory_comap_baseChangeToField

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
theorem _root_.solution (M : Submodule R V) (W : Submodule K V) :
    spanBaseChange K S L (M ⊓ W.restrictScalars R) =
      spanBaseChange K S L M ⊓ (W.baseChange L).restrictScalars S := by
  rw [spanBaseChange_eq_map, spanBaseChange_eq_map, baseChange_inf, ← comap_baseChangeToField K S L,
    Submodule.map_inf_eq_map_inf_comap]
end GlobalTheory
