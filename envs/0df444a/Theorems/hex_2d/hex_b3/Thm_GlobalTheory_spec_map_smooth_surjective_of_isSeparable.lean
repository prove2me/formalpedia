-- Prove2me | Theorems.hex_2d.hex_b3.Thm_GlobalTheory_spec_map_smooth_surjective_of_isSeparable
-- name    : GlobalTheory.spec_map_smooth_surjective_of_isSeparable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T23:46:29.920512+00:00
-- url     : https://prove2.me/theorems/2db38aff-e72d-5743-8b7b-44a344b80668
-- title:
--   Global Theory: spec map smooth surjective of is Separable
-- statement:
--   The Global Theory construction uses the spec map smooth surjective of is Separable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecMapSmoothSurjectiveOfIsSeparable.lean#L6-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecMapSmoothSurjectiveOfIsSeparable.lean#L6-L19

import Mathlib
import Definitions.hex_07.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingCocone
import Definitions.hex_df.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecMapSmoothSurjectiveOfIsSeparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory

theorem GlobalTheory.spec_map_smooth_surjective_of_isSeparable (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K L))) ∧ Surjective (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by sorry
