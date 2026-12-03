-- Prove2me | Theorems.hex_03.hex_c5.Thm_GlobalTheory_T_smooth_and_surjective_spec_map_of_isSeparable
-- name    : GlobalTheory.T.smooth_and_surjective_spec_map_of_isSeparable
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T00:30:35.063332+00:00
-- url     : https://prove2.me/theorems/03c5b3bd-117a-59b2-a663-77dba55b00f2
-- title:
--   T: smooth and surjective spec map of is Separable
-- statement:
--   The T construction uses the smooth and surjective spec map of is Separable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecMapSmoothSurjectiveOfIsSeparableStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecMapSmoothSurjectiveOfIsSeparableStatement.lean#L7-L8

import Mathlib
import Definitions.hex_df.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecMapSmoothSurjectiveOfIsSeparable
import Mathlib
import Definitions.hex_07.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingCocone
import Definitions.hex_4a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecMapSmoothSurjectiveOfIsSeparableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.smooth_and_surjective_spec_map_of_isSeparable : ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L], Smooth (Spec.map (CommRingCat.ofHom (algebraMap K L))) ∧ Surjective (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by sorry
