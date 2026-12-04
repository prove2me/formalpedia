-- Prove2me | Theorems.hex_10.hex_0e.Thm_GlobalTheory_T_finitarySheaf_continuous_baseChange_levelwiseQcqs
-- name    : GlobalTheory.T.finitarySheaf_continuous_baseChange_levelwiseQcqs
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:41:37.175072+00:00
-- url     : https://prove2.me/theorems/100e6fd4-ed54-5475-98cd-7524b0ac52fd
-- title:
--   T: finitary Sheaf continuous base Change levelwise Qcqs
-- statement:
--   The T construction uses the finitary Sheaf continuous base Change levelwise Qcqs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitarySheafContinuousBaseChangeLevelwiseQcqsStatement.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitarySheafContinuousBaseChangeLevelwiseQcqsStatement.lean#L7-L11

import Mathlib
import Definitions.hex_c1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitarySheafContinuousBaseChangeLevelwiseQcqs
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitarySheafContinuousBaseChangeLevelwiseQcqsStatement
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

theorem GlobalTheory.T.finitarySheaf_continuous_baseChange_levelwiseQcqs : ∀ (R : Type) [CommRing R] (F : Shv R), Finitary F → ∀ (S : Scheme.{0}) (E : Spc) (p : E ⟶ sch.obj S), QcqsOver p → (∀ (I : Type) [SmallCategory I] [IsCofiltered I] (G : I ⥤ Over S) (c : Cone G), IsLimit c → (∀ i, IsAffine (G.obj i).left) → ContCone R F ((bc p).mapCone c)) := by sorry
