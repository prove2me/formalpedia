-- Prove2me | Theorems.hex_33.hex_55.Thm_GlobalTheory_T_contCone_of_isLimit_of_qcqs_affine_transitions
-- name    : GlobalTheory.T.contCone_of_isLimit_of_qcqs_affine_transitions
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:06:25.046497+00:00
-- url     : https://prove2.me/theorems/3355ff47-45a3-50c2-b6d5-44276f8baaa2
-- title:
--   T: cont Cone of is Limit of qcqs affine transitions
-- statement:
--   The T construction uses the cont Cone of is Limit of qcqs affine transitions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContConeOfQcqsAffineStatement.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContConeOfQcqsAffineStatement.lean#L7-L11

import Mathlib
import Definitions.hex_bd.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContConeOfQcqsAffine
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_2a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContConeOfQcqsAffineStatement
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

theorem GlobalTheory.T.contCone_of_isLimit_of_qcqs_affine_transitions : ∀ (R : Type) [CommRing R] (F : Shv R), Finitary F → ∀ (I : Type) [SmallCategory I] [IsCofiltered I] (G : I ⥤ Scheme.{0}) (c : Cone G), IsLimit c → (∀ i, CompactSpace (G.obj i)) → (∀ i, QuasiSeparatedSpace (G.obj i)) → (∀ (i j : I) (f : i ⟶ j), IsAffineHom (G.map f)) → ContCone R F (sch.mapCone c) := by sorry
