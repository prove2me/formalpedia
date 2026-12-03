-- Prove2me | Theorems.hex_2d.hex_5c.Thm_GlobalTheory_T_exists_point_algClosure_residueField_of_integral_surjective
-- name    : GlobalTheory.T.exists_point_algClosure_residueField_of_integral_surjective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T00:30:36.483572+00:00
-- url     : https://prove2.me/theorems/2d5cb3de-2c88-5f0e-ab5f-009da25cef40
-- title:
--   T: exists point alg Closure residue Field of integral surjective
-- statement:
--   The T construction uses the exists point alg Closure residue Field of integral surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPointAlgClosureResidueFieldOfIntegralSurjeStatement.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPointAlgClosureResidueFieldOfIntegralSurjeStatement.lean#L8-L11

import Mathlib
import Definitions.hex_a2.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointAlgClosureResidueFieldOfIntegralSurje
import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointAlgClosureResidueFieldOfIntegralSurjeStatement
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

theorem GlobalTheory.T.exists_point_algClosure_residueField_of_integral_surjective : ∀ (A : Type) [CommRing A] [IsLocalRing A] (Y : Scheme.{0}) (g : Y ⟶ Spec (CommRingCat.of A)),
    IsIntegralHom g → Surjective g → ∃ s : Spec (CommRingCat.of (AlgebraicClosure (IsLocalRing.ResidueField A))) ⟶ Y,
    s ≫ g = Spec.map (CommRingCat.ofHom (algebraMap A (AlgebraicClosure (IsLocalRing.ResidueField A)))) := by sorry
