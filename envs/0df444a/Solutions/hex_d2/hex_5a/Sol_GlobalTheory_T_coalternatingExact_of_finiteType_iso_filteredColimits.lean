-- Prove2me | solution 1 for GlobalTheory.T.coalternatingExact_of_finiteType_iso_filteredColimits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T11:35:59.602169+00:00
-- url     : https://prove2.me/submissions/3d051b26-6ce5-440a-a03d-e7c25ff8ced5

import Mathlib
import Definitions.hex_d1.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoalternatingExactOfFiniteTypeIsoFilteredColimit
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_ce.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoalternatingExactOfFiniteTypeIsoFilteredColimitStatement
import Theorems.hex_e8.hex_0f.Thm_GlobalTheory_EtC_wExact_of_finiteType_iso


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (N M : CommRingCat.{0} ⥤ AddCommGrpCat.{1}) (ε : N ⟶ M), PreservesFilteredColimitsOfSize.{0, 0} N → (∀ A : CommRingCat.{0}, Algebra.FiniteType ℤ A → IsIso (ε.app A)) → (∀ (A B : CommRingCat.{0}) (g : A ⟶ B), EtFF g → WExact M (coAug g)) → ∀ (A B : CommRingCat.{0}) (g : A ⟶ B), EtFF g → WExact N (coAug g) := by
  first | (exact @GlobalTheory.EtC.wExact_of_finiteType_iso) | (exact GlobalTheory.EtC.wExact_of_finiteType_iso) | (intros; apply GlobalTheory.EtC.wExact_of_finiteType_iso  <;> assumption)
end _root_.GlobalTheory.T
