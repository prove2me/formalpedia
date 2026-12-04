-- Prove2me | solution 1 for GlobalTheory.T.valuation_weierstrassP_sub_two_mul_eq_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:33:41.87139+00:00
-- url     : https://prove2.me/submissions/b93d13a1-e316-4824-9d42-a83ac1836763

import Mathlib
import Definitions.hex_0c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassPSubTwoMulUnit
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_eb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassPSubTwoMulUnitStatement
import Theorems.hex_a3.hex_19.Thm_GlobalTheory_CMModel_weierstrassP_sub_two_mul_unit
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WeierstrassCurve GlobalTheory GlobalTheory.Published GlobalTheory.CMModel Formalism.L2.Th1.F
open scoped IntermediateField BigOperators Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : PeriodPair) (β u : ℂ) (V : ValuationSubring ℂ) (N : ℕ), MulStable L β → β.im ≠ 0 → V.valuation u ^ 12 = V.valuation (latticeCurve L).Δ → V.valuation (N : ℂ) = 1 → Odd N → ¬ 3 ∣ N → ∀ z, z ∉ L.lattice → (N : ℂ) * z ∈ L.lattice → 2 * z ∉ L.lattice ∧ V.valuation (L.weierstrassP z - L.weierstrassP (2 * z)) = V.valuation u ^ 2 := by
  first | exact @GlobalTheory.CMModel.weierstrassP_sub_two_mul_unit | exact GlobalTheory.CMModel.weierstrassP_sub_two_mul_unit | (intros; apply GlobalTheory.CMModel.weierstrassP_sub_two_mul_unit <;> assumption)
end _root_.GlobalTheory.T
