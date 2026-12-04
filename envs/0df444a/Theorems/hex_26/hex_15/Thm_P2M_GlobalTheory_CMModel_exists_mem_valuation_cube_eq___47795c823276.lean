-- Prove2me | Theorems.hex_26.hex_15.Thm_P2M_GlobalTheory_CMModel_exists_mem_valuation_cube_eq___47795c823276
-- name    : P2M_GlobalTheory_CMModel_exists_mem_valuation_cube_eq___47795c823276
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:05:29.556666+00:00
-- url     : https://prove2.me/theorems/2615e36a-891c-5c2f-9c65-878ba1975834
-- title:
--   P2 M Global Theory CMModel exists mem valuation cube eq   47795c823276: P2 M Global Theory CMModel exists mem valuation cube eq   47795c823276
-- statement:
--   The P2 M Global Theory CMModel exists mem valuation cube eq   47795c823276 construction uses the P2 M Global Theory CMModel exists mem valuation cube eq   47795c823276 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCubeValuationEqDiscriminant.lean#L14-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCubeValuationEqDiscriminant.lean#L14-L51

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_1e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisStableTorsionFamilyKerStatement
import Definitions.hex_1b.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisStableLatticePointsSymmetricMemStatement
import Definitions.hex_eb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassPSubTwoMulUnitStatement
import Definitions.hex_ba.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubeValuationEqDiscriminant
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
open GlobalTheory GlobalTheory.CMModel

theorem P2M_GlobalTheory_CMModel_exists_mem_valuation_cube_eq___47795c823276 : ∀ (p : ℕ) (F : IntermediateField ℚ ℂ) (L : PeriodPair) (t : ℂ),
    p.Prime → p % 4 = 3 → 3 < p → Datum p F L t → ∀ V : ValuationSubring ℂ,
      ∃ A ∈ F, A ≠ 0 ∧ V.valuation A ^ 3 = V.valuation (latticeCurve L).Δ := by sorry

alias «GlobalTheory».«CMModel».«exists_mem_valuation_cube_eq_Δ» := P2M_GlobalTheory_CMModel_exists_mem_valuation_cube_eq___47795c823276
