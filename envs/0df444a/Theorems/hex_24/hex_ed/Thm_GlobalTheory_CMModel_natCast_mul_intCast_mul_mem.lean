-- Prove2me | Theorems.hex_24.hex_ed.Thm_GlobalTheory_CMModel_natCast_mul_intCast_mul_mem
-- name    : GlobalTheory.CMModel.natCast_mul_intCast_mul_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:40:14.565309+00:00
-- url     : https://prove2.me/theorems/24ed697a-df2b-57d2-ab1b-e31a63dfaf9c
-- title:
--   CMModel: nat Cast mul int Cast mul mem
-- statement:
--   The CMModel construction uses the nat Cast mul int Cast mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeierstrassPSubTwoMulUnit.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeierstrassPSubTwoMulUnit.lean#L27-L31

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_6c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassPAddSubWeierstrassPSubStatement
import Definitions.hex_53.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionWeierstrassPMemValuationSubringStatement
import Definitions.hex_f8.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationDerivWeierstrassPOddTorsionStatement
import Definitions.hex_0c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassPSubTwoMulUnit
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

theorem GlobalTheory.CMModel.natCast_mul_intCast_mul_mem (L : PeriodPair) {N : ℕ} {z : ℂ} (hN : (N : ℂ) * z ∈ L.lattice) (k : ℤ) :
    (N : ℂ) * ((k : ℂ) * z) ∈ L.lattice := by sorry
