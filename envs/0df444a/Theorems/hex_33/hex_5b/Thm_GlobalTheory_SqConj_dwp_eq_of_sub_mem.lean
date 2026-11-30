-- Prove2me | Theorems.hex_33.hex_5b.Thm_GlobalTheory_SqConj_dwp_eq_of_sub_mem
-- name    : GlobalTheory.SqConj.dwp_eq_of_sub_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:09:02.807568+00:00
-- url     : https://prove2.me/theorems/335b0838-81b4-567f-8172-46fd74fe5df2
-- title:
--   Sq Conj: dwp eq of sub mem
-- statement:
--   The Sq Conj construction uses the dwp eq of sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdDerivWeierstrassPOverSquaresConj.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdDerivWeierstrassPOverSquaresConj.lean#L23-L26

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_a3.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjKernelMulStatement
import Definitions.hex_69.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SqrtNegPrimeKernelCyclicStatement
import Definitions.hex_a8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSqModPrimeStatement
import Definitions.hex_31.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDerivWeierstrassPOverSquaresNeZeroStatement
import Definitions.hex_50.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroSquaresModPrimeMulPermUpToSignStatement
import Definitions.hex_c7.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDerivWeierstrassPOverSquaresConj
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
noncomputable section
open GlobalTheory GlobalTheory.SqConj

theorem GlobalTheory.SqConj.dwp_eq_of_sub_mem (L : PeriodPair) {z w : ℂ} (h : z - w ∈ L.lattice) :
    L.derivWeierstrassP z = L.derivWeierstrassP w := by sorry
