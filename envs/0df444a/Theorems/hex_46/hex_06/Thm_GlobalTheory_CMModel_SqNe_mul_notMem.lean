-- Prove2me | Theorems.hex_46.hex_06.Thm_GlobalTheory_CMModel_SqNe_mul_notMem
-- name    : GlobalTheory.CMModel.SqNe.mul_notMem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:06:46.427706+00:00
-- url     : https://prove2.me/theorems/46067486-669b-5f93-a5d5-de5f0d01817a
-- title:
--   Sq Ne: mul not Mem
-- statement:
--   The Sq Ne construction uses the mul not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdDerivWeierstrassPOverSquaresNeZero.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdDerivWeierstrassPOverSquaresNeZero.lean#L18-L25

import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_35.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDerivWeierstrassPOverSquaresNeZero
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
open GlobalTheory GlobalTheory.CMModel GlobalTheory.CMModel.SqNe

theorem GlobalTheory.CMModel.SqNe.mul_notMem {p : ℕ} {F : IntermediateField ℚ ℂ} {L : PeriodPair} {t : ℂ} (h : Datum p F L t)
    {n : ℕ} (hn : Nat.Coprime n p) : (n : ℂ) * t ∉ L.lattice := by sorry
