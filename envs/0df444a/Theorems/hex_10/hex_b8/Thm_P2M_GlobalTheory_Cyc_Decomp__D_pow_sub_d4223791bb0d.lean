-- Prove2me | Theorems.hex_10.hex_b8.Thm_P2M_GlobalTheory_Cyc_Decomp__D_pow_sub_d4223791bb0d
-- name    : P2M_GlobalTheory_Cyc_Decomp__D_pow_sub_d4223791bb0d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:56:27.014148+00:00
-- url     : https://prove2.me/theorems/10b83cd6-97ac-5337-9e62-33db24ca4387
-- title:
--   P2 M Global Theory Cyc Decomp  D pow sub d4223791bb0d: P2 M Global Theory Cyc Decomp  D pow sub d4223791bb0d
-- statement:
--   The P2 M Global Theory Cyc Decomp  D pow sub d4223791bb0d construction uses the P2 M Global Theory Cyc Decomp  D pow sub d4223791bb0d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDecompletionFrameOfLattice.lean#L103-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDecompletionFrameOfLattice.lean#L103-L123

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_58.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeAlgebraMapOC
import Definitions.hex_b9.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceAlmostOntoOfLevels
import Definitions.hex_4e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OcTensorCoeffActionMatrixMultiplicativeStatement
import Definitions.hex_c5.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompletionFrameOfMatrixFormStatement
import Definitions.hex_fe.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFontaineThetaFrobeniusInverseShiftStatement
import Definitions.hex_9d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KapIdemMemInCStatement
import Definitions.hex_e3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OcTensorCoeffBasisCoordsMemCyclotomicLevelOfPoweStatement
import Definitions.hex_f5.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtRho1OfMemIdealPowerStatement
import Definitions.hex_26.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IoEquivariantStatement
import Definitions.hex_27.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankCountStatement
import Definitions.hex_12.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicLevelSubgroupMemWachSubgroupsStatement
import Definitions.hex_13.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimeEqMulPrimitiveRootSubOnePowStatement
import Definitions.hex_70.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAinfTensorLatticeSpecialisationStatement
import Definitions.hex_56.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemilinearIteratePrimePowSubMemFiltrationStatement
import Definitions.hex_9f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionSubMemSpanPowSuccStatement
import Definitions.hex_7b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegralStatement
import Definitions.hex_a5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeSandwichAinfStatement
import Definitions.hex_5b.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorPropertiesStatement
import Definitions.hex_4b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPrimitiveRootPrimePowSubOnePadicComplexStatement
import Definitions.hex_38.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDecompletionFrameOfLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.Decomp
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
variable (S : Sit) (E : S.Comparison₂) (T : LocLat S.G S.Qp S.LL S.O)
  (N : Submodule (LetA S.O S.n) (S.W.DD T))

theorem P2M_GlobalTheory_Cyc_Decomp__D_pow_sub_d4223791bb0d (l : ℕ) [Fact l.Prime] (g : S.W.Gam)
    (hN : ∀ x ∈ N, S.W.γD T g x ∈ N)
    (hπ : ∀ x ∈ N, S.W.γD T g x - x ∈ (Ideal.span {(letπ : LetA S.O S.n)}) • N)
    (hA : ∀ (k : ℕ), ∀ a ∈ (Ideal.span {((l : ℕ) : LetA S.O S.n), letπ}) ^ k,
      S.W.γA g a - a ∈ (Ideal.span {((l : ℕ) : LetA S.O S.n), letπ}) ^ (k + 1))
    (j : ℕ) (y : ↥N) :
    ∃ y' : ↥N, (y' : S.W.DD T) = S.W.γD T (g ^ l ^ (j + 1)) y ∧
      y' - y ∈ (Ideal.span {((l : ℕ) : LetA S.O S.n) ^ 2} ⊔
        (Ideal.span {((l : ℕ) : LetA S.O S.n), letπ}) ^ (l ^ j)) • (⊤ : Submodule (LetA S.O S.n) ↥N) := by sorry

alias «GlobalTheory».«Cyc».«Decomp».«γD_pow_sub» := P2M_GlobalTheory_Cyc_Decomp__D_pow_sub_d4223791bb0d
