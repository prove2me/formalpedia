-- Prove2me | solution 1 for GlobalTheory.Cyc.Decomp.zeta_prim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:15:53.483348+00:00
-- url     : https://prove2.me/submissions/2f41db13-7091-4bbb-a31c-f17f2d1b537f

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
import Theorems.hex_4d.hex_f5.Thm_GlobalTheory_Cyc_Decomp_zeta_pow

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
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
namespace GlobalTheory.Cyc.Decomp
theorem _root_.solution (j : ℕ) (hj : 1 ≤ j) :
    IsPrimitiveRoot ((AI.ζ j : OC l) : PadicComplex l) (l ^ j) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hnot : ¬ AI.ζ (1 + i) ^ l ^ i = 1 := by rw [zeta_pow]; exact AI.ζ_one
  have hfin : AI.ζ (1 + i) ^ l ^ (i + 1) = 1 := by
    rw [pow_succ, pow_mul, zeta_pow, AI.ζ_succ 0, AI.ζ_zero]
  have h := IsPrimitiveRoot.orderOf (AI.ζ (1 + i))
  rw [orderOf_eq_prime_pow hnot hfin, add_comm i 1] at h
  exact h.map_of_injective (f := (PadicComplexInt l).subtype) Subtype.val_injective
end GlobalTheory.Cyc.Decomp
