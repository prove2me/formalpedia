-- Prove2me | solution 1 for GlobalTheory.TauFrame.exists_sep_elem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:36:05.704331+00:00
-- url     : https://prove2.me/submissions/16c29983-7a09-4440-b9ea-d49eb10c0ac6

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_ba.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubBasis
import Definitions.hex_38.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDecompletionFrameOfLattice
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_88.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisOfFullLattice
import Definitions.hex_c5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteJumpsInfFiltration
import Definitions.hex_ce.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeRhamTensorCoordinatesOfBasis
import Definitions.hex_b6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TmulMemFilV
import Definitions.hex_1f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralFactorOfIdempotentSubfield
import Definitions.hex_c2.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCoeAutLeOneIff
import Definitions.hex_31.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteDimensionalKsOfGood
import Definitions.hex_6d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSymbolBasis
import Definitions.hex_c5.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTauComponentFrameOfLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TauFrame
theorem solution (F K : Type) [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K] :
    ∃ (n : ℕ) (α β : Fin n → K),
      (∀ κ : K, ∑ j, (κ * α j) ⊗ₜ[F] β j = ∑ j, α j ⊗ₜ[F] (κ * β j)) ∧ ∑ j, α j * β j = 1 := by
  haveI := Algebra.FormallyUnramified.of_isSeparable F K
  obtain ⟨n, α, β, h⟩ := TensorProduct.exists_sum_tmul_eq (Algebra.FormallyUnramified.elem F K)
  refine ⟨n, α, β, fun κ => ?_, ?_⟩
  · have := Algebra.FormallyUnramified.one_tmul_mul_elem (R := F) (S := K) κ
    rw [h] at this
    simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul] at this
    exact this.symm
  · have := Algebra.FormallyUnramified.lmul_elem (R := F) (S := K)
    rw [h] at this
    simpa using this
