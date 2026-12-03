-- Prove2me | solution 1 for GlobalTheory.comodule_dual_invariants_integrals
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:10:11.890779+00:00
-- url     : https://prove2.me/submissions/916dce88-e5b1-4b95-bbd5-a8b3916f1fa8

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
import Theorems.hex_4d.hex_ed.Thm_GlobalTheory_mem_annihilator_ker_iff
import Theorems.hex_fa.hex_e2.Thm_GlobalTheory_smul_smul_eq_of_mem_annihilator_ker
import Theorems.hex_6f.hex_c0.Thm_GlobalTheory_invariant_iff_dualContraction
import Theorems.hex_2d.hex_39.Thm_GlobalTheory_IsCoaction_invariant_dualContraction
import Theorems.hex_d3.hex_b7.Thm_GlobalTheory_isIdempotentElem_of_mem_annihilator_ker
import Theorems.hex_fc.hex_da.Thm_GlobalTheory_eq_smul_of_mem_annihilator_ker
import Theorems.hex_d2.hex_50.Thm_GlobalTheory_ker_eq_span_one_sub
import Theorems.hex_75.hex_f9.Thm_GlobalTheory_annihilator_ker_restrictScalars_eq_span
import Theorems.hex_37.hex_d7.Thm_GlobalTheory_bijective_prod_quotient_of_mem_annihilator_ker
import Theorems.hex_53.hex_7c.Thm_GlobalTheory_existsUnique_mem_annihilator_ker
import Theorems.hex_60.hex_1c.Thm_GlobalTheory_finrank_annihilator_ker
import Theorems.hex_5e.hex_bf.Thm_GlobalTheory_one_tmul_mem_annihilator_ker
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.pderivEval_X



set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
open GlobalTheory
universe u v w
namespace GlobalTheory
theorem _root_.solution (R : Type u) [CommRing R] :
    (∀ (H : Type v) [Semiring H] [Bialgebra R H] [Module.Finite R H] [Module.Projective R H]
      (M : Type w) [AddCommGroup M] [Module R M],
      (∃ e : {ρ : M →ₗ[R] M ⊗[R] H // IsCoaction ρ} ≃ (CartierDual R H →ₐ[R] Module.End R M),
        ∀ ρ w m, e ρ w m = TensorProduct.rid R M (w.ofConv.lTensor M (ρ.1 m))) ∧
      (∀ (ρ : M →ₗ[R] M ⊗[R] H) (h : IsCoaction ρ) (m : M),
        (∀ w, h.dualAction w m = TensorProduct.rid R M (w.ofConv.lTensor M (ρ m))) ∧
        (ρ m = m ⊗ₜ 1 ↔ ∀ w : CartierDual R H, h.dualAction w m = w 1 • m) ∧
        ∀ Λ : CartierDual R H, (∀ w : CartierDual R H, w 1 = 0 → w * Λ = 0) →
          ρ (h.dualAction Λ m) = h.dualAction Λ m ⊗ₜ 1)) ∧
    (∀ (D : Type v) [CommRing D] [Algebra R D] (ε : D →ₐ[R] R),
      (∀ Λ, Λ ∈ (RingHom.ker ε).annihilator ↔ ∀ w, w * Λ = ε w • Λ) ∧
      (∀ (M : Type w) [AddCommGroup M] [Module R M] [Module D M] [IsScalarTower R D M],
        ∀ Λ ∈ (RingHom.ker ε).annihilator, ∀ (m : M) (w : D), w • Λ • m = ε w • Λ • m) ∧
      ∀ (K : Type w) [Field K] [Algebra R K] [Algebra.Etale K (K ⊗[R] D)],
        ∃ e : K ⊗[R] D, IsIdempotentElem e ∧ augmentationBaseChange K ε e = 1 ∧
          Function.Bijective
            ((augmentationBaseChange K ε).prod (Ideal.Quotient.mkₐ K (Ideal.span {e}))) ∧
          RingHom.ker (augmentationBaseChange K ε) = Ideal.span {1 - e} ∧
          (RingHom.ker (augmentationBaseChange K ε)).annihilator.restrictScalars K = K ∙ e ∧
          Module.finrank K
            ((RingHom.ker (augmentationBaseChange K ε)).annihilator.restrictScalars K) = 1 ∧
          ∀ Λ ∈ (RingHom.ker ε).annihilator, (1 : K) ⊗ₜ[R] Λ = algebraMap R K (ε Λ) • e) ∧
    (∀ (σ : Type v) [Fintype σ] [DecidableEq σ] (a : Matrix σ σ (MvPowerSeries σ R))
      (f : σ → MvPowerSeries σ R), (∀ i, f i = ∑ j, a i j * MvPowerSeries.X j) →
      ∃ ε : (MvPowerSeries σ R ⧸ Ideal.span (Set.range f)) →ₐ[R] R,
        (∀ g, ε (Ideal.Quotient.mk _ g) = MvPowerSeries.constantCoeff g) ∧
        (∀ j, Ideal.Quotient.mk (Ideal.span (Set.range f)) a.det *
          Ideal.Quotient.mk _ (MvPowerSeries.X j) = 0) ∧
        Ideal.Quotient.mk _ a.det ∈ (RingHom.ker ε).annihilator ∧
        ε (Ideal.Quotient.mk _ a.det) = (a.map MvPowerSeries.constantCoeff).det) := by
  refine ⟨fun H _ _ _ _ M _ _ => ⟨⟨coactionEquivDualAction R H M, fun ρ w m =>
      dualContraction_eq_rid ρ.1 w m⟩, fun ρ h m => ⟨fun w => dualContraction_eq_rid ρ w m,
      invariant_iff_dualContraction, fun Λ hΛ => h.invariant_dualContraction hΛ m⟩⟩,
    fun D _ _ ε => ⟨fun _ => mem_annihilator_ker_iff,
      fun M _ _ _ _ Λ hΛ => smul_smul_eq_of_mem_annihilator_ker hΛ, fun K _ _ _ => ?_⟩,
    fun σ _ _ a f hf => ⟨_, fun _ => rfl, (cramer_quotient hf).1, (cramer_quotient hf).2.1,
      (cramer_quotient hf).2.2.1⟩⟩
  obtain ⟨e, ⟨he, he1⟩, -⟩ := existsUnique_mem_annihilator_ker (augmentationBaseChange K ε)
  refine ⟨e, isIdempotentElem_of_mem_annihilator_ker he he1, he1,
    bijective_prod_quotient_of_mem_annihilator_ker he he1, ker_eq_span_one_sub he he1,
    annihilator_ker_restrictScalars_eq_span he he1, finrank_annihilator_ker _, fun Λ hΛ => ?_⟩
  simpa using eq_smul_of_mem_annihilator_ker he he1 (one_tmul_mem_annihilator_ker K hΛ)
end GlobalTheory
