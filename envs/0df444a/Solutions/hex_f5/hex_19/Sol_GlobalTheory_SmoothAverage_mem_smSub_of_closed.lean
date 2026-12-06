-- Prove2me | solution 1 for GlobalTheory.SmoothAverage.mem_smSub_of_closed
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:18:03.379066+00:00
-- url     : https://prove2.me/submissions/251c02e0-87fa-439c-a16c-3bfd8e038fc6

import Mathlib
import Definitions.hex_75.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupport
import Definitions.hex_50.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorWordActionContinuous
import Definitions.hex_e8.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivedActionSmoothVectorRealLinear
import Definitions.hex_d3.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SobolevContinuousFormSumLieWordInner
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsSubspaceStableSobolevFormDeriv
import Definitions.hex_34.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfContinuous
import Theorems.hex_f0.hex_f6.Thm_GlobalTheory_SmVec_rep_mul
import Theorems.hex_7f.hex_d7.Thm_GlobalTheory_SmoothAverage_continuous_pr
import Theorems.hex_02.hex_f7.Thm_GlobalTheory_SmoothAverage_hasFDerivAt_pr_zero
import Theorems.hex_09.hex_0e.Thm_GlobalTheory_SmoothAverage_pr_add
import Theorems.hex_77.hex_1b.Thm_P2M_GlobalTheory_SmoothAverage_pr_mem__4b5f327593a1
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S Formalism.L2.Theta Formalism.QuantumDeterminants Matrix GlobalTheory.SmVec GlobalTheory.SmVec.WordCont MeasureTheory Filter Asymptotics
open GlobalTheory.UnitarySmVec (pr pr_zero pr_succ pr_conj)
open scoped ContDiff InnerProductSpace Topology
open GlobalTheory GlobalTheory.SmoothAverage
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Matrix (Fin n) (Fin n) ℂ} {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
theorem solution (hG : IsUnit G) (hπ : IsURepOn (UH G) π) (N : Set H)
    (hN : ∀ v ∈ N, ∃ D : lieSub G →ₗ[ℝ] H, ∀ X : lieSub G, D X ∈ N ∧
      HasDerivAt (fun t : ℝ => π (NormedSpace.exp (t • X.1)) v) (D X) 0) : ∀ v ∈ N, v ∈ smSub G π := by
  let b := Module.finBasis ℝ (lieSub G)
  choose c hc using fun j => LinearMap.exists_extend (b.coord j)
  intro v hv k Xs hX
  obtain ⟨Y, h1, h2, h3⟩ := pr_add hG Xs hX
  have ind : ∀ m : ℕ, ∀ v ∈ N, ContDiff ℝ m fun t => π (pr Xs t) v := by
    intro m
    induction m with
    | zero => intro v _; exact contDiff_zero.2 (continuous_pr hG hπ hX v)
    | succ m ih =>
      intro v hv
      obtain ⟨D, hD⟩ := hN v hv
      have hF : ∀ t, HasFDerivAt (fun t => π (pr Xs t) v) (((π (pr Xs t)).restrictScalars ℝ).comp
          (∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).smulRight (D ⟨Y t i, h2 t i⟩))) t := by
        intro t
        have a1 := hasFDerivAt_pr_zero hG hπ (Y t) (h2 t) _ fun i => (hD ⟨Y t i, h2 t i⟩).2
        rw [← sub_self t] at a1
        have a2 := ((π (pr Xs t)).restrictScalars ℝ).hasFDerivAt.comp t
          (HasFDerivAt.comp (f := fun s => s - t) t a1 ((hasFDerivAt_id t).sub_const t))
        refine (a2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_fderiv (by ext; simp)
        show _ = π _ (π _ v)
        rw [← rep_mul hπ (pr_mem' hG hX _) (pr_mem' hG (h2 t) _), ← h3, add_sub_cancel]
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
      refine ⟨fun t => (hF t).differentiableAt, by simp, fun z => ?_⟩
      have e : ∀ t i, D ⟨Y t i, h2 t i⟩ = ∑ j, c j (Y t i) • D (b j) := fun t i => by
        conv_lhs => rw [← b.sum_repr ⟨Y t i, h2 t i⟩, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, ← b.coord_apply, ← hc j]
        rfl
      simp only [(hF _).fderiv, e, ContinuousLinearMap.comp_apply, _root_.sum_apply,
        ContinuousLinearMap.smulRight_apply, map_sum, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.map_smul_of_tower]
      refine ContDiff.sum fun i _ => ContDiff.const_smul _ (ContDiff.sum fun j _ =>
        ContDiff.smul (f := fun t => c j (Y t i)) ?_ (ih _ (hD _).1))
      exact contDiff_infty.1 (((c j).toContinuousLinearMap.contDiff).comp (h1 i)) m
  exact contDiff_infty.2 fun m => ind m v hv
