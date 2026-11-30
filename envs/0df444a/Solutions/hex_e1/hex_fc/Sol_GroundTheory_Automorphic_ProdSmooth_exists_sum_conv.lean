-- Prove2me | solution 1 for GroundTheory.Automorphic.ProdSmooth.exists_sum_conv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:35:48.957129+00:00
-- url     : https://prove2.me/submissions/692f3caf-b47c-4fad-94e2-b398a1d96e7a

import Mathlib
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_c1.hex_ae.Def_GroundTheory_AutomorphicForms_AdelicDixmierMalliavinProduct
import Theorems.hex_80.hex_dc.Thm_GroundTheory_Automorphic_ProdSmooth_cosetInd_apply
import Theorems.hex_a7.hex_a9.Thm_GroundTheory_Automorphic_ProdSmooth_t2Space_left
import Theorems.hex_9a.hex_f2.Thm_GroundTheory_Automorphic_ProdSmooth_locallyCompactSpace_left
import Theorems.hex_32.hex_8e.Thm_GroundTheory_Automorphic_ProdSmooth_isSumConv_finsetSum
import Theorems.hex_67.hex_0d.Thm_GroundTheory_Automorphic_ProdSmooth_isSumConv_tensorFun_groupConv
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_2a.hex_17.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_smul
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_ce.hex_24.Thm_GroundTheory_Automorphic_dixmierMalliavin
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernelC_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rightRegular_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open scoped Manifold ContDiff Topology
open Set MeasureTheory Measure Topology Pointwise
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory.Automorphic.ProdSmooth
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {A : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
  {B : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G]
namespace GroundTheory.Automorphic.ProdSmooth
theorem _root_.solution (h : IsExpLieAlgebra A 𝔤) (e : G ≃ₜ* A × B) (μ : Measure G)
    [μ.IsHaarMeasure] (f : CompactlySupportedContinuousMap G ℂ) (hf : IsSmooth h e f) :
    ∃ (n : ℕ) (φ ψ : Fin n → CompactlySupportedContinuousMap G ℂ),
      (∀ i, IsSmooth h e (φ i) ∧ IsSmooth h e (ψ i)) ∧ f = ∑ i, conv μ (φ i) (ψ i) := by
  classical
  obtain ⟨hsm, V, hVo, hVc, hinv⟩ := hf
  have : T2Space A := t2Space_left e
  have : LocallyCompactSpace A := locallyCompactSpace_left e
  borelize (↥A)
  let μA : Measure A := Measure.haar
  set S : Set B := (fun x => (e x).2) '' tsupport f with hSdef
  have hS : IsCompact S := f.hasCompactSupport.image (continuous_snd.comp e.continuous)
  obtain ⟨t, -, hcov⟩ := hS.elim_nhds_subcover (fun b => b • (V : Set B))
    (fun b _ => (hVo.smul b).mem_nhds ((mem_leftCoset_iff b).2 (by simp)))
  let T : Finset (B ⧸ V) := t.image (QuotientGroup.mk : B → B ⧸ V)
  let r : B ⧸ V → B := fun q => q.out
  have hr : ∀ (q : B ⧸ V) (y : B), (r q)⁻¹ * y ∈ V ↔ (y : B ⧸ V) = q := by
    intro q y
    rw [← QuotientGroup.eq, QuotientGroup.out_eq', eq_comm]
  let fq : B ⧸ V → A → ℂ := fun q a => f (e.symm (a, r q))

  have hdec : ∀ x, f x = ∑ q ∈ T, tensorFun e (fq q) (cosetInd V (r q)) x := by
    intro x
    have h1 : ∀ q, tensorFun e (fq q) (cosetInd V (r q)) x =
        if ((e x).2 : B ⧸ V) = q then fq q (e x).1 else 0 := by
      intro q
      rw [tensorFun, cosetInd_apply]
      by_cases hq : ((e x).2 : B ⧸ V) = q
      · rw [if_pos ((hr q _).2 hq), if_pos hq, mul_one]
      · rw [if_neg (fun h' => hq ((hr q _).1 h')), if_neg hq, mul_zero]
    simp_rw [h1]
    rw [Finset.sum_ite_eq]
    by_cases hT : ((e x).2 : B ⧸ V) ∈ T
    · rw [if_pos hT]
      set q : B ⧸ V := ((e x).2 : B ⧸ V)
      have hv : (r q)⁻¹ * (e x).2 ∈ V := (hr q _).2 rfl
      have hx : x = e.symm ((e x).1, r q) * e.symm (1, (r q)⁻¹ * (e x).2) := by
        rw [← map_mul, Prod.mk_mul_mk, mul_one, mul_inv_cancel_left]
        exact (e.symm_apply_apply x).symm
      change f x = f (e.symm ((e x).1, r q))
      conv_lhs => rw [hx]
      exact hinv _ _ hv
    · rw [if_neg hT]
      by_contra hfx
      have hxS : (e x).2 ∈ S := ⟨x, subset_tsupport _ hfx, rfl⟩
      obtain ⟨b, hbt, hb⟩ := mem_iUnion₂.1 (hcov hxS)
      apply hT
      refine Finset.mem_image.2 ⟨b, hbt, ?_⟩
      exact QuotientGroup.eq.2 ((mem_leftCoset_iff b).1 hb)

  have hfq : ∀ q, IsSumConv μ (IsSmooth h e) (tensorFun e (fq q) (cosetInd V (r q))) := by
    intro q
    have hcs : HasCompactSupport (fq q) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (f.hasCompactSupport.image (continuous_fst.comp e.continuous)) ?_
      intro a ha
      exact ⟨e.symm (a, r q), subset_tsupport _ ha, congrArg Prod.fst (e.apply_symm_apply _)⟩
    obtain ⟨m, φ, ψ, hφψ, hfeq⟩ := dixmierMalliavin h μA (fq q) (hsm (r q)) hcs
    have hsum : tensorFun e (fq q) (cosetInd V (r q)) =
        ∑ i, tensorFun e (groupConv μA (φ i) (ψ i)) (cosetInd V (r q)) := by
      funext x
      rw [Finset.sum_apply]
      simp only [tensorFun]
      rw [hfeq, Finset.sum_apply, Finset.sum_mul]
    rw [hsum]
    exact isSumConv_finsetSum μ _ _ fun i _ => isSumConv_tensorFun_groupConv h e μ μA
      (hφψ i).1 (hφψ i).2.1 (hφψ i).2.2.1 (hφψ i).2.2.2 V hVo hVc (r q)
  obtain ⟨n, φ, ψ, hP, hF⟩ := isSumConv_finsetSum μ (IsSmooth h e) T (fun q _ => hfq q)
  refine ⟨n, φ, ψ, hP, ?_⟩
  ext x
  rw [CompactlySupportedContinuousMap.sum_apply, hdec x, ← hF x, Finset.sum_apply]
end GroundTheory.Automorphic.ProdSmooth
