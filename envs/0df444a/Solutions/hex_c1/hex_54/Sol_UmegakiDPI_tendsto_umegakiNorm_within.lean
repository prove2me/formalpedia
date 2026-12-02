-- Prove2me | solution 1 for UmegakiDPI.tendsto_umegakiNorm_within
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:59:29.636686+00:00
-- url     : https://prove2.me/submissions/7fe6600d-7f73-494b-938a-4b21c876569b

import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_b5.hex_85.Def_Quantum_QuantumEntropy_Common_FaithfulApproximation
import Definitions.hex_3a.hex_0a.Def_Quantum_QuantumEntropy_Common_TraceNonnegativeLinear
import Definitions.hex_2d.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_Continuity
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_18.hex_2e.Thm_QuantumState_continuous_re_trace
import Theorems.hex_2b.hex_40.Thm_SandwichedRenyiRelativeEntropy_umegakiNorm_eq_toContinuousLinearMap
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero


section
namespace UmegakiDPI
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open SandwichedRenyiRelativeEntropy
open scoped ComplexOrder Topology
universe u
section Umegaki
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ] in
private lemma reduction_toCLM_toLinearMap (f : B ℋ) :
    (f : L ℋ).toContinuousLinearMap = f := by
  ext x
  rfl
private lemma tendsto_umegakiNorm_within_clm {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    {a b : ℝ → B 𝒦} {a₀ b₀ : B 𝒦} {l : Filter ℝ}
    (ha : Filter.Tendsto a l (𝓝 a₀)) (hb : Filter.Tendsto b l (𝓝 b₀))
    (ha_mem : ∀ᶠ ε in l, IsSelfAdjoint (a ε) ∧ IsUnit (a ε))
    (hb_mem : ∀ᶠ ε in l, IsSelfAdjoint (b ε) ∧ IsUnit (b ε))
    (ha0 : IsSelfAdjoint a₀ ∧ IsUnit a₀) (hb0 : IsSelfAdjoint b₀ ∧ IsUnit b₀)
    (hTra0 : (Tr (a₀ : L 𝒦)).re ≠ 0) :
    Filter.Tendsto (fun ε => umegakiNorm (a ε : L 𝒦) (b ε : L 𝒦)) l
      (𝓝 (umegakiNorm (a₀ : L 𝒦) (b₀ : L 𝒦))) := by
  have hloga : Filter.Tendsto (fun ε => CFC.log (a ε)) l (𝓝 (CFC.log a₀)) :=
    (CFC.continuousOn_log a₀ ha0).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha ha_mem)
  have hlogb : Filter.Tendsto (fun ε => CFC.log (b ε)) l (𝓝 (CFC.log b₀)) :=
    (CFC.continuousOn_log b₀ hb0).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb hb_mem)
  have hnum : Filter.Tendsto (fun ε =>
      (Tr (ContinuousLinearMap.toLinearMap
        (a ε * (CFC.log (a ε) - CFC.log (b ε))))).re) l
      (𝓝 ((Tr (ContinuousLinearMap.toLinearMap
        (a₀ * (CFC.log a₀ - CFC.log b₀)))).re)) :=
    (QuantumState.continuous_re_trace.tendsto _).comp (ha.mul (hloga.sub hlogb))
  have hden : Filter.Tendsto (fun ε =>
      (Tr (ContinuousLinearMap.toLinearMap (a ε))).re) l
      (𝓝 (Tr (ContinuousLinearMap.toLinearMap a₀)).re) :=
    (QuantumState.continuous_re_trace.tendsto _).comp ha
  simpa only [umegakiNorm_eq_toContinuousLinearMap, reduction_toCLM_toLinearMap, Pi.div_def] using
    hnum.div hden hTra0
end Umegaki
end UmegakiDPI
end

set_option autoImplicit true
open UmegakiDPI
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open SandwichedRenyiRelativeEntropy
open scoped ComplexOrder Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
namespace UmegakiDPI
theorem _root_.solution {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    {a b : ℝ → L 𝒦} {a₀ b₀ : L 𝒦} {l : Filter ℝ}
    (ha : Filter.Tendsto a l (𝓝 a₀)) (hb : Filter.Tendsto b l (𝓝 b₀))
    (ha_mem : ∀ᶠ ε in l, IsSelfAdjoint (a ε) ∧ IsUnit (a ε))
    (hb_mem : ∀ᶠ ε in l, IsSelfAdjoint (b ε) ∧ IsUnit (b ε))
    (ha0 : IsSelfAdjoint a₀ ∧ IsUnit a₀) (hb0 : IsSelfAdjoint b₀ ∧ IsUnit b₀)
    (hTra0 : (Tr a₀).re ≠ 0) :
    Filter.Tendsto (fun ε => umegakiNorm (a ε) (b ε)) l (𝓝 (umegakiNorm a₀ b₀)) := by
  let e : L 𝒦 ≃⋆ₐ[ℂ] B 𝒦 :=
    { LinearMap.toContinuousLinearMap with
      map_mul' := fun _ _ => rfl
      map_star' := fun A => by
        rw [LinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
        exact LinearMap.adjoint_toContinuousLinearMap A }
  have he : Continuous e := by fun_prop
  have hsa {A : L 𝒦} (hA : IsSelfAdjoint A) : IsSelfAdjoint (e A) := by
    rw [IsSelfAdjoint] at hA ⊢
    change ContinuousLinearMap.adjoint A.toContinuousLinearMap = A.toContinuousLinearMap
    rw [← LinearMap.adjoint_toContinuousLinearMap]
    exact congrArg LinearMap.toContinuousLinearMap hA
  have hu {A : L 𝒦} (hA : IsUnit A) : IsUnit (e A) := hA.map e
  have ha' : Filter.Tendsto (fun ε => e (a ε)) l (𝓝 (e a₀)) :=
    (he.tendsto a₀).comp ha
  have hb' : Filter.Tendsto (fun ε => e (b ε)) l (𝓝 (e b₀)) :=
    (he.tendsto b₀).comp hb
  have ha_mem' : ∀ᶠ ε in l, IsSelfAdjoint (e (a ε)) ∧ IsUnit (e (a ε)) := by
    filter_upwards [ha_mem] with ε hε
    exact ⟨hsa hε.1, hu hε.2⟩
  have hb_mem' : ∀ᶠ ε in l, IsSelfAdjoint (e (b ε)) ∧ IsUnit (e (b ε)) := by
    filter_upwards [hb_mem] with ε hε
    exact ⟨hsa hε.1, hu hε.2⟩
  have hlim := tendsto_umegakiNorm_within_clm ha' hb' ha_mem' hb_mem'
    ⟨hsa ha0.1, hu ha0.2⟩ ⟨hsa hb0.1, hu hb0.2⟩ hTra0
  simpa [e] using hlim
end UmegakiDPI
