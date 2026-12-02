-- Prove2me | solution 1 for UmegakiDPI.tendsto_umegakiNorm_faithful_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:56:36.651891+00:00
-- url     : https://prove2.me/submissions/6810d8c9-35e5-4d12-847d-84ec88547613

import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_b5.hex_85.Def_Quantum_QuantumEntropy_Common_FaithfulApproximation
import Definitions.hex_3a.hex_0a.Def_Quantum_QuantumEntropy_Common_TraceNonnegativeLinear
import Definitions.hex_2d.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_Continuity
import Theorems.hex_9b.hex_36.Thm_UmegakiDPI_tendsto_tr_faithful_cross
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_b3.hex_c1.Thm_QuantumEntropy_trace_re_pos_of_ne_zero
import Theorems.hex_18.hex_2e.Thm_QuantumState_continuous_re_trace
import Theorems.hex_6d.hex_38.Thm_SandwichedRenyiRelativeEntropy_nonneg_le_smul_of_suppLE
import Theorems.hex_a0.hex_a8.Thm_SandwichedRenyiRelativeEntropy_supportLE_map_of_cptp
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
private lemma continuity_cptp_toFun_ne_zero
    {H K : Type u} [Qudit H] [Nontrivial H] [Qudit K] [Nontrivial K]
    (Φ : CPTP H K) {rho : L H} (hrho : 0 ≤ rho) (hrho0 : rho ≠ 0) :
    Φ.toFun rho ≠ 0 := by
  intro hzero
  have htrace := Φ.trace_map rho
  have htr : (Tr rho).re = 0 := by
    rw [htrace, hzero]
    simp
  exact absurd htr (ne_of_gt (by
    simpa using QuantumEntropy.trace_re_pos_of_ne_zero hrho hrho0))
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ] in
private lemma reduction_trace_sub (A B : ℋ →L[ℂ] ℋ) :
    Tr ((A - B : ℋ →L[ℂ] ℋ) : L ℋ) =
      Tr (A : L ℋ) -
        Tr (B : L ℋ) := by
  change traceCLM (A - B) = traceCLM A - traceCLM B
  exact map_sub traceCLM A B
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
theorem _root_.solution
    {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : CPTP ℋ 𝒦)
    {ρ σ : L ℋ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hρ0 : ρ ≠ 0)
    (hsupp : SupportLE ρ σ) :
    Filter.Tendsto
      (fun lam : ℝ =>
        umegakiNorm
          (((1 - lam : ℝ) : ℂ) • Φ.toFun ρ +
            ((lam * ((Tr ρ).re /
              (Module.finrank ℂ 𝒦 : ℝ)) : ℝ) : ℂ) • 1)
          (((1 - lam : ℝ) : ℂ) • Φ.toFun σ +
            ((lam * ((Tr σ).re /
              (Module.finrank ℂ 𝒦 : ℝ)) : ℝ) : ℂ) • 1))
      (𝓝[>] (0:ℝ)) (𝓝 (umegakiNorm
        (Φ.toFun ρ)
        (Φ.toFun σ))) := by
  have hΦρ : (0 : L 𝒦) ≤ Φ.toFun ρ :=
    map_nonneg Φ.toCompletelyPositiveMap hρ
  have hΦσ : (0 : L 𝒦) ≤ Φ.toFun σ :=
    map_nonneg Φ.toCompletelyPositiveMap hσ
  have hΦsupp := supportLE_map_of_cptp Φ hρ hσ hsupp
  have hΦρ0 : Φ.toFun ρ ≠ 0 :=
    continuity_cptp_toFun_ne_zero Φ hρ hρ0
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    obtain ⟨_, _, h⟩ := nonneg_le_smul_of_suppLE hρ hσ hsupp
    exact hρ0 (le_antisymm (by simpa using h) hρ)
  have hd_pos : (0 : ℝ) < (Module.finrank ℂ 𝒦 : ℝ) := by exact_mod_cast Module.finrank_pos
  have hcρ : 0 < (Tr ρ).re /
      (Module.finrank ℂ 𝒦 : ℝ) :=
    div_pos (QuantumEntropy.trace_re_pos_of_ne_zero hρ hρ0) hd_pos
  have hcσ : 0 < (Tr σ).re /
      (Module.finrank ℂ 𝒦 : ℝ) :=
    div_pos (QuantumEntropy.trace_re_pos_of_ne_zero hσ hσ0) hd_pos
  set cρ := (Tr ρ).re /
    (Module.finrank ℂ 𝒦 : ℝ) with hcρ_def
  set cσ := (Tr σ).re /
    (Module.finrank ℂ 𝒦 : ℝ) with hcσ_def
  let Eρc : B 𝒦 := (Φ.toFun ρ).toContinuousLinearMap
  let Eσc : B 𝒦 := (Φ.toFun σ).toContinuousLinearMap
  have hΦρc : 0 ≤ Eρc := (ContinuousLinearMap.coe_le_coe_iff 0 Eρc).mp hΦρ
  have hΦσc : 0 ≤ Eσc := (ContinuousLinearMap.coe_le_coe_iff 0 Eσc).mp hΦσ
  have hΦρc0 : Eρc ≠ 0 := by
    intro h
    apply hΦρ0
    exact LinearMap.toContinuousLinearMap.injective h
  have hxlogx := tendsto_tr_faithful_cross hΦρc hΦρc (le_refl _)
    (cA := cρ) (cB := cρ) hcρ
  have hcross := tendsto_tr_faithful_cross hΦσc hΦρc hΦsupp
    (cA := cσ) (cB := cρ) hcσ
  have hden : Filter.Tendsto
      (fun lam : ℝ => (Tr (ContinuousLinearMap.toLinearMap
        (((1 - lam : ℝ) : ℂ) • Eρc +
          ((lam * cρ : ℝ) : ℂ) • 1))).re)
      (𝓝[>] (0:ℝ)) (𝓝 (Tr (ContinuousLinearMap.toLinearMap
        Eρc)).re) := by
    have key : (Tr (ContinuousLinearMap.toLinearMap
        Eρc)).re =
      (Tr (ContinuousLinearMap.toLinearMap
        (((1 - (0 : ℝ) : ℝ) : ℂ) • Eρc +
          (((0 : ℝ) * cρ : ℝ) : ℂ) • 1))).re := by simp
    rw [key]
    exact ((QuantumState.continuous_re_trace.comp
      (by fun_prop : Continuous fun lam : ℝ =>
        ((1 - lam : ℝ) : ℂ) • Eρc +
          ((lam * cρ : ℝ) : ℂ) • 1)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hnum : Filter.Tendsto
      (fun lam : ℝ => (Tr (ContinuousLinearMap.toLinearMap
        ((((1 - lam : ℝ) : ℂ) • Eρc +
            ((lam * cρ : ℝ) : ℂ) • 1) *
          (CFC.log (((1 - lam : ℝ) : ℂ) •
              Eρc +
                ((lam * cρ : ℝ) : ℂ) • 1) -
            CFC.log (((1 - lam : ℝ) : ℂ) •
              Eσc +
                ((lam * cσ : ℝ) : ℂ) • 1))))).re)
      (𝓝[>] (0:ℝ))
      (𝓝 ((Tr (ContinuousLinearMap.toLinearMap
        (Eρc * (CFC.log Eρc - CFC.log Eσc)))).re)) := by
    simpa only [mul_sub, reduction_trace_sub, Complex.sub_re] using
      hxlogx.sub hcross
  have hden0 : (Tr (ContinuousLinearMap.toLinearMap
      Eρc)).re ≠ 0 :=
    ne_of_gt (QuantumEntropy.trace_re_pos_of_ne_zero
      ((ContinuousLinearMap.coe_le_coe_iff _ _).mpr hΦρc)
      (fun h => hΦρc0 (by ext x; exact congrArg (fun A : L _ => A x) h)))
  have hEρ (lam : ℝ) :
      (((1 - lam : ℝ) : ℂ) • Φ.toFun ρ + ((lam * cρ : ℝ) : ℂ) • (1 : L 𝒦)).toContinuousLinearMap =
        ((1 - lam : ℝ) : ℂ) • Eρc + ((lam * cρ : ℝ) : ℂ) • (1 : B 𝒦) := by ext x; rfl
  have hEσ (lam : ℝ) :
      (((1 - lam : ℝ) : ℂ) • Φ.toFun σ + ((lam * cσ : ℝ) : ℂ) • (1 : L 𝒦)).toContinuousLinearMap =
        ((1 - lam : ℝ) : ℂ) • Eσc + ((lam * cσ : ℝ) : ℂ) • (1 : B 𝒦) := by ext x; rfl
  have hLρ (lam : ℝ) :
      ContinuousLinearMap.toLinearMap (((1 - lam : ℝ) : ℂ) • Eρc + ((lam * cρ : ℝ) : ℂ) • (1 : B 𝒦)) =
        ((1 - lam : ℝ) : ℂ) • Φ.toFun ρ + ((lam * cρ : ℝ) : ℂ) • (1 : L 𝒦) := by ext x; rfl
  have hLρ0 : ContinuousLinearMap.toLinearMap Eρc = Φ.toFun ρ := by ext x; rfl
  simpa only [umegakiNorm_eq_toContinuousLinearMap, Pi.div_def, hEρ, hEσ, hLρ, hLρ0] using
    hnum.div hden hden0
end UmegakiDPI
