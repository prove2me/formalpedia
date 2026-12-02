-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.tendsto_sandwichedRenyiDiv_umegakiNorm_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:48:06.370996+00:00
-- url     : https://prove2.me/submissions/0bd030cc-1295-4e32-b00d-94cf529097e8

import Definitions.hex_de.hex_0a.Def_Quantum_QuantumEntropy_SandwichedRenyiNonNeg
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_e5.hex_4e.Def_Quantum_QuantumMechanics_BridgeCertificates
import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Theorems.hex_a8.hex_f5.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_one_re
import Theorems.hex_88.hex_66.Thm_SandwichedRenyiRelativeEntropy_hasDerivAt_sandwichedQuasi_re_one
import Theorems.hex_4f.hex_db.Thm_GeneralizedPerspectiveFunction_isStrictlyPositive_of_pdSet
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_b3.hex_c1.Thm_QuantumEntropy_trace_re_pos_of_ne_zero
import Theorems.hex_56.hex_c6.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_re_ne_zero_of_pdSetLM
import Theorems.hex_2b.hex_40.Thm_SandwichedRenyiRelativeEntropy_umegakiNorm_eq_toContinuousLinearMap
attribute [local simp] HaarUnitaryCLM.traceOutLeft_toLinearMap
attribute [local simp] HaarUnitaryCLM.traceOutRight_toLinearMap
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero


section
namespace SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open scoped ComplexOrder NNReal Topology
universe u
section Umegaki
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
private lemma sandwichedRenyiDiv_tendsto_umegaki_clm
    {ρ σ : B ℋ} (hρ : ρ ∈ pdSet (ℋ := ℋ)) (hσ : σ ∈ pdSet (ℋ := ℋ)) :
    Filter.Tendsto (fun α => sandwichedRenyiDiv α (ρ : L ℋ) (σ : L ℋ))
      (𝓝[>] (1 : ℝ)) (𝓝 (umegakiNorm (ρ : L ℋ) (σ : L ℋ))) := by
  have hρ_nn := (GeneralizedPerspectiveFunction.isStrictlyPositive_of_pdSet hρ).nonneg
  have hσ_nn := (GeneralizedPerspectiveFunction.isStrictlyPositive_of_pdSet hσ).nonneg
  have hρ0 : ρ ≠ 0 := (GeneralizedPerspectiveFunction.isStrictlyPositive_of_pdSet hρ).isUnit.ne_zero
  have hTrρ_pos : 0 < (Tr (ρ : L ℋ)).re :=
    QuantumEntropy.trace_re_pos_of_ne_zero
      ((ContinuousLinearMap.coe_le_coe_iff _ _).mpr hρ_nn)
      (fun h => hρ0 (by ext x; exact congrArg (fun A : L _ => A x) h))
  have hQ1 : (sandwichedQuasi 1 (ρ : L ℋ) (σ : L ℋ)).re =
      (Tr (ρ : L ℋ)).re :=
    sandwichedQuasi_one_re ρ σ hσ_nn hρ_nn
  have hQ1_ne : (sandwichedQuasi 1 (ρ : L ℋ) (σ : L ℋ)).re ≠ 0 := by
    rw [hQ1]
    exact ne_of_gt hTrρ_pos
  have hderiv_logf : HasDerivAt (fun α => Real.log ((sandwichedQuasi α
      (ρ : L ℋ) (σ : L ℋ)).re))
      (umegakiNorm (ρ : L ℋ) (σ : L ℋ)) 1 := by
    convert (hasDerivAt_sandwichedQuasi_re_one
      (show (ρ : L ℋ) ∈ pdSetLM (ℋ := ℋ) from by exact hρ)
      (show (σ : L ℋ) ∈ pdSetLM (ℋ := ℋ) from by exact hσ)).log
        hQ1_ne using 1
    rw [hQ1, umegakiNorm_eq_toContinuousLinearMap]
  have h_slope := (hasDerivAt_iff_tendsto_slope.mp hderiv_logf).mono_left <|
    nhdsWithin_mono _ fun _ hx => ne_of_gt hx
  refine h_slope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hα1 : (1 : ℝ) < α := hα
  have hα0 : (0 : ℝ) < α := by linarith
  have hfα_ne : (sandwichedQuasi α (ρ : L ℋ) (σ : L ℋ)).re ≠ 0 :=
    sandwichedQuasi_re_ne_zero_of_pdSetLM hα0 hρ hσ
  change slope (fun α => Real.log ((sandwichedQuasi α
    (ρ : L ℋ) (σ : L ℋ)).re)) 1 α =
      sandwichedRenyiDiv α (ρ : L ℋ) (σ : L ℋ)
  rw [slope_def_field]
  unfold sandwichedRenyiDiv
  rw [hQ1, Real.log_div hfα_ne (ne_of_gt hTrρ_pos), one_div]
  ring
end Umegaki
end SandwichedRenyiRelativeEntropy
end

set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution
    {ρ σ : L ℋ} (hρ : ρ ∈ pdSetLM (ℋ := ℋ)) (hσ : σ ∈ pdSetLM (ℋ := ℋ)) :
    Filter.Tendsto (fun α => sandwichedRenyiDiv α ρ σ) (𝓝[>] (1 : ℝ))
      (𝓝 (umegakiNorm ρ σ)) := by
  let ρc : B ℋ := ρ.toContinuousLinearMap
  let σc : B ℋ := σ.toContinuousLinearMap
  have hlim := sandwichedRenyiDiv_tendsto_umegaki_clm
    (show ρc ∈ pdSet (ℋ := ℋ) from hρ)
    (show σc ∈ pdSet (ℋ := ℋ) from hσ)
  simpa [ρc, σc] using hlim
end SandwichedRenyiRelativeEntropy
