-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.quasiVarOpt_pdSetLM
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:29:29.412074+00:00
-- url     : https://prove2.me/submissions/7ed28f02-73d2-469f-8397-0e4dec678372

import Definitions.hex_bf.hex_e8.Def_Quantum_QuantumEntropy_SandwichedRenyi_DefinitionCore
import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_87.hex_fb.Def_Quantum_TraceInequality_LiebAndo_LinearMapsCore
import Definitions.hex_e7.hex_c3.Def_Quantum_QuantumEntropy_SandwichedRenyi_JointConvexityLinear
import Theorems.hex_d9.hex_1d.Thm_SandwichedRenyiRelativeEntropy_isUnit_of_pdSetLM
import Theorems.hex_83.hex_c6.Thm_SandwichedRenyiRelativeEntropy_pdSetLM_star_conjugate
import Theorems.hex_32.hex_22.Thm_SandwichedRenyiRelativeEntropy_pdSetLM_strictPositivity_certificate
import Theorems.hex_12.hex_5c.Thm_SandwichedRenyiRelativeEntropy_quasiVarOpt_eq_direct

section
open QuantumState
open scoped ComplexOrder NNReal Topology
namespace SandwichedRenyiRelativeEntropy
section JointConvexity
open LiebAndoTrace GeneralizedPerspectiveFunction
open scoped MatrixOrder
universe u₃
variable {ℋ : Type u₃} [Qudit ℋ]
private lemma rpow_conj_pdSetLM {β q : ℝ}
    {ρ σ : L ℋ} (hρ : ρ ∈ pdSetLM (ℋ := ℋ)) (hσ : σ ∈ pdSetLM (ℋ := ℋ)) :
    star (CFC.rpow σ β) * CFC.rpow (star (CFC.rpow σ β) * ρ *
      CFC.rpow σ β) q * CFC.rpow σ β ∈ pdSetLM (ℋ := ℋ) := by
  have hrpow_pd : ∀ {A : L ℋ}, A ∈ pdSetLM (ℋ := ℋ) →
      ∀ p : ℝ, CFC.rpow A p ∈ pdSetLM (ℋ := ℋ) := by
    intro A hA p
    exact (pdSetLM_strictPositivity_certificate _).2
      (IsStrictlyPositive.rpow A p ((pdSetLM_strictPositivity_certificate A).1 hA))
  have hP_pd : CFC.rpow σ β ∈ pdSetLM (ℋ := ℋ) := hrpow_pd hσ β
  have hP_unit := isUnit_of_pdSetLM hP_pd
  exact pdSetLM_star_conjugate (hrpow_pd (pdSetLM_star_conjugate hρ hP_unit) q) hP_unit
variable [Nontrivial ℋ]
end JointConvexity
section UnitaryInvariance
universe u₄
variable {ℋ : Type u₄} [Qudit ℋ]
open scoped NNReal
end UnitaryInvariance
section TensorMultiplicativity
open QuantumChannel TensorProduct
universe u₁ u₂
variable {ℋ₁ : Type u₁} {ℋ₂ : Type u₂} [Qudit ℋ₁] [Qudit ℋ₂]
end TensorMultiplicativity
end SandwichedRenyiRelativeEntropy
end

set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open LiebAndoTrace GeneralizedPerspectiveFunction
open scoped MatrixOrder
universe u₃
variable {ℋ : Type u₃} [Qudit ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution {α : ℝ} (hα0 : 0 < α) (hα_ne1 : α ≠ 1)
    {ρ σ : L ℋ} (hρ : ρ ∈ pdSetLM (ℋ := ℋ)) (hσ : σ ∈ pdSetLM (ℋ := ℋ)) :
    quasiVarOpt α ρ σ ∈ pdSetLM (ℋ := ℋ) := by
  have _ : α ≠ 0 ∧ α - 1 ≠ 0 :=
    ⟨ne_of_gt hα0, sub_ne_zero.mpr hα_ne1⟩
  rw [quasiVarOpt_eq_direct]
  have hP_sa : IsSelfAdjoint (CFC.rpow σ ((1 - α) / (2 * α))) :=
    IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
  have key := rpow_conj_pdSetLM (β := (1 - α) / (2 * α)) (q := α - 1) hρ hσ
  rwa [hP_sa.star_eq] at key
end SandwichedRenyiRelativeEntropy
