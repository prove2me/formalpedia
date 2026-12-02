-- Prove2me | solution 1 for UnitaryProducts.PaperProof.integralCell_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:59:32.458348+00:00
-- url     : https://prove2.me/submissions/67227e0c-42e5-48f1-80d4-645e108e4d28

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
public import Theorems.hex_53.hex_1d.Thm_UnitaryProducts_PaperProof_integralCellCenter_series
public import Theorems.hex_82.hex_41.Thm_UnitaryProducts_PaperProof_integralCell_conjugated
public import Theorems.hex_90.hex_b0.Thm_UnitaryProducts_PaperProof_integralCell_hasDerivAt
public import Theorems.hex_a5.hex_a4.Thm_UnitaryProducts_PaperProof_fact_adjoint


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {w : ℝ} (hw : w < 2 * π) {Ω : 𝕄}
    (hΩ : Ω.IsHermitian)
    (hwid : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w) (D : 𝕄) :
    ContDiff ℝ 1 (integralCell Ω D) ∧
    ∀ τ : ℝ, evol Ω (-τ) * integralCell Ω D τ * evol Ω τ =
      -(∑' n : ℕ, (centerCoeff n : ℂ) • (adL Ω ^ n) D) +
      ∫ s in (0 : ℝ)..τ, s • (evol Ω (-s) * D * evol Ω s) := by
  have hd := integralCell_hasDerivAt Ω D
  have hc : Continuous (integralCell Ω D) :=
    (show Differentiable ℝ (integralCell Ω D) from fun τ ↦ (hd τ).differentiableAt).continuous
  constructor
  · refine contDiff_one_iff_deriv.mpr ⟨fun τ ↦ (hd τ).differentiableAt, ?_⟩
    rw [funext fun τ ↦ (hd τ).deriv]
    fun_prop
  · intro τ
    rw [integralCell_conjugated]
    rcases Nat.eq_zero_or_pos d with rfl | hdim
    · exact Subsingleton.elim _ _
    · letI : NeZero d := ⟨hdim.ne'⟩
      have hA : ‖adL Ω‖ < 2 * π :=
        ((fact_adjoint Ω Ω Ω hΩ hwid 0).1.2.2.2.2).trans_lt hw
      rw [(integralCellCenter_series D hA).2]
end UnitaryProducts.PaperProof
