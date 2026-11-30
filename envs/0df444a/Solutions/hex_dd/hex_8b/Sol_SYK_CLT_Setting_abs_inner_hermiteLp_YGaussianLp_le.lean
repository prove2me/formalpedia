-- Prove2me | solution 1 for SYK.CLT.Setting.abs_inner_hermiteLp_YGaussianLp_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:44:25.87982+00:00
-- url     : https://prove2.me/submissions/d59c6549-570f-493d-8212-08cf7dcf29cb

module
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_d9.hex_2b.Def_SYK_CLT_Chaos_PartitionDerivatives
public import Definitions.hex_e1.hex_1d.Def_SYK_CLT_Chaos_PartitionHigherDerivatives
public import Theorems.hex_35.hex_8c.Thm_SYK_CLT_Setting_abs_partialMulti_Z_le
public import Theorems.hex_39.hex_74.Thm_SYK_CLT_Setting_partialMulti_Z_exp_growth
public import Theorems.hex_1e.hex_0b.Thm_SYK_CLT_Setting_hermite_coefficient_Z_eq_integral_partialMulti
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_a1.hex_69.Thm_SYK_CLT_Setting_Z_contDiff_pi
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_c2.hex_65.Thm_SYK_CLT_Setting_partition_moments
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
public import Theorems.hex_19.hex_3c.Thm_SYK_GaussianChaos_hermite_coefficient_integrable
public import Theorems.hex_16.hex_28.Thm_SYK_MatrixAnalysis_normalizedTraceCLM_apply
public import Theorems.hex_6d.hex_75.Thm_SYK_MatrixAnalysis_normalizedTrace_one
public import Theorems.hex_4b.hex_5d.Thm_SYK_couplingScale_nonneg
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_c4.hex_2e.Thm_SYK_normalizedHamiltonian_zero
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
public import Theorems.hex_5d.hex_7b.Thm_SYK_standardGaussianMeasure_eq_onEuclidean
attribute [local simp] SYK.CLT.Setting.Y_zero
attribute [local simp] SYK.CLT.Setting.logFluctuation_zero
attribute [local simp] SYK.CLT.Setting.meanLogZ_zero
attribute [local simp] SYK.CLT.Setting.meanZ_zero
attribute [local simp] SYK.CLT.Setting.relativeFluctuation_zero
attribute [local simp] SYK.CLT.Setting.varianceZ_zero
attribute [local simp] SYK.CLT.partitionFunction_zero
attribute [local simp] SYK.CLT.realPartitionFunction_zero
attribute [local simp] SYK.CLT.realPartitionFunction_zero_coupling
attribute [local simp] SYK.MatrixAnalysis.normalizedTraceCLM_apply
attribute [local simp] SYK.MatrixAnalysis.normalizedTrace_one
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedHamiltonian_zero
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero
attribute [local simp] SYK.standardGaussianMeasure_eq_onEuclidean


section
public section
open MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace
open SYK.GaussianChaos
namespace SYK.CLT
private theorem Setting.integral_Z_pi {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ) :
    (∫ g : InteractionIndex (S.N n) q → ℝ,
      S.Z β n (WithLp.toLp 2 g)
        ∂gaussianCouplings (InteractionIndex (S.N n) q)) = S.meanZ β n := by
  let ι := InteractionIndex (S.N n) q
  let F : CouplingSpace (S.N n) q → ℝ := S.Z β n
  change (∫ g, F (WithLp.toLp 2 g) ∂gaussianCouplings ι) =
    ∫ g, F g ∂((gaussianCouplings ι).map (MeasurableEquiv.toLp 2 (ι → ℝ)))
  rw [integral_map_equiv (MeasurableEquiv.toLp 2 (ι → ℝ)) F]
  rfl
private theorem Setting.abs_integral_Z_mul_hermite_le
    {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ)
    (α : InteractionIndex (S.N n) q → ℕ) :
    |∫ g, S.Z β n (WithLp.toLp 2 g) * hermiteMulti α g
      ∂gaussianCouplings (InteractionIndex (S.N n) q)| ≤
      (|β| * couplingScale (S.params n)) ^ (∑ I, α I) * S.meanZ β n := by
  let F := fun g : InteractionIndex (S.N n) q → ℝ =>
    S.Z β n (WithLp.toLp 2 g)
  have hgrowth : ∀ η : InteractionIndex (S.N n) q → ℕ, η ≤ α →
      ∃ C : ℝ, 0 < C ∧ ∀ g,
        |partialMulti η F g| ≤
          C * Real.exp (C * ‖WithLp.toLp 2 g‖) := by
    intro η _
    exact S.partialMulti_Z_exp_growth β n η
  have hi := hermite_coefficient_integrable α
    ((S.Z_contDiff_pi β n).of_le (by simp)) hgrowth
  have hcoeff := S.hermite_coefficient_Z_eq_integral_partialMulti β n α
  have hcomm : (∫ g, S.Z β n (WithLp.toLp 2 g) * hermiteMulti α g
      ∂gaussianCouplings (InteractionIndex (S.N n) q)) =
      ∫ g, hermiteMulti α g * S.Z β n (WithLp.toLp 2 g)
      ∂gaussianCouplings (InteractionIndex (S.N n) q) := by
    apply integral_congr_ae
    filter_upwards [] with g
    ring
  rw [hcomm, hcoeff]
  let A := (|β| * couplingScale (S.params n)) ^ (∑ I, α I)
  have hA : 0 ≤ A := pow_nonneg
    (mul_nonneg (abs_nonneg β) (couplingScale_nonneg (S.params n))) _
  have hZint : Integrable F
      (gaussianCouplings (InteractionIndex (S.N n) q)) :=
    (S.ZGaussian_memLp β n).integrable (by norm_num)
  calc
    _ ≤ ∫ g, |partialMulti α F g|
        ∂gaussianCouplings (InteractionIndex (S.N n) q) := abs_integral_le_integral_abs
    _ ≤ ∫ g, A * F g
        ∂gaussianCouplings (InteractionIndex (S.N n) q) := by
      apply integral_mono hi.2.norm (hZint.const_mul A)
      intro g
      exact S.abs_partialMulti_Z_le β n α g
    _ = A * S.meanZ β n := by
      rw [integral_const_mul, S.integral_Z_pi]
private theorem Setting.inner_hermiteLp_ZGaussianLp_eq_integral
    {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ)
    (α : InteractionIndex (S.N n) q → ℕ) :
    ⟪hermiteLp α, S.ZGaussianLp β n⟫_ℝ =
      ∫ g, S.Z β n (WithLp.toLp 2 g) * hermiteMulti α g
        ∂gaussianCouplings (InteractionIndex (S.N n) q) := by
  rw [MeasureTheory.L2.inner_def]
  have ha := (hermiteMulti_memLp_two α).coeFn_toLp
  have hb := (S.ZGaussian_memLp β n).coeFn_toLp
  apply integral_congr_ae
  filter_upwards [ha, hb] with g ha' hb'
  change (S.ZGaussianLp β n) g * (hermiteLp α) g = _
  rw [show (hermiteLp α) g = hermiteMulti α g from ha',
    show (S.ZGaussianLp β n) g = S.Z β n (WithLp.toLp 2 g) from hb']
end SYK.CLT
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution
    {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ)
    (α : InteractionIndex (S.N n) q → ℕ) :
    |⟪hermiteLp α, S.YGaussianLp β n⟫_ℝ| ≤
      (|β| * couplingScale (S.params n)) ^ (∑ I, α I) := by
  rw [Setting.YGaussianLp, inner_smul_right,
    S.inner_hermiteLp_ZGaussianLp_eq_integral]
  have hmean : 0 < S.meanZ β n := (S.partition_moments β n).2.2
  have hcoeff := S.abs_integral_Z_mul_hermite_le β n α
  rw [abs_mul, abs_inv, abs_of_pos hmean]
  calc
    (S.meanZ β n)⁻¹ *
        |∫ g, S.Z β n (WithLp.toLp 2 g) * hermiteMulti α g
          ∂gaussianCouplings (InteractionIndex (S.N n) q)| ≤
      (S.meanZ β n)⁻¹ *
        ((|β| * couplingScale (S.params n)) ^ (∑ I, α I) * S.meanZ β n) :=
          mul_le_mul_of_nonneg_left hcoeff (by positivity)
    _ = _ := by field_simp
end Setting
end SYK.CLT
