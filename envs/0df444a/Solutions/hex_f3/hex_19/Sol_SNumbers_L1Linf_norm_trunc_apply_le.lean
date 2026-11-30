-- Prove2me | solution 1 for SNumbers.L1Linf.norm_trunc_apply_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T05:43:05.252636+00:00
-- url     : https://prove2.me/submissions/b246f8b0-f8ee-4ed9-83f7-a0bc56498ac6

module
public import Definitions.hex_ea.hex_a1.Def_SNumbers_Gelfand
public import Definitions.hex_c5.hex_c4.Def_SNumbers_Hilbert
public import Definitions.hex_85.hex_69.Def_SNumbers_MaxDifference
public import Definitions.hex_5e.hex_1b.Def_BasicResults_LittleGrothendieck
public import Definitions.hex_87.hex_55.Def_BasicResults_SVD
public import Definitions.hex_d8.hex_d0.Def_AddOns_Approximable
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Sequences
public import Definitions.hex_7a.hex_16.Def_SNumbers_Examples_IdentityL1Linfty
public import Theorems.hex_c9.hex_da.Thm_SNumbers_L1Linf_incl_apply
public import Theorems.hex_00.hex_c2.Thm_SNumbers_L1Linf_e_apply_self
public import Theorems.hex_7c.hex_f5.Thm_SNumbers_L1Linf_inclL1L2_apply
public import Theorems.hex_1f.hex_50.Thm_SNumbers_L1Linf_inclL2Linf_apply
public import Theorems.hex_d3.hex_2c.Thm_SNumbers_L1Linf_inclL2Linf_single
public import Theorems.hex_ce.hex_17.Thm_SNumbers_L1Linf_trunc_coord_of_lt
public import Theorems.hex_fa.hex_5d.Thm_SNumbers_L1Linf_trunc_coord_of_le
public import Theorems.hex_4a.hex_6f.Thm_ContinuousLinearMap_rank_zero
public import Theorems.hex_0a.hex_88.Thm_John_rankOneSA_apply
public import Theorems.hex_cb.hex_a9.Thm_SNumbers_Complexification_adjoint_complexify
public import Theorems.hex_20.hex_bb.Thm_SNumbers_Complexification_complexify_conj
public import Theorems.hex_a7.hex_c1.Thm_SNumbers_Complexification_complexify_fst
public import Theorems.hex_34.hex_14.Thm_SNumbers_Complexification_complexify_ofReal
public import Theorems.hex_55.hex_f1.Thm_SNumbers_Complexification_complexify_snd
public import Theorems.hex_e4.hex_9e.Thm_SNumbers_Complexification_norm_complexify
public import Theorems.hex_d1.hex_fc.Thm_SNumbers_approximationNumber_zero_eq_norm
public import Theorems.hex_ea.hex_47.Thm_SNumbers_bernsteinNumber_zero_eq_norm
public import Theorems.hex_6c.hex_c2.Thm_SNumbers_padFin_apply
public import Theorems.hex_86.hex_0c.Thm_SNumbers_signedSum_empty
public import Theorems.hex_85.hex_42.Thm_SNumbers_sum_norm_apply_le_norm_l1
public import Theorems.hex_0d.hex_3b.Thm_Submodule_liftQL_mkQL
attribute [local simp] ContinuousLinearMap.rank_zero
attribute [local simp] John.rankOneSA_apply
attribute [local simp] SNumbers.Complexification.adjoint_complexify
attribute [local simp] SNumbers.Complexification.complexify_conj
attribute [local simp] SNumbers.Complexification.complexify_fst
attribute [local simp] SNumbers.Complexification.complexify_ofReal
attribute [local simp] SNumbers.Complexification.complexify_snd
attribute [local simp] SNumbers.Complexification.norm_complexify
attribute [local simp] SNumbers.approximationNumber_zero_eq_norm
attribute [local simp] SNumbers.bernsteinNumber_zero_eq_norm
attribute [local simp] SNumbers.padFin_apply
attribute [local simp] SNumbers.signedSum_empty
attribute [local simp] Submodule.liftQL_mkQL


attribute [local simp] SNumbers.L1Linf.incl_apply
attribute [local simp] SNumbers.L1Linf.e_apply_self
attribute [local simp] SNumbers.L1Linf.inclL1L2_apply
attribute [local simp] SNumbers.L1Linf.inclL2Linf_apply
attribute [local simp] SNumbers.L1Linf.inclL2Linf_single

set_option autoImplicit true
@[expose] public section
public section
open scoped ENNReal
open SNumbers SNumbers.L1Linf
variable {𝕜 : Type*} [RCLike 𝕜]
variable (A : L2 𝕜 →L[𝕜] L1 𝕜) (B : Linf 𝕜 →L[𝕜] L2 𝕜)
namespace SNumbers.L1Linf
theorem _root_.solution (m : ℕ) (x : L2 𝕜) : ‖trunc A m x‖ ≤ ‖A x‖ := by
  refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _) fun s => ?_
  have hone : ((1 : ℝ≥0∞)).toReal = (1 : ℝ) := by norm_num
  simp only [hone, Real.rpow_one]
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => i < m)]
  have hlow : ∑ i ∈ s.filter (fun i => i < m), ‖(trunc A m x) i‖
      = ∑ i ∈ s.filter (fun i => i < m), ‖A x i‖ :=
    Finset.sum_congr rfl fun i hi => by
      rw [trunc_coord_of_lt A m x (Finset.mem_filter.mp hi).2]
  have hhigh : ∑ i ∈ s.filter (fun i => ¬ i < m), ‖(trunc A m x) i‖ = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [trunc_coord_of_le A m x (not_lt.mp (Finset.mem_filter.mp hi).2), norm_zero]
  rw [hlow, hhigh, add_zero]
  exact sum_norm_apply_le_norm_l1 (A x) _
end SNumbers.L1Linf
