-- Prove2me | solution 1 for ALCS.ZeroClassProof.x_norm_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:50.465121+00:00
-- url     : https://prove2.me/submissions/59ea3429-d9a3-487b-b873-09f610be06e7

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_3c.hex_0e.Def_ALCS_Background_Phillips
public import Definitions.hex_b3.hex_ec.Def_ALCS_ZeroClass
public import Theorems.hex_ca.hex_97.Thm_ALCS_ZeroClassProof_err_tendsto
public import Theorems.hex_68.hex_50.Thm_ALCS_ZeroClassProof_h_tendsto
public import Theorems.hex_ea.hex_9b.Thm_ALCS_ZeroClassProof_x_near
public import Theorems.hex_f0.hex_da.Thm_ALCS_ZeroClassProof_x_le
public import Theorems.hex_62.hex_0a.Thm_ALCS_ZeroClassProof_ell_le
public import Theorems.hex_11.hex_80.Thm_ALCS_ZeroClassProof_norm_Phi_tendsto
public import Theorems.hex_05.hex_f9.Thm_Phillips_chi_apply
public import Theorems.hex_19.hex_aa.Thm_Phillips_e_apply
attribute [local simp] Phillips.chi_apply
attribute [local simp] Phillips.e_apply



set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
open scoped BigOperators
variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
open ALCS
open ALCS.ZeroClassProof
variable (S : ALCS 𝕜 X U ∞)
namespace ALCS.ZeroClassProof
theorem _root_.solution : Tendsto (fun n => ‖x S n‖) atTop (𝓝 (ell S)) := by
  have hk := norm_Phi_tendsto S (h S) (h_pos S) (h_tendsto S)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hk ε hε
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 err_tendsto ε hε
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hkdist := hN₁ n (le_trans (le_max_left _ _) hn)
  have hedist := hN₂ n (le_trans (le_max_right _ _) hn)
  have hkabs : |‖S.Φ (h S n)‖ - ell S| < ε := by
    simpa only [Real.dist_eq] using hkdist
  have he : err n < ε := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos (err_pos n)] using hedist
  have hupper := x_le S n
  have hnear := x_near S n
  have hlower := ell_le S (h S n) (h_pos S n)
  rw [Real.dist_eq]
  obtain ⟨_, hkright⟩ := abs_lt.1 hkabs
  exact abs_lt.2 ⟨by linarith, by linarith⟩
end ALCS.ZeroClassProof
