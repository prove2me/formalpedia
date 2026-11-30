-- Prove2me | solution 1 for ALCS.ZeroClassProof.doubling
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:17.903463+00:00
-- url     : https://prove2.me/submissions/f7597520-45ac-4f89-8a3c-169071ba6f98

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_3c.hex_0e.Def_ALCS_Background_Phillips
public import Definitions.hex_b3.hex_ec.Def_ALCS_ZeroClass
public import Theorems.hex_a3.hex_96.Thm_ALCS_exists_concat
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
theorem _root_.solution {h : ℝ} (hh : 0 ≤ h) (u : Lp U ∞ muPlus)
    (hu : ‖u‖ ≤ 1) :
    2 * ‖S.Φ h u‖ ≤ ‖S.Φ (2 * h)‖ +
      ‖S.T h (S.Φ h u) - S.Φ h u‖ := by
  obtain ⟨w, hw, hcat⟩ := exists_concat h u u (by norm_num) hu hu
  have hcomp := S.composition h h hh hh u u w hcat
  have hnorm : ‖S.Φ (2 * h) w‖ ≤ ‖S.Φ (2 * h)‖ := by
    exact ((S.Φ (2 * h)).le_opNorm w).trans
      (by simpa using mul_le_mul_of_nonneg_left hw (norm_nonneg (S.Φ (2 * h))))
  let x := S.Φ h u
  have hid : x + x = S.Φ (2 * h) w - (S.T h x - x) := by
    rw [show 2 * h = h + h by ring, hcomp]
    dsimp [x]
    abel
  have htwo : ‖x + x‖ = 2 * ‖x‖ := by
    calc
      ‖x + x‖ = ‖(2 : 𝕜) • x‖ := by rw [two_smul]
      _ = ‖(2 : 𝕜)‖ * ‖x‖ := norm_smul _ _
      _ = 2 * ‖x‖ := by rw [show ‖(2 : 𝕜)‖ = 2 from RCLike.norm_natCast 2]
  calc
    2 * ‖S.Φ h u‖ = ‖x + x‖ := htwo.symm
    _ ≤ ‖S.Φ (2 * h) w‖ + ‖S.T h x - x‖ := by
      rw [hid]
      exact norm_sub_le _ _
    _ ≤ ‖S.Φ (2 * h)‖ + ‖S.T h x - x‖ := add_le_add hnorm le_rfl
end ALCS.ZeroClassProof
