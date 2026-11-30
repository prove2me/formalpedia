-- Prove2me | solution 1 for Auto.thetaTOffcenter_integrable_shift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:44:30.386138+00:00
-- url     : https://prove2.me/submissions/fc3b679e-85f6-4fd3-9b51-abf728832cbc

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Theorems.hex_af.hex_dc.Thm_Auto_thetaTOffcenter_sq_eq_scaled
public import Theorems.hex_36.hex_b4.Thm_Auto_aux_integrable_scaledBracketBumpReal_translate


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (R v : ℝ) (hR : 0 < R) :
    Integrable (fun t : ℝ ↦ bracketBump (v - t * R) ^ 2) := by
  let f : ℝ → ℝ := fun t ↦ R⁻¹ *
    scaledBracketBumpReal 2 R⁻¹ (v / R - t)
  have hf : Integrable f := by
    have hbase := aux_integrable_scaledBracketBumpReal_translate 2 R⁻¹ (v / R)
      (by norm_num : (1 : ℝ) < 2) (inv_pos.mpr hR)
    exact hbase.const_mul R⁻¹
  have hfg : f = fun t : ℝ ↦ bracketBump (v - t * R) ^ 2 := by
    funext t
    dsimp [f]
    rw [thetaTOffcenter_sq_eq_scaled]
    unfold scaledBracketBumpReal
    norm_num only [inv_one, one_mul]
    have harg : (R⁻¹)⁻¹ * (v / R - t) = v - t * R := by
      field_simp [hR.ne']
    rw [harg]
    field_simp [hR.ne']
  rw [← hfg]
  exact hf
end Auto
