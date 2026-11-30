-- Prove2me | solution 1 for ALCS.ZeroClassProof.Pulse.free_rep
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:18.716556+00:00
-- url     : https://prove2.me/submissions/dbe321f6-82a4-45b9-ad5f-67ee83d68d02

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_3c.hex_0e.Def_ALCS_Background_Phillips
public import Definitions.hex_b3.hex_ec.Def_ALCS_ZeroClass
public import Theorems.hex_f9.hex_b6.Thm_ALCS_concat_congr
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
open ALCS.ZeroClassProof.Pulse
variable {h : ℝ} (P : Pulse U h)
namespace ALCS.ZeroClassProof.Pulse
theorem _root_.solution : ⇑P.input =ᵐ[muPlus]
    concat h ⇑P.input ⇑(0 : Lp U ∞ muPlus) := by
  have hraw : P.f = concat h P.f (fun _ => (0 : U)) := by
    funext t
    by_cases ht : t < h
    · simp [concat, ht]
    · simp [concat, ht, P.off t (Or.inr (not_lt.1 ht))]
  exact P.coe_input.trans
    ((Filter.EventuallyEq.of_eq hraw).trans
      (concat_congr h P.coe_input (Lp.coeFn_zero U ∞ muPlus)).symm)
end ALCS.ZeroClassProof.Pulse
