-- Prove2me | solution 1 for ALCS.ZeroClassProof.x_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:44.07445+00:00
-- url     : https://prove2.me/submissions/5434791f-7bf7-4918-81da-121dfe0af69c

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_3c.hex_0e.Def_ALCS_Background_Phillips
public import Definitions.hex_b3.hex_ec.Def_ALCS_ZeroClass
public import Theorems.hex_89.hex_c8.Thm_ALCS_ZeroClassProof_Pulse_norm_input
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
theorem _root_.solution (n : ℕ) : ‖x S n‖ ≤ ‖S.Φ (h S n)‖ := by
  exact ((S.Φ (h S n)).le_opNorm _).trans
    (by simpa using
      mul_le_mul_of_nonneg_left (data S n).pulse.norm_input (norm_nonneg (S.Φ (h S n))))
end ALCS.ZeroClassProof
