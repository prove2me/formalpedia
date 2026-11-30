-- Prove2me | Theorems.hex_3f.hex_60.Thm_ALCS_ZeroClassProof_packedOperator_close
-- name    : ALCS.ZeroClassProof.packedOperator_close
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:57.10358+00:00
-- url     : https://prove2.me/theorems/3f609483-3fa5-5354-a1cc-7a7e3fdfd722
-- title:
--   Zero Class Proof: packed Operator close
-- statement:
--   `‖S e_n - x_n‖ ≤ 2^{-n}`, equation `eq:Sen-xn`.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/ZeroClass.lean#L532-L535
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/ZeroClass.lean#L532-L535

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_3c.hex_0e.Def_ALCS_Background_Phillips
public import Definitions.hex_b3.hex_ec.Def_ALCS_ZeroClass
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

theorem ALCS.ZeroClassProof.packedOperator_close (n : ℕ) :
    ‖packedOperator S (Phillips.e n) - x S n‖ ≤ err n := by sorry
