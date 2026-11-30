-- Prove2me | Theorems.hex_0e.hex_a6.Thm_ALCS_ZeroClassProof_x_frozen
-- name    : ALCS.ZeroClassProof.x_frozen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:40.80875+00:00
-- url     : https://prove2.me/theorems/0ea657c6-2174-539f-ac79-487e626a4db9
-- title:
--   Zero Class Proof: x frozen
-- statement:
--   The Zero Class Proof construction uses the x frozen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/ZeroClass.lean#L277-L278
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/ZeroClass.lean#L277-L278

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

theorem ALCS.ZeroClassProof.x_frozen (n : ℕ) : ‖S.T (r S n) (x S n) - x S n‖ ≤ err n := by sorry
