-- Prove2me | Theorems.hex_01.hex_e9.Thm_PvsNP_projected_inputs_le_outputs
-- name    : PvsNP.projected_inputs_le_outputs
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T20:26:23.352325+00:00
-- url     : https://prove2.me/theorems/01e96e19-2c4e-5d43-ad83-fcb994585fb1
-- title:
--   A finite output label determines at most one input label per fibre
-- statement:
--   A finite family of runs carries an input label and an output label. If runs of this family with the same output label always have the same input label, the number of input labels is at most the number of output labels.
-- source:
--   Charging the variability of an input window to its output positions in local replay.

import Mathlib

theorem PvsNP.projected_inputs_le_outputs {Run Input Output : Type*}
    [DecidableEq Input] [DecidableEq Output] (family : Finset Run)
    (input : Run → Input) (output : Run → Output)
    (determined : ∀ a ∈ family, ∀ b ∈ family, output a = output b → input a = input b) :
    (family.image input).card ≤ (family.image output).card := by sorry
