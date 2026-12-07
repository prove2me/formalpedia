-- Prove2me | solution 2 for NemytskiiLebesgue.norm_realLIE
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:21.573766+00:00
-- url     : https://prove2.me/submissions/947f82ce-480b-4ace-8593-2be722969163

module
public import Definitions.hex_c1.hex_4a.Def_LeanPool_NemytskiiLebesgue_Basic
public import Definitions.hex_80.hex_ed.Def_LeanPool_NemytskiiLebesgue_RealIso
set_option autoImplicit true
@[expose] public section
public section
open NemytskiiLebesgue
open scoped NemytskiiLebesgue
open MeasureTheory
open scoped ENNReal
theorem solution (r : ℝ) : ‖realLIE r‖ = |r| := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
