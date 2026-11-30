-- Prove2me | Theorems.hex_27.hex_0f.Thm_Convexity_StdSimplex_isOpen_positiveInterior
-- name    : Convexity.StdSimplex.isOpen_positiveInterior
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:56:29.850475+00:00
-- url     : https://prove2.me/theorems/270f21fa-4772-58e5-bd0c-ed850a3b1c00
-- title:
--   Std Simplex: is Open positive Interior
-- statement:
--   The Std Simplex construction uses the is Open positive Interior property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Interior.lean#L78-L83
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Interior.lean#L78-L83

module
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Definitions.hex_74.hex_f3.Def_StdSimplexMeasure_IntrinsicMeasure
public import Definitions.hex_c3.hex_76.Def_StdSimplexMeasure_Interior
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Convexity Convexity.StdSimplex
variable {ι : Type*} [Fintype ι]

theorem Convexity.StdSimplex.isOpen_positiveInterior : IsOpen (positiveInterior (ι := ι)) := by sorry
