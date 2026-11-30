-- Prove2me | Theorems.hex_32.hex_47.Thm_RamanujanNested_oscillatory_controlled_negative
-- name    : RamanujanNested.oscillatory_controlled_negative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:58:18.720943+00:00
-- url     : https://prove2.me/theorems/3247f9e9-0a35-4664-884b-3f48a5d7d92a
-- title:
--   Ramanujan Nested: oscillatory controlled negative
-- statement:
--   General `α ≥ 0`: the paper's admissibility condition, made explicit, via
--   Lemma 1. Realness (nonnegative radicand at every step) and boundedness both
--   follow once `α ≤ 1 / rStar (1+α)` is supplied.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/Oscillatory.lean#L58-L69
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/Oscillatory.lean#L58-L69

module
public import Definitions.hex_8c.hex_dc.Def_RamanujanNested_ControlledNegative
public import Definitions.hex_a7.hex_ad.Def_RamanujanNested_Convergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Definitions.hex_14.hex_cc.Def_RamanujanNested_Oscillatory
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.oscillatory_controlled_negative {α : ℝ} (hα : 0 ≤ α)
    (hadm : α ≤ 1 / rStar (1 + α)) (T : ℝ) (hT0 : 0 ≤ T) (hTA : T ≤ rStar (1 + α)) :
    ∀ d, (0 ≤ rollUp (oscillatoryCoeff α) T d ∧
            rollUp (oscillatoryCoeff α) T d ≤ rStar (1 + α)) ∧
          (0 ≤ 1 + oscillatoryCoeff α 1 *
                rollUp (fun k => oscillatoryCoeff α (k + 1)) T d) := by sorry
