-- Prove2me | Theorems.hex_11.hex_1f.Thm_SmaleNinth_real_marked_kernel_decider
-- name    : SmaleNinth.real_marked_kernel_decider
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T21:50:13.643361+00:00
-- url     : https://prove2.me/theorems/111f4623-03de-5733-a708-57730530076d
-- title:
--   Decide positivity in a marked coordinate of a real nonnegative kernel
-- statement:
--   Construct one deterministic native RAM that decides, for an arbitrary explicitly given real matrix, whether its kernel contains a nonnegative vector with strictly positive first coordinate. Its total instruction count is polynomial in the two dimensions, uniformly in the coefficient values.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Optimization/LinearProgramming/NormalSubspace/Spec.lean

import Definitions.hex_66.hex_45.Def_OAILP_Geometry_GramEncoding
import Definitions.hex_c4.hex_b7.Def_OAILP_Specification
import Mathlib.Data.Real.Basic

open Matrix OAI.Optimization.LinearProgramming OAI.Optimization.LinearProgramming.Geometry
open scoped Matrix

theorem SmaleNinth.real_marked_kernel_decider :
    ∃ (p : RAM.Program) (c e : ℕ), ∀ (h n : ℕ) (hn : 0 < n) (M : Matrix (Fin h) (Fin n) ℝ),
      ∃ k, ∃ t : Fin (k+1) → RAM.State ℝ, k ≤ RAM.polyBound c e (h+n) ∧
        RAM.Trace p (RAM.start [h,n] (encodedGramInput M)) k t ∧
        ∃ bit : Bool, (t (Fin.last k)).output = some bit.toNat ∧
          (bit = true ↔ ∃ z : Fin n → ℝ, M *ᵥ z = 0 ∧ 0 ≤ z ∧ 0 < z ⟨0,hn⟩) := by sorry
