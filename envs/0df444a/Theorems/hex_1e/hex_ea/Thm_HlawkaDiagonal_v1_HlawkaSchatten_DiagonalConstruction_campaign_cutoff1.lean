-- Prove2me | Theorems.hex_1e.hex_ea.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_campaign_cutoff1
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction.campaign_cutoff1
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T02:56:07.269483+00:00
-- url     : https://prove2.me/theorems/1eea63c3-9f49-5071-93a8-02da58b79317
-- title:
--   The least uniform complex coordinate Hlawka constant for p ≥ 1
-- statement:
--   For every real exponent p ≥ 1, let N_p(x) be the foundation's finite coordinate p-norm and let K_p be its unchanged cyclicConstant p, defined as the supremum of the cyclic ratio over t ∈ [1/2, 2].
--
--   Then K_p is the least real constant C such that the triple deficit N_p(x) + N_p(y) + N_p(z) − N_p(x + y + z) is at most C times the pair-deficit sum 2(N_p(x) + N_p(y) + N_p(z)) − N_p(x + y) − N_p(x + z) − N_p(y + z), for every natural-number dimension n and all complex vectors x, y, z in that dimension.
--
--   This combines admissibility and optimality uniformly over all finite complex coordinate dimensions. It includes dimension zero and arbitrary triples with unequal or zero norms. The same shared definitions are used throughout; the claim concerns complex diagonal matrices via their coordinate norms.
-- source:
--   Campaign template obtained from HlawkaSchatten.DiagonalConstruction.isLeast_uniform_complex_hlawkaConstant by replacing the proved cutoff 256 with 1 and renaming the theorem. Baseline: https://prove2.me/theorems/d828068e-8b2b-4f6d-86a9-7d6358026dfc . Foundation: https://prove2.me/missions/Sharp_diagonal_Hlawka_constants%3A_foundation_and_proved_cutoff_256 . The shared definitions and preamble are preserved; a lower cutoff requires a new proof.
--
--   Proof input: HlawkaDiagonal_v1.HlawkaSchatten.AllExponents.complex_isLeast (Prove2Me 7edb84df-88a9-5ccd-b9b2-20c4bce6131b). Ezzeri Esa; source commit 63734c54471eec3a212ffcf8e2d0885c9435e093; source path HlawkaSchatten/AllExponents/FromCritical.lean; Git blob 969e66761adf44a59f8faf8093594d27616467fe; source SHA-256 9afdda12198599f3c63b231824761e73fce469b04639df4f5d62a0b5c42bcf2d; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact local Git blobs verified; commit deliberately private until the separately authorized GitHub push. Lean 4.33 port with proof-local helpers; public core definitions and three public theorem inputs reused. Full analytic source inventory and content hashes are bound by the upload manifest.

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.Compact

/-! # The least dimension-independent complex coordinate Hlawka constant

This packages admissibility and the three-coordinate cyclic obstruction into
one statement, with an explicit lower cutoff on the real exponent.
-/

open HlawkaSchatten
open HlawkaSchatten.DiagonalConstruction

theorem HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction.campaign_cutoff1 :
    ∀ p : ℝ, 1 ≤ p →
      IsLeast {C : ℝ | ∀ n : ℕ,
        HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C}
        (cyclicConstant p) := by sorry
