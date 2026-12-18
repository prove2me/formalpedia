-- Prove2me | Theorems.hex_08.hex_db.Thm_CoupledMinMaxHardness_corollary_3_3
-- name    : CoupledMinMaxHardness.corollary_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:14:45.761172+00:00
-- url     : https://prove2.me/theorems/08db5f82-b028-55d6-b564-9d89cfc7409a
-- title:
--   Corollary 3.3 (corrected: b : [0,1]^d → ℝ^n in QuasiVI) — QuasiVI is PPAD-hard even with a monotone operator and linear constraints
-- statement:
--   QuasiVI (Problem 8) restricted to the instances whose operator $F$ is monotone on $\mathbb R^d$ ($(F(z)-F(z'))^\top(z-z')\ge0$ for all $z,z'$) and whose constraints are linear ($A(\cdot)$ constant and $b(\cdot)$ affine on the cube) is PPAD-hard.
--
--   Differences from the source:
--   - correction: Problems 8-9: b : R^n → R^d and Q^ν(z̃) = {z : A(z̃)z ≤ b(z̃) + ν1_d} → b : [0,1]^d → R^n and ν1 with 1 ∈ R^n; reason: the printed types are inconsistent with A(z̃)z ∈ R^n; the proofs of Proposition B.2 (p. 34) and Lemma D.4 (p. 36) use b : [0,1]^d → R^n; only ill-typed data are excluded
--   - reading: the constraints are linear → A(·) is constant and b(·) is affine on [0,1]^d; reason: A(z̃)z ≤ b(z̃) is then linear in (z, z̃), as for the linear constraints g₁, g₂ of Theorem 3.2 it is derived from
--   - reading: algebraic circuits: a directed acyclic graph with gates {+, ∗, max, ×c}, also described with out-degree one and as a tree (p. 24) → straight-line circuits whose gates may be reused, with gates +, ∗, max, ×c and rational constant leaves, well-behaved (at most log₂ size(C) multiplications on any path to an output); reason: the paper adopts the model of Fearnley et al. (footnote 11), whose circuits are DAGs with constants; the affine gradients Dx + c of the paper's own reductions (p. 46) need constants
--   - encoding: PPAD-hard → CEPolytopeHard.PPADHard: every problem of the published QuasiStrictNE.PPAD reduces to the encoded promise search problem by a polynomial-time Levin reduction (CardinalMatching.SearchReduces); reason: the reductions between total search problems of Appendix A (p. 24), on concrete binary encodings
-- source:
--   arXiv:2411.03248v3, Corollary 3.3, p. 14

import Mathlib
import Definitions.hex_5d.hex_08.Def_CEPolytopeHard_PPADHard
import Definitions.hex_18.hex_78.Def_CoupledMinMaxHardness_QuasiVI
import Definitions.hex_62.hex_00.Def_CoupledMinMaxHardness_Problems

set_option autoImplicit false

namespace CoupledMinMaxHardness

/-- **Corollary 3.3** (Bernasconi, Castiglioni, Celli and Farina, arXiv:2411.03248v3, Corollary 3.3,
p. 14). "QuasiVI is PPAD-hard even if the operator F is monotone, the constraints are linear."

QuasiVI restricted to the instances whose operator is monotone on `ℝ^d`
(`(F(z) − F(z′))ᵀ(z − z′) ≥ 0`, p. 13) and whose constraints are linear (`A(·)` constant and `b(·)`
affine on the cube) is PPAD-hard.

**Formalization Note** PPAD-hardness is the published `CEPolytopeHard.PPADHard`; QuasiVI is the
encoded promise problem `quasiVI` (Problem 8, with `b : [0,1]^d → ℝ^n`). -/
theorem corollary_3_3 :
    CEPolytopeHard.PPADHard (quasiVI fun I => I.toFun.Monotone ∧ I.toFun.LinearConstraints) := by sorry

end CoupledMinMaxHardness
