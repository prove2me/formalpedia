-- Prove2me | Theorems.hex_3d.hex_f2.Thm_FourCubes_Recovery_exists_cubic_direction
-- name    : FourCubes.Recovery.exists_cubic_direction
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-11T19:26:17.555908+00:00
-- url     : https://prove2.me/theorems/3df2af76-41f3-584d-b7d3-920e119fb020
-- title:
--   Recovery of a primitive auxiliary cubic direction
-- statement:
--   Let $x=(x_1,x_2,x_3,x_4)\in\mathbb Z^4$ have cube sum zero and satisfy GoodOrder. There is an integer triple $v=(a,b,c)$ such that $h=a-b>0$, $3\nmid h$, $\gcd(a,b,c)=1$, and $$(-x_2-x_4)F(v)=hP(v)x,$$ where $F$ is the defined auxiliary cubic and $P(v)=a^2+ab+b^2$. This is a cleared-denominator direction identity, not yet exact polynomial coverage.
--
--   Source: Wang Mite, A Complete Integer Polynomial Parametrization of the Four-Cube Equation, v1.2, https://hexagonmath.org/2612.00824v1. Human-directed research and AI-assisted Lean development (ChatGPT/Codex); source code Apache-2.0. See the cited fixed repository snapshot. No claim of human peer review or minimality is made here.
-- source:
--   Wang Mite, A Complete Integer Polynomial Parametrization of the Four-Cube Equation, v1.2, https://hexagonmath.org/2612.00824v1; Sections 2–3; https://github.com/mandolin/mandolin-maths-four-cubes-lean/blob/654c1e2b3b4821971a741781142a89a53731413a/FourCubes/CubicDirection.lean#L22-L141

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_14.hex_af.Def_FourCubes_Forward
import Definitions.hex_3f.hex_47.Def_FourCubes_CommonFactor
import Definitions.hex_b1.hex_91.Def_FourCubes_Ordered

set_option autoImplicit false

open FourCubes
open FourCubes.Recovery

theorem FourCubes.Recovery.exists_cubic_direction (x : Quadruple ℤ) (hsum : x.cubeSum = 0)
    (ho : GoodOrder x) :
    ∃ v : Triple ℤ, 0 < height v ∧ ¬ (3 : ℤ) ∣ height v ∧
      igcd3 v.a v.b v.c = 1 ∧
      (cubic v).scale (-x.y-x.w) = x.scale (height v * p v) := by sorry
