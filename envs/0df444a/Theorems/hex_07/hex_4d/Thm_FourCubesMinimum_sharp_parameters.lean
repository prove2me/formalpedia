-- Prove2me | Theorems.hex_07.hex_4d.Thm_FourCubesMinimum_sharp_parameters
-- name    : FourCubesMinimum.sharp_parameters
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T23:18:24.848485+00:00
-- url     : https://prove2.me/theorems/074df13f-45f0-5a55-8eb8-36f021a495ea
-- title:
--   Sharp parameter counts for the four-cube equation
-- statement:
--   Let $S$ be the set of integer quadruples satisfying
--
--   $$x^3+y^3+z^3+w^3=0.$$
--
--   A cover is a finite family of polynomial maps with rational coefficients, each taking every integer input to an integer point of $S$. Its parameter count is the maximum number of integer inputs of one map. Targets may be reached up to coordinate permutation. The least parameter count is $10$ for a cover of all primitive points of $S$, and $11$ for a cover of $S$. A point is primitive when the gcd of its four coordinates is $1$. A cover of primitive points may also produce nonprimitive points.
-- source:
--   Wang Mite, The Minimum Number of Free Integer Parameters for the Four-Cube Equation, preprint v1.1, Section 1, Theorem, p. 1. https://mandolin.github.io/mandolin-maths-base/four-cubes/four-cubes-minimum-v1.1-en.pdf#page=1

import Definitions.hex_da.hex_6b.Def_FourCubesMinimum_FourCubes_MinimumStatement
set_option autoImplicit false

theorem FourCubesMinimum.sharp_parameters : FourCubesStatement.SharpParameters := by sorry
