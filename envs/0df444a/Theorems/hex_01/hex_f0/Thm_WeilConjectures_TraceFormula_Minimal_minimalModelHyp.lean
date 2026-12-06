-- Prove2me | Theorems.hex_01.hex_f0.Thm_WeilConjectures_TraceFormula_Minimal_minimalModelHyp
-- name    : WeilConjectures.TraceFormula.Minimal.minimalModelHyp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T16:23:34.227738+00:00
-- url     : https://prove2.me/theorems/01f0cbe4-1821-546f-952e-4e19fb363214
-- title:
--   Every bounded matrix complex over Z/ℓ^(ν+1) has a minimal model
-- statement:
--   Fix a prime $\ell$. For every $\nu$ and $N$, every matrix complex $C$ over $\mathbb Z/\ell^{\nu+1}$ whose ranks vanish above degree $N$ has a minimal model in degrees $\le N$: a matrix complex $M$ over $\mathbb Z/\ell^{\nu+1}$, with ranks vanishing above $N$, all of whose differentials vanish modulo $\ell$, together with a homotopy equivalence $M\simeq C$ (this is the predicate `MinimalModelHyp ℓ` of `MinimalModelRectification`).
--
--   The proof eliminates, one at a time, the entries of the differentials that are units (nonzero modulo $\ell$; $\mathbb Z/\ell^{\nu+1}$ is local) by the Gaussian elimination of `GaussianEliminationComplex`, which lowers the total rank by $2$ and preserves the homotopy type; the process stops at a minimal complex.
-- source:
--   Auxiliary lemma of this formalization (standard homological algebra: minimal complexes of finite free modules over a local ring, by Gaussian elimination). It serves P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, « Rapport sur la formule des traces », 4.13, pp. 97–98. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_a9.hex_61.Def_WeilConjectures_TraceFormula_MatrixComplexHomotopy
import Definitions.hex_db.hex_23.Def_WeilConjectures_TraceFormula_MinimalModelRectification

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Minimal
open CategoryTheory AlgebraicGeometry Matrix
open WeilConjectures.TraceFormula
variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem WeilConjectures.TraceFormula.Minimal.minimalModelHyp : MinimalModelHyp ℓ := by sorry
