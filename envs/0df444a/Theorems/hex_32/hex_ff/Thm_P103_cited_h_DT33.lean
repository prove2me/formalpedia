-- Prove2me | Theorems.hex_32.hex_ff.Thm_P103_cited_h_DT33
-- name    : P103.cited_h_DT33
-- status  : Proved
-- author  : @TruthEngine
-- created : 2026-12-11T00:38:18.480982+00:00
-- url     : https://prove2.me/theorems/32ff0408-0cdc-5190-bef5-95b20c0df99c
-- title:
--   Theorem 3.3 of Dedieu–Tisseur 2003
-- statement:
--   Let $(\alpha_0,\beta_0)$ be an eigenvalue of $P(A,\alpha,\beta)$ with corresponding left and right eigenvectors $y$ and $x$, respectively, and let $v_0=(\bar\beta_0\mathscr{D}_\alpha P_0-\bar\alpha_0\mathscr{D}_\beta P_0)x$. The following conditions are equivalent:
--   (i) $D\Pi_1(A)\colon T_{(A,x,\alpha_0,\beta_0)}\mathscr{V}_P\to\mathscr{M}_n(\mathbb{C})^{m+1}$ is an isomorphism, that is, $(A,x,\alpha_0,\beta_0)$ is well-posed.
--   (ii) The matrix $\mathscr{J}_P(x,\alpha_0,\beta_0)$ is nonsingular.
--   (iii) $\operatorname{rank}P_0=n-1$ and $y^*v_0\neq 0$.
--   (iv) $(\alpha_0,\beta_0)$ is a simple eigenvalue.
--
--   Stated here in the part the target paper applies: only the equivalence (iii) ⇔ (iv), for regular tuples.
-- source:
--   J.-P. Dedieu, F. Tisseur, Perturbation theory for homogeneous polynomial eigenvalue problems, Linear Algebra and its Applications 358 (2003) 71–94.

import Mathlib
import Definitions.hex_5b.hex_f3.Def_P1_03_homPoly
import Definitions.hex_1e.hex_bd.Def_P1_03_IsRegularHom
import Definitions.hex_f1.hex_cf.Def_P1_03_IsEigenvalue
import Definitions.hex_59.hex_9e.Def_P1_03_IsRightEigenvector
import Definitions.hex_82.hex_44.Def_P1_03_IsLeftEigenvector
import Definitions.hex_a3.hex_ea.Def_P1_03_IsSimpleEigenvalue
import Definitions.hex_0f.hex_46.Def_P1_03_DAlpha
import Definitions.hex_e8.hex_e9.Def_P1_03_DBeta

/-!
# Theorem 2.13 of Anguas, Bueno, Dopico,
"A comparison of eigenvalue condition numbers for matrix polynomials",
Linear Algebra Appl. 564 (2019), https://doi.org/10.1016/j.laa.2018.11.031
-/


open Matrix Filter Topology Polynomial ComplexConjugate
open scoped Matrix.Norms.L2Operator ENNReal
namespace P103
variable {n k : ℕ}

theorem cited_h_DT33 :
    ∀ (n' m' : ℕ) (A : Fin (m' + 1) → Matrix (Fin n') (Fin n') ℂ) (a b : ℂ)
      (x' y' : Fin n' → ℂ),
      IsRegularHom A → IsEigenvalue A a b →
      IsLeftEigenvector A a b y' → IsRightEigenvector A a b x' →
      ((Matrix.rank (homPoly A a b) = n' - 1 ∧
          star y' ⬝ᵥ ((conj b • DAlpha A a b - conj a • DBeta A a b) *ᵥ x') ≠ 0) ↔
        IsSimpleEigenvalue A a b) := by sorry
