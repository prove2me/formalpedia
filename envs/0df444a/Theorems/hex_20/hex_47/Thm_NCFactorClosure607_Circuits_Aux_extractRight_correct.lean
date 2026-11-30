-- Prove2me | Theorems.hex_20.hex_47.Thm_NCFactorClosure607_Circuits_Aux_extractRight_correct
-- name    : NCFactorClosure607.Circuits.Aux.extractRight_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:57:28.714465+00:00
-- url     : https://prove2.me/theorems/20475760-02c1-4526-b113-44a578f97cc4
-- title:
--   Matrix-substitution circuit: correctness, size, degree
-- statement:
--   Circuit part of Lemma 4.1. There is an absolute constant $K$ such that for every field $F$, every variable set $X$, every well-formed noncommutative circuit $C$ (gates read only earlier gates) and all cofactor data $(v,c,(d_\ell))$ with $b=|v|$:
--
--   1. If $b\ge1$, the matrix-substitution circuit $C' = \mathrm{extractRight}(C,\text{data})$ (replace a constant $a$ by $aI_{b+2}$, a variable $x$ by $M_x$, addition and multiplication by matrix addition and ordered matrix multiplication written out entrywise with shared entries, then multiply the $(*,b)$ entry by $c^{-1}$) is well-formed and
--   $$C'\text{ computes } c^{-1}\,\big[C\big((M_x)_{x\in X}\big)\big]_{*,b},\qquad \mathrm{size}(C')\le K\,\mathrm{size}(C)\,b^3,\qquad \mathrm{synDeg}(C')\le\mathrm{synDeg}(C).$$
--   2. If $b=0$, then $C'$ is $C$ followed by the constant $c^{-1}$ and one multiplication: it is well-formed, computes $c^{-1}\cdot C$, has size $\mathrm{size}(C)+2$ and syntactic degree at most that of $C$.
--
--   This is the size and degree analysis of Lemma 4.1 (p.9–10): addition costs $O(b^2)$ and multiplication $O(b^3)$ gates per original gate.
-- source:
--   V. Arvind, P. S. Joglekar, Factor Closure in Noncommutative Algebraic Complexity, STOC 2027 submission #607, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/607.pdf, Lemma 4.1 proof, p.9-10

import Mathlib
import Definitions.hex_77.hex_b2.Def_NCFactorClosure607_Circuits_Extraction

universe u v

namespace NCFactorClosure607.Circuits.Aux

theorem extractRight_correct :
    (∃ K : ℕ, ∀ (F : Type u) [Field F] (X : Type v) (C : Circuit F X)
        (data : CofactorData F X),
        C.WellFormed → 1 ≤ data.b →
          (extractRight C data).WellFormed ∧
          (extractRight C data).eval =
            algebraMap F (FreeAlgebra F X) data.c⁻¹ *
              data.substMatrix C.eval none (some (Fin.last data.b)) ∧
          (extractRight C data).size ≤ K * C.size * data.b ^ 3 ∧
          (extractRight C data).synDeg ≤ C.synDeg) ∧
    (∀ (F : Type u) [Field F] (X : Type v) (C : Circuit F X) (data : CofactorData F X),
        C.WellFormed → data.b = 0 →
          (extractRight C data).WellFormed ∧
          (extractRight C data).eval = algebraMap F (FreeAlgebra F X) data.c⁻¹ * C.eval ∧
          (extractRight C data).size = C.size + 2 ∧
          (extractRight C data).synDeg ≤ C.synDeg) := by sorry

end NCFactorClosure607.Circuits.Aux
