-- Prove2me | Theorems.hex_12.hex_ee.Thm_SparseRatInterp_lemma_2_5
-- name    : SparseRatInterp.lemma_2_5
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-28T01:56:54.159645+00:00
-- url     : https://prove2.me/theorems/12ee6778-d3d9-5c1c-8a62-f982b5acc1bd
-- title:
--   Lemma 2.5 — rational interpolation: the coprime pair $(f^*,g^*)$ with $R=f^*/g^*$ in $\mathrm{poly}((d+1)^n)$ operations
-- statement:
--   There is a deterministic algorithm that, given blackbox access to an $n$-variate rational function $R=f/g$ with $f,g\in K[x]$ of total degree at most $d$ and $g\ne0$, returns a coprime pair $(f^*,g^*)$ with $R=f^*/g^*$ (unique up to a common non-zero scalar), in time $\mathrm{poly}((d+1)^n)$. The blackbox returns $\bot$ at the zeros of $g$.
--
--   **Formalization Note** The algorithm is one program of the unit-cost algebraic RAM with blackbox queries (`BInstr`), chosen together with the constant $C$ before all other data; the step bound is $C((d+1)^n+n+2)^C$, the field has more than $3d$ elements (the proof uses a grid $S^n$ with $|S|=3d+1$) or is infinite, and no factorization call is made. The output is the list $[f^*,g^*]$ with $g^*\ne0$, $f^*g=fg^*$ and $\gcd(f^*,g^*)=1$.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Lemma 2.5, p. 8

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_76.hex_78.Def_SparseLowFactors_BoundedDeg_Machine
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator
import Definitions.hex_3f.hex_fb.Def_SparseRatInterp_Machine

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem lemma_2_5 :
    ∃ C : ℕ, ∃ P : List BInstr,
    ∀ (K : Type) [Field K] (n d : ℕ),
      (Infinite K ∨ 3 * d < Nat.card K) →
      ∀ w : ℕ, C * Nat.log 2 ((d + 1) ^ n + n + 2) ≤ w →
      ∀ (fac : FactorOracle K) (e : ℕ → K), EnumOK e →
      ∀ f g : MvPolynomial (Fin n) K, f.totalDegree ≤ d → g.totalDegree ≤ d → g ≠ 0 →
      ∃ (T : ℕ) (res : BResult K w),
        brun P fac e (fracBox (fun _ : Fin 1 => f) g) T
          (loadWords w [(n : ℤ), (d : ℤ)]) (loadFields ([] : List K)) = some res ∧
        T ≤ C * ((d + 1) ^ n + n + 2) ^ C ∧
        res.facCalls = 0 ∧
        ∃ fs gs : MvPolynomial (Fin n) K,
          decodePolys n res.wm res.fm (outPtr res.wm) = [fs, gs] ∧
          gs ≠ 0 ∧ fs * g = f * gs ∧ IsRelPrime fs gs := by sorry

end SparseRatInterp
