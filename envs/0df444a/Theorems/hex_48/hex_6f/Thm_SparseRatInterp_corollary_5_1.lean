-- Prove2me | Theorems.hex_48.hex_6f.Thm_SparseRatInterp_corollary_5_1
-- name    : SparseRatInterp.corollary_5_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-29T03:05:37.511133+00:00
-- url     : https://prove2.me/theorems/486f0c7c-f43b-577d-bd77-97aebc7eafaf
-- title:
--   Corollary 5.1 — the multiplicity of each $x_i$ in a product of $\ell$ polynomials of $\mathcal P_{\mathrm{Factors}}(n,s,d)$, in time $\mathrm{poly}(n,d,s,\ell)$
-- statement:
--   There is a deterministic $\mathrm{poly}(n,d,s,\ell)$-time algorithm that, given blackbox access to a product $f$ of $\ell$ polynomials in $\mathcal P_{\mathrm{Factors}}(n,s,d)$, computes the multiplicity of each $x_i$ as a factor of $f$.
--
--   **Formalization Note** The algorithm is one program of the unit-cost algebraic RAM with blackbox queries (`BInstr`), chosen together with the constant $C$ before all other data; the inputs are $n,s,d,\ell$; the multiplicity $k_i$ of $x_i$ ($x_i^{k_i}\mid f$, $x_i^{k_i+1}\nmid f$) is stored in word cell $a+i-1$, where $a$ is the content of word cell $0$. The step bound is $C(n+d+s+\ell+2)^C$, the field is infinite or larger than this bound, and no factorization call is made. The second sentence of the corollary (blackbox access to $f/M$) is the separate statement `corollary_5_1_access`.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Corollary 5.1, p. 17 ([CS26b, Corollary 3.8])

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_76.hex_78.Def_SparseLowFactors_BoundedDeg_Machine
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator
import Definitions.hex_3f.hex_fb.Def_SparseRatInterp_Machine

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem corollary_5_1 :
    ∃ C : ℕ, ∃ P : List BInstr,
    ∀ (K : Type) [Field K] (n s d ℓ : ℕ),
      (Infinite K ∨ C * (n + d + s + ℓ + 2) ^ C < Nat.card K) →
      ∀ w : ℕ, C * Nat.log 2 (n + d + s + ℓ + 2) ≤ w →
      ∀ (fac : FactorOracle K) (e : ℕ → K), EnumOK e →
      ∀ g : Fin ℓ → MvPolynomial (Fin n) K, (∀ r, InPF s d (g r)) →
      ∃ (T : ℕ) (res : BResult K w),
        brun P fac e (polyBox fun _ : Fin 1 => ∏ r, g r) T
          (loadWords w [(n : ℤ), (s : ℤ), (d : ℤ), (ℓ : ℤ)]) (loadFields ([] : List K)) =
            some res ∧
        T ≤ C * (n + d + s + ℓ + 2) ^ C ∧
        res.facCalls = 0 ∧
        ∀ i : Fin n,
          X i ^ (res.wm (outPtr res.wm + (i : ℕ))).toNat ∣ ∏ r, g r ∧
          ¬ X i ^ ((res.wm (outPtr res.wm + (i : ℕ))).toNat + 1) ∣ ∏ r, g r := by sorry

end SparseRatInterp
