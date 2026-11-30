-- Prove2me | Theorems.hex_07.hex_e7.Thm_SparseRatInterp_lemma_5_7
-- name    : SparseRatInterp.lemma_5_7
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-29T20:21:54.826899+00:00
-- url     : https://prove2.me/theorems/07e74313-6306-5f5f-83b7-beed09ab3abf
-- title:
--   Lemma 5.7 — the multiplicity $v_\varphi(f)$ of a sparse irreducible in a product of sparse irreducibles with $\mathrm{poly}(n,d,s^d,\ell)$ field operations
-- statement:
--   There is a deterministic algorithm which, given an explicit irreducible polynomial $\varphi\in\mathcal P(n,s,d)$ and blackbox access to $f=\prod_{r=1}^{\ell}h_r$, where all the $h_r$ are irreducible polynomials in $\mathcal P(n,s,d)$, computes $v_\varphi(f)$ (the largest $k$ with $\varphi^k\mid f$) using $\mathrm{poly}(n,d,s^d,\ell)$ field operations, in arbitrary characteristic.
--
--   **Formalization Note** The algorithm is one program of the unit-cost algebraic RAM with blackbox queries (`BInstr`), chosen together with the constant $C$ before all other data; the input is $n,s,d,\ell$ and the list of terms of $\varphi$; $v_\varphi(f)$ is returned in word cell $0$. The step bound is $C(n+d+s^d+\ell+2)^C$, the field is infinite or larger than this bound, and no factorization call is made.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Lemma 5.7, p. 19

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_76.hex_78.Def_SparseLowFactors_BoundedDeg_Machine
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator
import Definitions.hex_3f.hex_fb.Def_SparseRatInterp_Machine

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem lemma_5_7 :
    ∃ C : ℕ, ∃ P : List BInstr,
    ∀ (K : Type) [Field K] (n s d ℓ : ℕ),
      (Infinite K ∨ C * (n + d + s ^ d + ℓ + 2) ^ C < Nat.card K) →
      ∀ w : ℕ, C * Nat.log 2 (n + d + s ^ d + ℓ + 2) ≤ w →
      ∀ (fac : FactorOracle K) (e : ℕ → K), EnumOK e →
      ∀ h : Fin ℓ → MvPolynomial (Fin n) K, (∀ r, Irreducible (h r) ∧ InP s d (h r)) →
      ∀ φ : MvPolynomial (Fin n) K, Irreducible φ → InP s d φ →
      ∀ tφ : List (K × (Fin n → ℕ)), IsSparseRep φ tφ →
      ∃ (T : ℕ) (res : BResult K w),
        brun P fac e (polyBox fun _ : Fin 1 => ∏ r, h r) T
          (loadWords w (sparseWords [(n : ℤ), (s : ℤ), (d : ℤ), (ℓ : ℤ)] tφ))
          (loadFields (sparseFields tφ : List K)) = some res ∧
        T ≤ C * (n + d + s ^ d + ℓ + 2) ^ C ∧
        res.facCalls = 0 ∧
        φ ^ (res.wm 0).toNat ∣ ∏ r, h r ∧
        ¬ φ ^ ((res.wm 0).toNat + 1) ∣ ∏ r, h r := by sorry

end SparseRatInterp
