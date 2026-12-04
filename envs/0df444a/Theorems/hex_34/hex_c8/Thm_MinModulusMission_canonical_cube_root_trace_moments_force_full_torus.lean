-- Prove2me | Theorems.hex_34.hex_c8.Thm_MinModulusMission_canonical_cube_root_trace_moments_force_full_torus
-- name    : MinModulusMission.canonical_cube_root_trace_moments_force_full_torus
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-22T22:51:22.248188+00:00
-- url     : https://prove2.me/theorems/34c84400-a163-4693-9d2e-bd9087a1c8ef
-- title:
--   Canonical cube-root trace moments force the full Frobenius-stable torus
-- statement:
--   Let K have characteristic two and contain the third roots of unity, indexed by a nontrivial additive character ψ:Z/3Z→K. Let S be a subset of (Z/3Z)^m closed under negation; this is coordinatewise squaring stability of the normalized torus points (1,ψ(x_1),...,ψ(x_m)). Suppose canonical reciprocal-product weights extract the squarefree coefficient in homogeneous degree m+1, equivalently
--   $$\sum_{x\in S}\frac{\prod_i\psi(x_i)^{a_i}}{\prod_i\psi(x_i)}=\mathbf1_{a=(1,\ldots,1)}\quad\text{whenever }a_i\ge0,\ \sum_i a_i\le m+1.$$
--   Then S is the entire cube-root torus, so |S|=3^m. In particular the previously constructed 2^n-2 point models with unit weights do not meet this canonical-weight condition. This result is restricted to cube roots of unity; it is not a bound for arbitrary finite fields, roots of other orders, or the full min-modulus mission.

import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open Finset
open scoped Classical CharTwo

theorem MinModulusMission.canonical_cube_root_trace_moments_force_full_torus {K : Type*} [Field K] [CharP K 2]
    (ψ : AddChar (ZMod 3) K) (hψ : ψ ≠ 1)
    (m : ℕ) (S : Finset (Fin m → ZMod 3)) (hinv : ∀ x, x∈S ↔ -x∈S)
    (hm : ∀ a : Fin m → ℕ, (∑ i, a i) ≤ m+1 →
      (∑ x ∈ S, (∏ i, ψ (x i)^(a i))/(∏ i, ψ (x i)))=
        if ∀ i, a i=1 then 1 else 0) : S=Finset.univ ∧ S.card=3^m := by sorry
