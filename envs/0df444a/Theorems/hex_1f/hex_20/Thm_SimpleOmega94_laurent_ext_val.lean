-- Prove2me | Theorems.hex_1f.hex_20.Thm_SimpleOmega94_laurent_ext_val
-- name    : SimpleOmega94.laurent_ext_val
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T13:35:02.098543+00:00
-- url     : https://prove2.me/theorems/1f207f65-2a05-5e7b-8145-9e95db338044
-- title:
--   Transcendental price extension, t-adic valuation, and Sym(U) action (Lemma 4.2(1) helper)
-- statement:
--   Let $F$ be an infinite field, let $\mathcal{U}$ be an infinite set of indeterminates, put $E := \operatorname{Frac}(F[\mathcal{U}])$, $R := E[t^{\mathbb{Q}}]$, and $K := \operatorname{Frac}(R)$, and let $H$ be a positive-scale price of scale $D > 0$ on $d \ge 2$ sites over $F$.
--
--   Prove that there exist:
--   1. A scale-$D$ price $H_E$ on $E$ agreeing with $H$ on all nonzero $F$-tensors and satisfying $H_E(A) = \sup_{a : \mathcal{U} \to F} H(A(a))$ on all nonzero polynomial coordinate tensors over $F[\mathcal{U}]$;
--   2. The $t$-adic valuation $\nu : K \to \mathbb{Q} \cup \{\infty\}$ extending the minimum support exponent on $R = E[t^{\mathbb{Q}}]$, obeying $\nu(xy) = \nu(x) + \nu(y)$, $\nu(x + y) \ge \min(\nu(x), \nu(y))$, $\nu(t^q) = q$, and $\nu(E^\times) = 0$;
--   3. Compatible $\operatorname{Sym}(\mathcal{U})$-actions $\sigma_E, \sigma_R, \sigma_K$ on $E, R, K$ fixing $F$ and $t^{\mathbb{Q}}$, permuting indeterminates $u \mapsto \pi(u)$, preserving $H_E$ and $\nu$, and having finite variable support on every element of $K$.

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Rat.Defs
import Mathlib.Order.WithBot

set_option autoImplicit false

open BigOperators

namespace SimpleOmega94

/-- **Field extension price `H_E`, `t`-adic valuation `ν`, and `Sym(U_idx)` action (helper for Lemma 4.2(1)):**
Given an infinite field `F`, a variable index type `U_idx`, and a positive-scale price `H` of scale `D`
on `d ≥ 2` sites over `F`, with `E := Frac(F[U_idx])`, `R := E[t^ℚ]`, and `K := Frac(R)`, there exist:
1. a scale-`D` price `H_E` on `E` agreeing with `H` on `F`-tensors, obeying the Zariski supremum
   formula on polynomial tensors, and invariant under `σ_E`;
2. the `t`-adic valuation `ν : K → WithTop ℚ` extending `a ↦ a.coeff.support.min` on `R`;
3. compatible `Sym(U_idx)` actions `σ_E`, `σ_R`, `σ_K` on `E`, `R`, `K` fixing `F` and `t^ℚ`,
   permuting indeterminates `varU`, preserving `ν`, and having finite variable support on `K`. -/
theorem laurent_ext_val :
    ∀ (F : Type) [Field F] [Infinite F] (U_idx : Type)
      {d : ℕ} (hd : 1 < d) (H : ScalePrice F d hd),
      let E := FractionRing (MvPolynomial U_idx F)
      let R := AddMonoidAlgebra E ℚ
      let K := FractionRing R
      let D : ℝ := H.scale
      let tPow (q : ℚ) : K := algebraMap R K (AddMonoidAlgebra.single q (1 : E))
      let varU (u : U_idx) : K :=
        algebraMap E K (algebraMap (MvPolynomial U_idx F) E (MvPolynomial.X u))
      ∃ (H_E : ScalePrice E d hd)
        (ν : K → WithTop ℚ)
        (σ_E : Equiv.Perm U_idx → (E ≃+* E))
        (σ_R : Equiv.Perm U_idx → (R ≃+* R))
        (σ_K : Equiv.Perm U_idx → (K ≃+* K)),
        -- (1) Extended price `H_E` on `E`
        (H_E.scale = D ∧
          (∀ (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → F),
            (∃ idx, c idx ≠ 0) →
            Price.eval (some H_E) (coordTensor E n (fun idx => algebraMap F E (c idx))) =
              Price.eval (some H) (coordTensor F n c)) ∧
          (∀ (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → MvPolynomial U_idx F),
            (∃ idx, c idx ≠ 0) →
            Price.eval (some H_E)
              (coordTensor E n (fun idx => algebraMap (MvPolynomial U_idx F) E (c idx))) =
              sSup { r : ℝ | ∃ a : U_idx → F,
                (∃ idx, MvPolynomial.eval a (c idx) ≠ 0) ∧
                r = Price.eval (some H)
                      (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))) }) ∧
          (∀ (π : Equiv.Perm U_idx) (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → E),
            H_E.point (MME.TensorQ.toQ (coordTensor E n (fun idx => σ_E π (c idx)))) =
              H_E.point (MME.TensorQ.toQ (coordTensor E n c)))) ∧
        -- (2) Valuation `ν` on `K`
        (ν 0 = ⊤ ∧
          (∀ x : K, ν x = ⊤ ↔ x = 0) ∧
          (∀ a : R, ν (algebraMap R K a) = a.coeff.support.min) ∧
          (∀ x y : K, ν (x * y) = ν x + ν y) ∧
          (∀ x y : K, min (ν x) (ν y) ≤ ν (x + y)) ∧
          (∀ x : K, ν (-x) = ν x) ∧
          (∀ q : ℚ, ν (tPow q) = ↑q) ∧
          (∀ e : E, e ≠ 0 → ν (algebraMap E K e) = 0) ∧
          (∀ u : U_idx, ν (varU u) = 0)) ∧
        -- (3) Compatible `Sym(U_idx)` actions `σ_E`, `σ_R`, `σ_K`
        ((∀ π : Equiv.Perm U_idx, ∀ a : F, σ_K π (algebraMap F K a) = algebraMap F K a) ∧
          (∀ π : Equiv.Perm U_idx, ∀ q : ℚ, σ_K π (tPow q) = tPow q) ∧
          (∀ π : Equiv.Perm U_idx, ∀ u : U_idx, σ_K π (varU u) = varU (π u)) ∧
          (∀ π : Equiv.Perm U_idx, ∀ x : K, ν (σ_K π x) = ν x) ∧
          (σ_K 1 = RingEquiv.refl K) ∧
          (∀ π₁ π₂ : Equiv.Perm U_idx, ∀ x : K, σ_K (π₁ * π₂) x = σ_K π₁ (σ_K π₂ x)) ∧
          (∀ x : K, ∃ S : Finset U_idx,
            ∀ π : Equiv.Perm U_idx, (∀ v ∈ S, π v = v) → σ_K π x = x) ∧
          (∀ π : Equiv.Perm U_idx, ∀ r : R, σ_K π (algebraMap R K r) = algebraMap R K (σ_R π r)) ∧
          (∀ π : Equiv.Perm U_idx, ∀ r : R, ∀ q : ℚ, (σ_R π r).coeff q = σ_E π (r.coeff q))) := by
  sorry

end SimpleOmega94
