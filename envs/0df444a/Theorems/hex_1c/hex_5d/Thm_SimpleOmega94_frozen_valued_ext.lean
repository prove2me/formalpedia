-- Prove2me | Theorems.hex_1c.hex_5d.Thm_SimpleOmega94_frozen_valued_ext
-- name    : SimpleOmega94.frozen_valued_ext
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T18:54:56.277225+00:00
-- url     : https://prove2.me/theorems/1c5d3974-3782-5757-a1ee-71034ee31522
-- title:
--   Valued-Price Extension, Convex-Combination Domination, and Amalgamation
-- statement:
--   Let $K$ be a field equipped with a $\mathbb{Q}$-valued valuation $\nu : K \to \mathbb{Q} \cup \{\infty\}$ whose value group is all of $\mathbb{Q}$ (admitting elements $t^q$ of valuation $q$ for every $q \in \mathbb{Q}$) and valuation ring $\mathcal{O} = \{x \in K : \nu(x) \ge 0\}$. Fix a positive scale $D > 0$ and site count $d \ge 1$. A *valued price* of scale $D$ on $d$-site coordinate tensors over $K$ is a real-valued functional $p$ that is monotone under $\mathcal{O}$-linear restrictions, additive under Kronecker products, log-sum-exp additive under direct sums ($p(A \oplus B) = D \log(\exp(p(A)/D) + \exp(p(B)/D))$), normalized on diagonal tensors by $p(\langle r \rangle) = D \log r$, and shifted by $-\nu(a)$ upon scaling a nonzero tensor by $a \in K^\times$.
--
--   For every scale-$D$ valued price $p$ on $d$ sites:
--
--   1. **Attainment of $\beta_{\mathrm{val}}$:** For every $m \in \mathbb{N}$ and every nonzero $(d + m)$-site coordinate tensor $C$, there exists a valued-price extension $q$ of $p$ to $d + m$ sites attaining the regularized $\mathcal{O}$-closing supremum
--      $$
--      q(C) \;=\; \beta_{\mathrm{val}}(p; C) \;:=\; \sup_{n \ge 1,\,\xi \in \mathcal{O}} \frac{p\bigl(\mathrm{close}(C^{\otimes n}, \xi)\bigr)}{n}.
--      $$
--   2. **Nonnegative-combination domination:** For every $m, k \in \mathbb{N}$, nonnegative weights $w_0, \dots, w_{k-1} \ge 0$, and scale-$D$ valued prices $q_0, \dots, q_{k-1}$ on $d + m$ sites satisfying $p(X) \le \sum_e w_e q_e(X)$ on all padded nonzero $d$-site tensors $X$, there exists a valued-price extension $q$ of $p$ to $d + m$ sites satisfying $q(T) \le \sum_e w_e q_e(T)$ for all nonzero $(d + m)$-site tensors $T$.
--   3. **Amalgamation:** Given valued-price extensions $q_1$ (on $d + a$ sites) and $q_2$ (on $d + b$ sites) of $p$, there exists a valued-price extension $q$ of $q_1$ to $d + a + b$ sites satisfying $q(\mathrm{padMid}(X)) \le q_2(X)$ for every nonzero $(d + b)$-site tensor $X$.
--
--   This theorem provides the valued-field counterpart of Proposition 3.1 (`price_extension_amalgamation`) needed to construct simultaneous pinning minimizers in Lemma 4.2(2) of the $\omega \ge 9/4$ proof.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Order.WithBot
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false

open BigOperators

namespace SimpleOmega94

/-- **Valued-price extension, convex-combination domination, and amalgamation (helper for Lemma 4.2(2)):**
Over any field `K` equipped with a `ℚ`-valued valuation `ν : K → WithTop ℚ` admitting elements
`tPow q` of every valuation `q : ℚ`, for every positive scale `D > 0`, site count `d ≥ 1`, and
valued price `p` on `d`-site coordinate tensors over `K`:
1. *Attainment of `betaVal`:* For every `m : ℕ` and nonzero `(d + m)`-site coordinate tensor
   `(dims, c)`, there exists a valued-price extension `q` of `p` to `d + m` sites attaining
   `q dims c = betaVal p dims c`.
2. *Convex / nonnegative combination:* For every `m, k : ℕ`, nonnegative weights `w : Fin k → ℝ`,
   and valued prices `q_e` on `d + m` sites with `p ≤ ∑ e, w e * q_e` on `d`-site tensors padded
   on the right, there exists a valued-price extension `q` of `p` to `d + m` sites dominated by
   `∑ e, w e * q_e` on all nonzero `(d + m)`-site tensors.
3. *Amalgamation:* Given valued-price extensions `q₁` (on `d + a` sites) and `q₂` (on `d + b` sites)
   of `p`, there exists a valued-price extension `q` of `q₁` to `d + a + b` sites satisfying
   `q (padMid X) ≤ q₂ X` on all nonzero `(d + b)`-site tensors `X`. -/
theorem frozen_valued_ext :
    ∀ (K : Type) [Field K]
      (ν : K → WithTop ℚ)
      (_hν_zero : ν 0 = ⊤)
      (_hν_eq_top : ∀ x : K, ν x = ⊤ ↔ x = 0)
      (_hν_mul : ∀ x y : K, ν (x * y) = ν x + ν y)
      (_hν_add : ∀ x y : K, min (ν x) (ν y) ≤ ν (x + y))
      (_hν_neg : ∀ x : K, ν (-x) = ν x)
      (tPow : ℚ → K)
      (_hν_tPow : ∀ q : ℚ, ν (tPow q) = ↑q)
      (D : ℝ) (_hD : 0 < D) {d : ℕ} (_hd : 0 < d),
      let O : Set K := { x : K | (0 : WithTop ℚ) ≤ ν x }
      let kronCoord {k : ℕ} {n₁ n₂ : Fin k → ℕ}
          (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K) :
          (∀ s, Fin (n₁ s * n₂ s)) → K :=
        fun idx =>
          c₁ (fun s => (finProdFinEquiv.symm (idx s)).1) *
          c₂ (fun s => (finProdFinEquiv.symm (idx s)).2)
      let kronPowCoord {k : ℕ} {dims : Fin k → ℕ}
          (c : (∀ s, Fin (dims s)) → K) : ∀ m : ℕ, (∀ s, Fin (dims s ^ m)) → K :=
        Nat.rec (motive := fun m => (∀ s, Fin (dims s ^ m)) → K)
          (fun _ => 1) (fun _ ih => kronCoord ih c)
      let addCoord {k : ℕ} {n₁ n₂ : Fin k → ℕ}
          (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K) :
          (∀ s, Fin (n₁ s + n₂ s)) → K :=
        fun idx =>
          if h1 : ∀ s, (idx s).1 < n₁ s then
            c₁ (fun s => ⟨(idx s).1, h1 s⟩)
          else if h2 : ∀ s, n₁ s ≤ (idx s).1 then
            c₂ (fun s => ⟨(idx s).1 - n₁ s, Nat.sub_lt_left_of_lt_add (h2 s) (idx s).2⟩)
          else 0
      let diagCoord {k : ℕ} (q : ℕ) : (∀ _ : Fin k, Fin q) → K :=
        fun idx => if ∀ s t : Fin k, idx s = idx t then 1 else 0
      let closeCoord {d' m : ℕ} {dims : Fin (d' + m) → ℕ}
          (c : (∀ s : Fin (d' + m), Fin (dims s)) → K)
          (ξ : ∀ r : Fin m, Fin (dims (Fin.natAdd d' r)) → K) :
          (∀ i : Fin d', Fin (dims (Fin.castAdd m i))) → K :=
        fun idx_d =>
          ∑ idx_m : (∀ r : Fin m, Fin (dims (Fin.natAdd d' r))),
            c (Fin.addCases (motive := fun s => Fin (dims s)) idx_d idx_m) *
            ∏ r : Fin m, ξ r (idx_m r)
      let IsValPrice {k : ℕ} (q : ∀ (n : Fin k → ℕ), ((∀ s : Fin k, Fin (n s)) → K) → ℝ) : Prop :=
        (∀ (n₁ n₂ : Fin k → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
          (∃ idx, c₁ idx ≠ 0) →
          (∃ M : ∀ s : Fin k, Fin (n₁ s) → Fin (n₂ s) → K,
            (∀ s i j, M s i j ∈ O) ∧
            ∀ idx₁, c₁ idx₁ = ∑ idx₂, c₂ idx₂ * ∏ s, M s (idx₁ s) (idx₂ s)) →
          q n₁ c₁ ≤ q n₂ c₂) ∧
        (∀ (n₁ n₂ : Fin k → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
          (∃ idx, c₁ idx ≠ 0) → (∃ idx, c₂ idx ≠ 0) →
          q (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂) = q n₁ c₁ + q n₂ c₂) ∧
        (∀ (n₁ n₂ : Fin k → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
          (∃ idx, c₁ idx ≠ 0) → (∃ idx, c₂ idx ≠ 0) →
          q (fun s => n₁ s + n₂ s) (addCoord c₁ c₂) =
            D * Real.log (Real.exp (q n₁ c₁ / D) + Real.exp (q n₂ c₂ / D))) ∧
        (∀ r : ℕ, 0 < r → q (fun _ => r) (diagCoord r) = D * Real.log (r : ℝ)) ∧
        (∀ (a : K) (r : ℚ), ν a = ↑r →
          ∀ (n : Fin k → ℕ) (c : (∀ s, Fin (n s)) → K), (∃ idx, c idx ≠ 0) →
          q n (fun idx => a * c idx) = q n c - (r : ℝ))
      let padRightDims {d' m : ℕ} (n : Fin d' → ℕ) : Fin (d' + m) → ℕ :=
        Fin.addCases n (fun _ => 1)
      let padRightEntry {d' m : ℕ} {n : Fin d' → ℕ} (c : (∀ s : Fin d', Fin (n s)) → K) :
          (∀ s : Fin (d' + m), Fin (padRightDims n s)) → K :=
        fun idx => c (fun i => Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd m i)))
      let ExtendsVal {d' m : ℕ}
          (p : ∀ (n : Fin d' → ℕ), ((∀ s : Fin d', Fin (n s)) → K) → ℝ)
          (q : ∀ (n : Fin (d' + m) → ℕ), ((∀ s : Fin (d' + m), Fin (n s)) → K) → ℝ) : Prop :=
        ∀ (n : Fin d' → ℕ) (c : (∀ s : Fin d', Fin (n s)) → K),
          (∃ idx, c idx ≠ 0) → q (padRightDims n) (padRightEntry c) = p n c
      let padMidDims {d' a b : ℕ} (n : Fin (d' + b) → ℕ) : Fin (d' + a + b) → ℕ :=
        Fin.addCases (Fin.addCases (fun i => n (Fin.castAdd b i)) (fun _ => 1))
          (fun j => n (Fin.natAdd d' j))
      let padMidEntry {d' a b : ℕ} {n : Fin (d' + b) → ℕ} (c : (∀ s : Fin (d' + b), Fin (n s)) → K) :
          (∀ s : Fin (d' + a + b), Fin (padMidDims (a := a) n s)) → K :=
        fun idx =>
          c (Fin.addCases (motive := fun s => Fin (n s))
            (fun i => Fin.cast ((Fin.addCases_left (Fin.castAdd a i)).trans (Fin.addCases_left i))
              (idx (Fin.castAdd b (Fin.castAdd a i))))
            (fun j => Fin.cast (Fin.addCases_right j) (idx (Fin.natAdd (d' + a) j))))
      let betaVal {d' m : ℕ}
          (p : ∀ (n : Fin d' → ℕ), ((∀ s : Fin d', Fin (n s)) → K) → ℝ)
          (dims : Fin (d' + m) → ℕ) (c : (∀ s : Fin (d' + m), Fin (dims s)) → K) : ℝ :=
        sSup { r : ℝ | ∃ (n_pow : ℕ) (_ : 0 < n_pow)
          (ξ : ∀ j : Fin m, Fin (dims (Fin.natAdd d' j) ^ n_pow) → K),
          (∀ j i, ξ j i ∈ O) ∧
          (∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ≠ 0) ∧
          r = p (fun i => dims (Fin.castAdd m i) ^ n_pow)
                (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) }
      ∀ (p : ∀ (n : Fin d → ℕ), ((∀ s : Fin d, Fin (n s)) → K) → ℝ),
        IsValPrice p →
        -- (1) Attainment of `betaVal`
        (∀ (m : ℕ) (dims : Fin (d + m) → ℕ) (c : (∀ s, Fin (dims s)) → K),
          (∃ idx, c idx ≠ 0) →
          ∃ q : ∀ (n : Fin (d + m) → ℕ), ((∀ s : Fin (d + m), Fin (n s)) → K) → ℝ,
            IsValPrice q ∧ ExtendsVal p q ∧ q dims c = betaVal p dims c) ∧
        -- (2) Nonnegative combination domination
        (∀ (m k : ℕ) (w : Fin k → ℝ)
            (q_e : Fin k → ∀ (n : Fin (d + m) → ℕ), ((∀ s : Fin (d + m), Fin (n s)) → K) → ℝ),
          (∀ e : Fin k, 0 ≤ w e) →
          (∀ e : Fin k, IsValPrice (q_e e)) →
          (∀ (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → K), (∃ idx, c idx ≠ 0) →
            p n c ≤ ∑ e : Fin k, w e * q_e e (padRightDims n) (padRightEntry c)) →
          ∃ q : ∀ (n : Fin (d + m) → ℕ), ((∀ s : Fin (d + m), Fin (n s)) → K) → ℝ,
            IsValPrice q ∧ ExtendsVal p q ∧
            ∀ (n : Fin (d + m) → ℕ) (c : (∀ s, Fin (n s)) → K), (∃ idx, c idx ≠ 0) →
              q n c ≤ ∑ e : Fin k, w e * q_e e n c) ∧
        -- (3) Amalgamation
        (∀ (a b : ℕ)
            (q₁ : ∀ (n : Fin (d + a) → ℕ), ((∀ s : Fin (d + a), Fin (n s)) → K) → ℝ)
            (q₂ : ∀ (n : Fin (d + b) → ℕ), ((∀ s : Fin (d + b), Fin (n s)) → K) → ℝ),
          IsValPrice q₁ → IsValPrice q₂ → ExtendsVal p q₁ → ExtendsVal p q₂ →
          ∃ q : ∀ (n : Fin (d + a + b) → ℕ), ((∀ s : Fin (d + a + b), Fin (n s)) → K) → ℝ,
            IsValPrice q ∧ ExtendsVal q₁ q ∧
            ∀ (n : Fin (d + b) → ℕ) (c : (∀ s, Fin (n s)) → K), (∃ idx, c idx ≠ 0) →
              q (padMidDims (a := a) n) (padMidEntry (a := a) c) ≤ q₂ n c) := by
  sorry

end SimpleOmega94
