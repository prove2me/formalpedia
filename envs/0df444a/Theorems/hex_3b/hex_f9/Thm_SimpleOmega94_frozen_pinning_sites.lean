-- Prove2me | Theorems.hex_3b.hex_f9.Thm_SimpleOmega94_frozen_pinning_sites
-- name    : SimpleOmega94.frozen_pinning_sites
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T18:59:19.014415+00:00
-- url     : https://prove2.me/theorems/3bf98498-8032-5141-96b0-5fed7756899e
-- title:
--   Equivariant Pinning Sites on Positive-Valuation Ideals (Lemma 4.2(2))
-- statement:
--   Let $F$ be an infinite field, $H : \mathrm{ScalePrice}\,F\,d$ ($d \ge 2$) a positive-scale price of scale $D = H.\mathrm{scale} > 0$, and let $(K, \iota, \nu, t^{\mathbb{Q}}, \mathrm{varU}, \sigma_K, p)$ be a valued extension of $F$ equipped with variables indexed by $\mathrm{Option}\,\mathbb{N}$, a $\mathrm{Sym}(\mathrm{Option}\,\mathbb{N})$-action $\sigma_K$, and a scale-$D$ valued price $p$ satisfying the Laurent-lift and star-inequality axioms of `laurent_lift_and_star`. Assume `hBusProp` (`busemann_convexity`) and `hPinCore` (`frozen_pinning_core`).
--
--   Let $J := \{z \in K_0 : \nu(z) > 0\}$ be the positive-valuation ideal of the subring $K_0 \subset K$ of elements depending only on finitely many variables $u_n = \mathrm{varU}(\mathrm{some}\,n)$. Given a nonzero polynomial coordinate-tensor family $U_{\mathrm{poly}}$ on $d + 1$ sites obeying the uniform lower-extension bound $\beta_H(U(c)) \le B$ and a parameter $M \ge 1$, there exists a complete geodesic spectral space $X_0 : \mathrm{SpectralSpace}\,F$ and a map of pinning sites $x : J \to X_0$ satisfying:
--
--   1. **Shift and $\mathrm{Sym}(\mathbb{N})$ invariance:** For every $w \in J$ and $\pi \in \mathrm{Sym}(\mathbb{N})$, shifting $z \mapsto z + w$ or permuting variables $z \mapsto \sigma_K(\pi)(z)$ preserves the induced $F$-price $(X_0.\mathrm{price}\,(x \circ z))$ on all nonzero $F$-tensors.
--   2. **$J$-star inequality:** Along every affine line $c \mapsto a_i + b_i c$ in $J$ with fresh variable $u \notin S_{\mathrm{var}}$ and $0 < r_\infty < \min_i \nu(b_i)$, the $F$-price evaluation obeys monotonicity on $\mathcal{O}_0$ and the harmonic star inequality
--      $$
--      \sum_{j=0}^{k-1} \frac{\mathrm{eval}(u) - \mathrm{eval}(c_j + t^{r_j} u)}{r_j} \;\le\; \frac{\mathrm{eval}(t^{-r_\infty} u) - \mathrm{eval}(u)}{r_\infty}.
--      $$
--   3. **Valuation continuity at $0$ and diameter bound:** $\mathrm{dist}(x_0, x_z) \to 0$ as $\nu(z) \to \infty$, and $\mathrm{dist}(x_{z_1}, x_{z_2}) \le D$ for all $z_1, z_2 \in J$.
--   4. **Collapse bound:** Whenever the pinning map $x : J \to X_0$ is constant ($x_z = x_0$ for all $z \in J$), the Kronecker products of specializations $U_{\mathrm{poly}}$ obey the frozen extension bound needed in Theorem 4.1 Step 3.
--
--   This theorem formalizes Lemma 4.2(2) of the $\omega \ge 9/4$ proof, constructing the equivariant pinning curve $z \mapsto x_z$ inside a `SpectralSpace F`.

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Order.WithBot
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false

open BigOperators

namespace SimpleOmega94

/-- **Lemma 4.2(2) (Pinning sites `x_z` on `J`):**
Given an infinite field `F`, a positive-scale price `H` on `d ≥ 2` sites, an abstract valued field
`(K, ι, ν, tPow, varU, σ_K, p)` obeying the Laurent-lift and star-inequality axioms from
`laurent_lift_and_star`, the convexity/embedding properties `hBusProp` from `busemann_convexity`,
and the pinning-core properties `hPinCore` from `frozen_pinning_core`, every nonzero polynomial
family `U_poly` on `d + 1` sites with uniform lower-extension bound `β_H(U(c)) ≤ B` and parameter
`M ≥ 1` admits a `SpectralSpace F` with pinning sites `x : J → X₀.carrier` satisfying shift
invariance, `Sym(ℕ)` invariance, the `J`-star inequality, valuation continuity at `0`, diameter
bound `≤ H.scale`, and the Step-3 Kronecker-product collapse bound whenever `x` is constant on `J`. -/
theorem frozen_pinning_sites :
    ∀ (F : Type) [Field F] [Infinite F]
      (K : Type) [Field K]
      (ι : F →+* K)
      {d : ℕ} (hd : 1 < d) (H : ScalePrice F d hd)
      (ν : K → WithTop ℚ)
      (tPow : ℚ → K)
      (varU : Option ℕ → K)
      (σ_K : Equiv.Perm (Option ℕ) → (K ≃+* K))
      (p : ∀ (n : Fin d → ℕ), ((∀ s : Fin d, Fin (n s)) → K) → ℝ),
      let D : ℝ := H.scale
      let uVar (n : ℕ) : K := varU (some n)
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
      let kronFoldCoord {k : ℕ} {n : Fin k → ℕ} :
          ∀ a : ℕ, (Fin a → ((∀ s, Fin (n s)) → K)) → ((∀ s, Fin (n s ^ a)) → K) :=
        Nat.rec (motive := fun a => (Fin a → ((∀ s, Fin (n s)) → K)) → ((∀ s, Fin (n s ^ a)) → K))
          (fun _ _ => 1)
          (fun _ ih f => kronCoord (ih (fun q => f q.castSucc)) (f (Fin.last _)))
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
      let padRightDims {d' m : ℕ} (n : Fin d' → ℕ) : Fin (d' + m) → ℕ :=
        Fin.addCases n (fun _ => 1)
      let padRightEntry {d' m : ℕ} {n : Fin d' → ℕ} (c : (∀ s : Fin d', Fin (n s)) → K) :
          (∀ s : Fin (d' + m), Fin (padRightDims n s)) → K :=
        fun idx => c (fun i => Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd m i)))
      let O : Set K := { x : K | (0 : WithTop ℚ) ≤ ν x }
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
      let ExtendsVal {d' m : ℕ}
          (p₀ : ∀ (n : Fin d' → ℕ), ((∀ s : Fin d', Fin (n s)) → K) → ℝ)
          (q : ∀ (n : Fin (d' + m) → ℕ), ((∀ s : Fin (d' + m), Fin (n s)) → K) → ℝ) : Prop :=
        ∀ (n : Fin d' → ℕ) (c : (∀ s : Fin d', Fin (n s)) → K),
          (∃ idx, c idx ≠ 0) → q (padRightDims n) (padRightEntry c) = p₀ n c
      let betaVal {d' m : ℕ}
          (p₀ : ∀ (n : Fin d' → ℕ), ((∀ s : Fin d', Fin (n s)) → K) → ℝ)
          (dims : Fin (d' + m) → ℕ) (c : (∀ s : Fin (d' + m), Fin (dims s)) → K) : ℝ :=
        sSup { r : ℝ | ∃ (n_pow : ℕ) (_ : 0 < n_pow)
          (ξ : ∀ j : Fin m, Fin (dims (Fin.natAdd d' j) ^ n_pow) → K),
          (∀ j i, ξ j i ∈ O) ∧
          (∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ≠ 0) ∧
          r = p₀ (fun i => dims (Fin.castAdd m i) ^ n_pow)
                (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) }
      let betaPF {m : ℕ} (dims : Fin (d + m) → ℕ)
          (c : (∀ s : Fin (d + m), Fin (dims s)) → K) : ℝ :=
        sSup { r : ℝ | ∃ (n_pow : ℕ) (_ : 0 < n_pow)
          (ξ₀ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → F),
          let ξ := fun j i => ι (ξ₀ j i)
          (∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ≠ 0) ∧
          r = p (fun i => dims (Fin.castAdd m i) ^ n_pow)
                (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) }
      let K0 : Set K :=
        { x | ∃ S : Finset ℕ, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S, π (some n) = some n) → σ_K π x = x }
      let O0 : Set K := { x | x ∈ K0 ∧ (0 : WithTop ℚ) ≤ ν x }
      let J : Set K := { x | x ∈ K0 ∧ (0 : WithTop ℚ) < ν x }
      -- Laurent lift properties from `laurent_lift_and_star`
      ∀ (_hν : ν 0 = ⊤ ∧
          (∀ x : K, ν x = ⊤ ↔ x = 0) ∧
          (∀ x y : K, ν (x * y) = ν x + ν y) ∧
          (∀ x y : K, min (ν x) (ν y) ≤ ν (x + y)) ∧
          (∀ x : K, ν (-x) = ν x) ∧
          (∀ q : ℚ, ν (tPow q) = ↑q) ∧
          (∀ a : F, (0 : WithTop ℚ) ≤ ν (ι a)) ∧
          (∀ u : Option ℕ, ν (varU u) = 0))
        (_hσ : (∀ π : Equiv.Perm (Option ℕ), ∀ a : F, σ_K π (ι a) = ι a) ∧
          (∀ π : Equiv.Perm (Option ℕ), ∀ q : ℚ, σ_K π (tPow q) = tPow q) ∧
          (∀ π : Equiv.Perm (Option ℕ), ∀ u : Option ℕ, σ_K π (varU u) = varU (π u)) ∧
          (∀ π : Equiv.Perm (Option ℕ), ∀ x : K, ν (σ_K π x) = ν x) ∧
          (σ_K 1 = RingEquiv.refl K) ∧
          (∀ π₁ π₂ : Equiv.Perm (Option ℕ), ∀ x : K, σ_K (π₁ * π₂) x = σ_K π₁ (σ_K π₂ x)) ∧
          (∀ π : Equiv.Perm (Option ℕ), ∀ (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → K),
            p n (fun idx => σ_K π (c idx)) = p n c) ∧
          (∀ x : K, ∃ S : Finset (Option ℕ),
            ∀ π : Equiv.Perm (Option ℕ), (∀ v ∈ S, π v = v) → σ_K π x = x))
        (_hp : IsValPrice p ∧
          (∀ (n : Fin d → ℕ) (c_F : (∀ s, Fin (n s)) → F), (∃ idx, c_F idx ≠ 0) →
            p n (fun idx => ι (c_F idx)) = Price.eval (some H) (coordTensor F n c_F)))
        (_hbetaF : ∀ (m : ℕ) (dims : Fin (d + m) → ℕ) (c : (∀ s : Fin (d + m), Fin (dims s)) → K),
          (∃ idx, c idx ≠ 0) → betaVal p dims c = betaPF dims c)
        (_hstar_laurent :
          ∀ (m : ℕ) (dims : Fin (d + m) → ℕ) (deg : ℕ)
            (T : Fin (deg + 1) → ((∀ s : Fin (d + m), Fin (dims s)) → K))
            (S_var : Finset (Option ℕ)),
            (∃ ℓ : Fin (deg + 1), ∃ idx, T ℓ idx ≠ 0) →
            (∀ ℓ idx (π : Equiv.Perm (Option ℕ)), (∀ v ∈ S_var, π v = v) → σ_K π (T ℓ idx) = T ℓ idx) →
            let Teval (c : K) : (∀ s : Fin (d + m), Fin (dims s)) → K :=
              fun idx => ∑ ℓ : Fin (deg + 1), c ^ ℓ.1 * T ℓ idx
            let P (c : K) : ℝ := betaVal p dims (Teval c)
            (∀ u₁ u₂ : Option ℕ, u₁ ∉ S_var → u₂ ∉ S_var → P (varU u₁) = P (varU u₂)) ∧
            (∀ u : Option ℕ, u ∉ S_var →
              (∃ idx, Teval (varU u) idx ≠ 0) ∧
              (∀ c : K, c ∈ O → (∃ idx, Teval c idx ≠ 0) → P c ≤ P (varU u)) ∧
              P (varU u) =
                sSup { r : ℝ | ∃ a : F,
                  (∃ idx, Teval (ι a) idx ≠ 0) ∧
                  r = P (ι a) }) ∧
            (∀ (u : Option ℕ) (r_inf : ℚ), u ∉ S_var → 0 < r_inf →
              (∃ idx, Teval (tPow (-r_inf) * varU u) idx ≠ 0) ∧
              P (varU u) ≤ P (tPow (-r_inf) * varU u) ∧
              P (tPow (-r_inf) * varU u) ≤ P (varU u) + (deg : ℝ) * (r_inf : ℝ)) ∧
            (∀ (k : ℕ) (c : Fin k → K) (r : Fin k → ℚ) (r_inf : ℚ) (u : Option ℕ),
              u ∉ S_var →
              (∀ j : Fin k, c j ∈ O) →
              (∀ j : Fin k, ∀ π : Equiv.Perm (Option ℕ), (∀ v ∈ S_var, π v = v) → σ_K π (c j) = c j) →
              (∀ i j : Fin k, i ≠ j → ν (c i - c j) = 0) →
              (∀ j : Fin k, 0 < r j) →
              0 < r_inf →
              (∀ j : Fin k, ∃ idx, Teval (c j + tPow (r j) * varU u) idx ≠ 0) ∧
              ∑ j : Fin k, (P (varU u) - P (c j + tPow (r j) * varU u)) / (r j : ℝ) ≤
                (P (tPow (-r_inf) * varU u) - P (varU u)) / (r_inf : ℝ) ∧
              (P (tPow (-r_inf) * varU u) - P (varU u)) / (r_inf : ℝ) ≤ (deg : ℝ)))
        -- Convexity/embedding properties from `busemann_convexity`
        (_hBusProp :
          (∀ {d' : ℕ} (hd' : 1 < d') (P : Price F d' hd')
              (a b z z' : Fin d') (t : ℝ),
            0 ≤ t → t ≤ 1 →
            P.dist a z = t * P.dist a b →
            P.dist z b = (1 - t) * P.dist a b →
            P.dist a z' = t * P.dist a b →
            P.dist z' b = (1 - t) * P.dist a b →
            P.dist z z' = 0) ∧
          (∀ {d' k : ℕ} (hd' : 1 < d')
              (w : Fin k → ℝ) (H₀ : Price F (d' + 1) (by omega))
              (H_e : Fin k → Price F (d' + 1) (by omega)),
            (∀ e : Fin k, 0 ≤ w e) →
            (∀ X : MME.TensorObj F d', X.t ≠ 0 →
              H₀.eval (relabelObj F (Fin.castAdd 1) X) ≤
                ∑ e : Fin k, w e * (H_e e).eval (relabelObj F (Fin.castAdd 1) X)) →
            (∃ a b : Fin d',
              let a' : Fin (d' + 1) := Fin.castAdd 1 a
              let b' : Fin (d' + 1) := Fin.castAdd 1 b
              let y : Fin (d' + 1) := Fin.last d'
              H₀.dist a' y + H₀.dist y b' = H₀.dist a' b' ∧
              (∑ e : Fin k, w e * (H_e e).dist a' y) ≤ H₀.dist a' y ∧
              (∑ e : Fin k, w e * (H_e e).dist y b') ≤ H₀.dist y b') →
            ∀ T : MME.TensorObj F (d' + 1), T.t ≠ 0 →
              H₀.eval T ≤ ∑ e : Fin k, w e * (H_e e).eval T) ∧
          (∀ {d' m : ℕ} (hd' : 1 < d') (P : Price F d' hd')
              (a b z : Fin m → Fin d') (t : Fin m → ℝ) (μ : (Fin m → Bool) → ℝ),
            (∀ r : Fin m, 0 ≤ t r ∧ t r ≤ 1) →
            (∀ r : Fin m, P.dist (a r) (z r) = t r * P.dist (a r) (b r) ∧
              P.dist (z r) (b r) = (1 - t r) * P.dist (a r) (b r)) →
            (∀ x : Fin m → Bool, 0 ≤ μ x) →
            (∑ x : Fin m → Bool, μ x) = 1 →
            (∀ r : Fin m,
              (∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => x r = true), μ x) = t r) →
            ∀ T : MME.TensorObj F m, T.t ≠ 0 →
              P.eval (relabelObj F z T) ≤
                ∑ x : Fin m → Bool,
                  μ x * P.eval (relabelObj F (fun r => if x r then b r else a r) T)) ∧
          (∀ (X : SpectralSpace F) (a b a' b' : X.carrier) (t : ℝ),
            0 ≤ t → t ≤ 1 →
            dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b') ∧
          (∀ (S₀ : Type)
              (P : ∀ {d' : ℕ} (hd' : 1 < d'), (Fin d' → S₀) → Price F d' hd'),
            (∀ {d₁ d₂ : ℕ} (hd₁ : 1 < d₁) (hd₂ : 1 < d₂) (f : Fin d₁ → Fin d₂)
                (x : Fin d₂ → S₀) (T : MME.TensorObj F d₁),
              T.t ≠ 0 → (P hd₁ (x ∘ f)).eval T = (P hd₂ x).eval (relabelObj F f T)) →
            ∃ (X : SpectralSpace F) (ι₀ : S₀ → X.carrier),
              ∀ {d' : ℕ} (hd' : 1 < d') (x : Fin d' → S₀) (T : MME.TensorObj F d'),
                T.t ≠ 0 → (X.price hd' (ι₀ ∘ x)).eval T = (P hd' x).eval T) ∧
          (∀ {d' : ℕ} (hd' : 1 < d') (P : Price F d' hd'),
            ∃ (X : SpectralSpace F) (ι₀ : Fin d' → X.carrier),
              (∀ T : MME.TensorObj F d', T.t ≠ 0 → (X.price hd' ι₀).eval T = P.eval T) ∧
              (∀ i j : Fin d', dist (ι₀ i) (ι₀ j) = P.dist i j))),
        -- Pinning-core properties from `frozen_pinning_core`
        let cD : ℝ := (Real.log 2) ^ 2 / (40 * D)
        let padSiteDims {r : ℕ} (k : Fin r) (n : Fin (d + 1) → ℕ) : Fin (d + r) → ℕ :=
          Fin.addCases (fun i => n (Fin.castAdd 1 i)) (fun j => if j = k then n (Fin.last d) else 1)
        let padSiteEntry {r : ℕ} (k : Fin r) {n : Fin (d + 1) → ℕ}
            (c : (∀ s : Fin (d + 1), Fin (n s)) → K) :
            (∀ s : Fin (d + r), Fin (padSiteDims k n s)) → K :=
          fun idx =>
            c (Fin.lastCases (motive := fun s => Fin (n s))
              (Fin.cast ((Fin.addCases_right k).trans (if_pos rfl)) (idx (Fin.natAdd d k)))
              (fun i => Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd r i))))
        let eoyDims (o : Fin d) : Fin (d + 1) → ℕ :=
          fun s => 1 + (if s = Fin.castAdd 1 o ∨ s = Fin.last d then 2 else 1)
        let eoyCoord (o : Fin d) : (∀ s : Fin (d + 1), Fin (eoyDims o s)) → K :=
          addCoord (k := d + 1) (n₁ := fun _ => 1)
            (n₂ := fun s => if s = Fin.castAdd 1 o ∨ s = Fin.last d then 2 else 1)
            (fun _ => (1 : K))
            (fun idx => if (idx (Fin.castAdd 1 o)).1 = (idx (Fin.last d)).1 then 1 else 0)
        ∀ (_hPinCore :
            (∀ (q : ∀ (n : Fin (d + 2) → ℕ), ((∀ s : Fin (d + 2), Fin (n s)) → K) → ℝ),
              IsValPrice q → ExtendsVal p q →
              ∀ (o : Fin d) (n_U : Fin (d + 1) → ℕ) (U : (∀ s : Fin (d + 1), Fin (n_U s)) → K),
                (∃ idx, U idx ≠ 0) →
                let n_V : Fin (d + 1) → ℕ := fun s => n_U s * eoyDims o s
                let V : (∀ s : Fin (d + 1), Fin (n_V s)) → K := kronCoord U (eoyCoord o)
                let edge01Dims : Fin (d + 2) → ℕ :=
                  fun s => if s = Fin.natAdd d (0 : Fin 2) ∨ s = Fin.natAdd d (1 : Fin 2) then 2 else 1
                let edge01Coord : (∀ s : Fin (d + 2), Fin (edge01Dims s)) → K :=
                  fun idx => if (idx (Fin.natAdd d (0 : Fin 2))).1 = (idx (Fin.natAdd d (1 : Fin 2))).1 then 1 else 0
                betaVal p n_V V ≤
                  (1 / 2) * q (padSiteDims (r := 2) 0 n_V) (padSiteEntry (r := 2) 0 V) +
                  (1 / 2) * q (padSiteDims (r := 2) 1 n_V) (padSiteEntry (r := 2) 1 V) -
                  cD * (q edge01Dims edge01Coord / Real.log 2) ^ 2) ∧
            (∀ (r : ℕ) (n_V : Fin r → Fin (d + 1) → ℕ)
                (V_fam : ∀ k : Fin r, (∀ s : Fin (d + 1), Fin (n_V k s)) → K),
              (∀ k, ∃ idx, V_fam k idx ≠ 0) →
              ∃ q : ∀ (n : Fin (d + r) → ℕ), ((∀ s : Fin (d + r), Fin (n s)) → K) → ℝ,
                IsValPrice q ∧ ExtendsVal p q ∧
                ∀ k : Fin r, q (padSiteDims k (n_V k)) (padSiteEntry k (V_fam k)) = betaVal p (n_V k) (V_fam k)) ∧
            (∀ (r : ℕ) (o : Fin d) (n_U : Fin (d + 1) → ℕ)
                (U_fam : Fin r → ((∀ s : Fin (d + 1), Fin (n_U s)) → K)),
              (∀ k, ∃ idx, U_fam k idx ≠ 0) →
              let n_V : Fin (d + 1) → ℕ := fun s => n_U s * eoyDims o s
              let V_fam : Fin r → ((∀ s : Fin (d + 1), Fin (n_V s)) → K) := fun k => kronCoord (U_fam k) (eoyCoord o)
              let decodePow {m : ℕ} : ∀ t : ℕ, Fin (m ^ t) → Fin t → Fin m :=
                Nat.rec (motive := fun t => Fin (m ^ t) → Fin t → Fin m)
                  (fun _ i => Fin.elim0 i)
                  (fun _ ih idx => Fin.snoc (ih (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2)
              let starDims : Fin (d + r) → ℕ :=
                Fin.addCases (fun i => n_V (Fin.castAdd 1 i) ^ r) (fun _ => n_V (Fin.last d))
              let starEnt : (∀ s : Fin (d + r), Fin (starDims s)) → K :=
                fun idx =>
                  ∏ k : Fin r,
                    V_fam k (Fin.lastCases (motive := fun s => Fin (n_V s))
                      (Fin.cast (Fin.addCases_right k) (idx (Fin.natAdd d k)))
                      (fun i => decodePow r (Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd r i))) k))
              ∀ (q : ∀ (n : Fin (d + r) → ℕ), ((∀ s : Fin (d + r), Fin (n s)) → K) → ℝ),
                IsValPrice q → ExtendsVal p q →
                (∀ k : Fin r, q (padSiteDims k n_V) (padSiteEntry k (V_fam k)) = betaVal p n_V (V_fam k)) →
                ∀ (n_T : Fin (d + r) → ℕ) (T : (∀ s : Fin (d + r), Fin (n_T s)) → K),
                  (∃ idx, T idx ≠ 0) →
                  ∀ (n : ℕ), 0 < n →
                    let C_T : ℝ := (∑ k : Fin r, (Real.log (n_T (Fin.natAdd d k) : ℝ)) ^ 2) / (8 * cD)
                    let WT_dims : Fin (d + r) → ℕ := fun s => starDims s ^ n * n_T s
                    let WT_ent : (∀ s : Fin (d + r), Fin (WT_dims s)) → K :=
                      kronCoord (kronPowCoord starEnt n) T
                    q n_T T - C_T / (n : ℝ) ≤
                      betaVal p WT_dims WT_ent - (n : ℝ) * ∑ k : Fin r, betaVal p n_V (V_fam k) ∧
                    betaVal p WT_dims WT_ent - (n : ℝ) * ∑ k : Fin r, betaVal p n_V (V_fam k) ≤
                      q n_T T) ∧
            (∀ {r r' : ℕ} (hr : 1 < r) (f : Fin r → Fin r') (o : Fin d)
                (n_U : Fin (d + 1) → ℕ) (U_fam : Fin r' → ((∀ s : Fin (d + 1), Fin (n_U s)) → K)),
              (∀ j, ∃ idx, U_fam j idx ≠ 0) →
              let n_V : Fin (d + 1) → ℕ := fun s => n_U s * eoyDims o s
              let V_fam : Fin r' → ((∀ s : Fin (d + 1), Fin (n_V s)) → K) := fun j => kronCoord (U_fam j) (eoyCoord o)
              ∀ (q : ∀ (n : Fin (d + r) → ℕ), ((∀ s : Fin (d + r), Fin (n s)) → K) → ℝ)
                (q' : ∀ (n : Fin (d + r') → ℕ), ((∀ s : Fin (d + r'), Fin (n s)) → K) → ℝ),
                IsValPrice q → ExtendsVal p q →
                (∀ k : Fin r, q (padSiteDims k n_V) (padSiteEntry k (V_fam (f k))) = betaVal p n_V (V_fam (f k))) →
                IsValPrice q' → ExtendsVal p q' →
                (∀ j : Fin r', q' (padSiteDims j n_V) (padSiteEntry j (V_fam j)) = betaVal p n_V (V_fam j)) →
                ∀ (Q_F : Price F (d + r) (by omega)) (Q'_F : Price F (d + r') (by omega)),
                  (∀ (n : Fin (d + r) → ℕ) (c : (∀ s, Fin (n s)) → F), (∃ idx, c idx ≠ 0) →
                    Q_F.eval (coordTensor F n c) = q n (fun idx => ι (c idx))) →
                  (∀ (n : Fin (d + r') → ℕ) (c : (∀ s, Fin (n s)) → F), (∃ idx, c idx ≠ 0) →
                    Q'_F.eval (coordTensor F n c) = q' n (fun idx => ι (c idx))) →
                  ∀ (T : MME.TensorObj F r), T.t ≠ 0 →
                    Q_F.eval (relabelObj F (Fin.natAdd d) T) =
                      Q'_F.eval (relabelObj F (Fin.natAdd d ∘ f) T)))
          (n_U : Fin (d + 1) → ℕ)
          (U_poly : (∀ s : Fin (d + 1), Fin (n_U s)) → Polynomial F)
          (_hU_ne : ∃ idx, U_poly idx ≠ 0)
          (M : ℕ) (_hM : 0 < M)
          (B : ℝ)
          (_hB : ∀ c : F, (coordTensor F n_U (fun idx => (U_poly idx).eval c)).t ≠ 0 →
            Price.betaLower (some H) (coordTensor F n_U (fun idx => (U_poly idx).eval c)) ≤ B),
          ∃ (X₀ : SpectralSpace F) (x : { z : K // z ∈ J } → X₀.carrier),
            (∀ (w : { z : K // z ∈ J }) {r : ℕ} (hr : 1 < r)
                (zs : Fin r → { z : K // z ∈ J }) (hz_add : ∀ k, (zs k).1 + w.1 ∈ J)
                (T : MME.TensorObj F r), T.t ≠ 0 →
              (X₀.price hr (fun k => x ⟨(zs k).1 + w.1, hz_add k⟩)).eval T =
                (X₀.price hr (x ∘ zs)).eval T) ∧
            (∀ (π : Equiv.Perm ℕ) {r : ℕ} (hr : 1 < r)
                (zs : Fin r → { z : K // z ∈ J }) (hz_perm : ∀ k, σ_K (Equiv.optionCongr π) (zs k).1 ∈ J)
                (T : MME.TensorObj F r), T.t ≠ 0 →
              (X₀.price hr (fun k => x ⟨σ_K (Equiv.optionCongr π) (zs k).1, hz_perm k⟩)).eval T =
                (X₀.price hr (x ∘ zs)).eval T) ∧
            (∀ {r : ℕ} (hr : 1 < r) (T : MME.TensorObj F r), T.t ≠ 0 →
              ∀ (a b_dir : Fin r → K) (S_var : Finset ℕ) (r_inf : ℚ),
                (∀ i, a i ∈ J ∧ b_dir i ∈ J) →
                (∀ i, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) →
                  σ_K π (a i) = a i ∧ σ_K π (b_dir i) = b_dir i) →
                0 < r_inf →
                (∀ i, (r_inf : WithTop ℚ) < ν (b_dir i)) →
                let evalAt (c : K) (hc : ∀ i, a i + b_dir i * c ∈ J) : ℝ :=
                  (X₀.price hr (fun i => x ⟨a i + b_dir i * c, hc i⟩)).eval T
                ∀ (u : ℕ), u ∉ S_var →
                  ∀ (hu_J : ∀ i, a i + b_dir i * uVar u ∈ J)
                    (hinf_J : ∀ i, a i + b_dir i * (tPow (-r_inf) * uVar u) ∈ J),
                    (∀ c : K, c ∈ O0 → ∀ hc_J : ∀ i, a i + b_dir i * c ∈ J,
                      evalAt c hc_J ≤ evalAt (uVar u) hu_J) ∧
                    evalAt (uVar u) hu_J ≤ evalAt (tPow (-r_inf) * uVar u) hinf_J ∧
                    (∀ (k : ℕ) (c : Fin k → K) (r_j : Fin k → ℚ),
                      (∀ j, c j ∈ O0) →
                      (∀ j, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) → σ_K π (c j) = c j) →
                      (∀ i j, i ≠ j → ν (c i - c j) = 0) →
                      (∀ j, 0 < r_j j) →
                      ∀ hc_j : ∀ j i, a i + b_dir i * (c j + tPow (r_j j) * uVar u) ∈ J,
                        ∑ j : Fin k, (evalAt (uVar u) hu_J - evalAt (c j + tPow (r_j j) * uVar u) (hc_j j)) / (r_j j : ℝ) ≤
                          (evalAt (tPow (-r_inf) * uVar u) hinf_J - evalAt (uVar u) hu_J) / (r_inf : ℝ))) ∧
            (∀ (h0J : (0 : K) ∈ J) (ε : ℝ), 0 < ε →
              ∃ R_val : ℚ, ∀ z : { z : K // z ∈ J }, (R_val : WithTop ℚ) ≤ ν z.1 →
                dist (x ⟨0, h0J⟩) (x z) ≤ ε) ∧
            (∀ z₁ z₂ : { z : K // z ∈ J }, dist (x z₁) (x z₂) ≤ H.scale) ∧
            ((∀ (h0J : (0 : K) ∈ J) (z : { z : K // z ∈ J }), x z = x ⟨0, h0J⟩) →
              ∀ (a : ℕ), 0 < a → ∀ (zs : Fin a → { z : K // z ∈ J }),
                betaVal p (fun s => n_U s ^ a)
                  (kronFoldCoord a (fun q idx => (U_poly idx).eval₂ ι (varU none + (zs q).1))) ≤
                  (a : ℝ) * (B + H.scale * Real.log 3 / (M : ℝ))) := by
  sorry

end SimpleOmega94
