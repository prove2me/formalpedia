-- Prove2me | Theorems.hex_34.hex_83.Thm_SimpleOmega94_frozen_tree_zoom
-- name    : SimpleOmega94.frozen_tree_zoom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T19:01:18.487895+00:00
-- url     : https://prove2.me/theorems/34837957-5a5c-5ae3-b768-9d1873dfba03
-- title:
--   Ultrametric Tree Zoom-In from a Non-Constant Pinning Space (Theorem 4.1 Step 1)
-- statement:
--   Let $F$ be an infinite field, let $K = \mathrm{Frac}(\mathrm{Frac}(F[\mathrm{Option}\,\mathbb{N}])[t^{\mathbb{Q}}])$ be the Laurent field equipped with its $t$-adic valuation $\nu$ and $\mathrm{Sym}(\mathrm{Option}\,\mathbb{N})$-action $\sigma_K$, and let $K_0 \subset K$ denote the subfield of elements fixed by all permutations fixing finitely many indices in $\mathbb{N}$, with valuation ring $\mathcal{O}_0 = \{z \in K_0 : \nu(z) \ge 0\}$ and positive-valuation ideal $J = \{z \in K_0 : \nu(z) > 0\}$. Assume the convexity and embedding axioms `hBusProp` of `busemann_convexity`.
--
--   Suppose $(X_0, x : J \to X_0)$ is a **non-constant** pinning space of bounded diameter $\le D$ satisfying shift invariance on $J$, $\mathrm{Sym}(\mathbb{N})$ invariance on $J$, the $J$-star inequality, and valuation continuity at $0$ ($\mathrm{dist}(x_0, x_z) \to 0$ as $\nu(z) \to \infty$). Then there exists a complete geodesic spectral space $X : \mathrm{SpectralSpace}\,F$ and an ultrametric leaf map $\Lambda : K_0 \to X$ satisfying:
--
--   1. **Shift and $\mathrm{Sym}(\mathbb{N})$ invariance on all of $K_0$:** Shifts $z \mapsto z + w$ ($w \in K_0$) and permutations $z \mapsto \sigma_K(\pi)(z)$ ($\pi \in \mathrm{Sym}(\mathbb{N})$) preserve $(X.\mathrm{price}\,(\Lambda \circ z))$ on all nonzero $F$-tensors.
--   2. **Exact ultrametric leaf distance and upper bound:** For every $q \in \mathbb{Q}$ and $u \in \mathbb{N}$,
--      $$
--      \mathrm{dist}\bigl(\Lambda_0,\,\Lambda_{t^q u}\bigr) \;=\; 2 \max(0,\, 1 - q),
--      $$
--      and whenever $q \le \nu(z_1 - z_2)$ for $z_1, z_2 \in K_0$,
--      $$
--      \mathrm{dist}(\Lambda_{z_1}, \Lambda_{z_2}) \;\le\; 2 \max(0,\, 1 - q).
--      $$
--   3. **Full $K_0$-star inequality:** Along every affine line $c \mapsto a_i + b_i c$ in $K_0$ with fresh variable $u \notin S_{\mathrm{var}}$ and $r_\infty > 0$, the leaf prices satisfy monotonicity on $\mathcal{O}_0$ and the harmonic star inequality.
--
--   This theorem formalizes Step 1 of Theorem 4.1 (`frozen_positions`) in the $\omega \ge 9/4$ proof: any non-constant pinning curve zooms in at its critical valuation threshold $r_* > 0$ to an exact ultrametric leaf configuration $\Lambda : K_0 \to X$.

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Rat.Defs
import Mathlib.Order.WithBot
import Mathlib.GroupTheory.Perm.Basic

set_option autoImplicit false

open BigOperators

namespace SimpleOmega94

/-- **Theorem 4.1 Step 1 (Ultrametric tree zoom-in from a non-constant pinning space):**
Given an infinite field `F`, the Laurent field `K = Frac(Frac(F[Option ℕ])[t^ℚ])` equipped with
its `t`-adic valuation `ν` and `Sym(Option ℕ)` action `σ_K`, the convexity/embedding properties
`hBusProp` of `busemann_convexity`, and a non-constant pinning space `(X₀, x)` indexed by
`J = {z ∈ K_0 | ν z > 0}` satisfying shift invariance, `Sym(ℕ)` invariance, the star inequality,
valuation continuity at `0`, and diameter bound `D`, zooming in at the critical displacement
threshold `r_* > 0` yields an ultrametric leaf space `(X, Λ)` indexed by `K_0` with shift and
`Sym(ℕ)` invariance, exact leaf distance `d(Λ_0, Λ_{t^q u}) = 2 max(0, 1 - q)`, upper bound
`d(Λ_{z₁}, Λ_{z₂}) ≤ 2 max(0, 1 - q)` whenever `q ≤ ν(z₁ - z₂)`, and the `K_0` star inequality. -/
theorem frozen_tree_zoom :
    ∀ (F : Type) [Field F] [Infinite F],
      let E := FractionRing (MvPolynomial (Option ℕ) F)
      let R := AddMonoidAlgebra E ℚ
      let K := FractionRing R
      let tPow (q : ℚ) : K := algebraMap R K (AddMonoidAlgebra.single q (1 : E))
      let varU (u : Option ℕ) : K :=
        algebraMap E K (algebraMap (MvPolynomial (Option ℕ) F) E (MvPolynomial.X u))
      let uVar (n : ℕ) : K := varU (some n)
      ∀ (ν : K → WithTop ℚ)
        (_hν : ν 0 = ⊤ ∧
          (∀ x : K, ν x = ⊤ ↔ x = 0) ∧
          (∀ a : R, ν (algebraMap R K a) = a.coeff.support.min) ∧
          (∀ x y : K, ν (x * y) = ν x + ν y) ∧
          (∀ x y : K, min (ν x) (ν y) ≤ ν (x + y)) ∧
          (∀ x : K, ν (-x) = ν x) ∧
          (∀ q : ℚ, ν (tPow q) = ↑q) ∧
          (∀ e : E, e ≠ 0 → ν (algebraMap E K e) = 0) ∧
          (∀ u : Option ℕ, ν (varU u) = 0))
        (σ_K : Equiv.Perm (Option ℕ) → (K ≃+* K))
        (_hσ : (∀ π : Equiv.Perm (Option ℕ), ∀ a : F, σ_K π (algebraMap F K a) = algebraMap F K a) ∧
          (∀ π : Equiv.Perm (Option ℕ), ∀ q : ℚ, σ_K π (tPow q) = tPow q) ∧
          (∀ π : Equiv.Perm (Option ℕ), ∀ u : Option ℕ, σ_K π (varU u) = varU (π u)) ∧
          (∀ π : Equiv.Perm (Option ℕ), ∀ x : K, ν (σ_K π x) = ν x) ∧
          (σ_K 1 = RingEquiv.refl K) ∧
          (∀ π₁ π₂ : Equiv.Perm (Option ℕ), ∀ x : K, σ_K (π₁ * π₂) x = σ_K π₁ (σ_K π₂ x)) ∧
          (∀ x : K, ∃ S : Finset (Option ℕ),
            ∀ π : Equiv.Perm (Option ℕ), (∀ v ∈ S, π v = v) → σ_K π x = x))
        (_hBusProp :
          (∀ {d : ℕ} (hd : 1 < d) (P : Price F d hd)
              (a b z z' : Fin d) (t : ℝ),
            0 ≤ t → t ≤ 1 →
            P.dist a z = t * P.dist a b →
            P.dist z b = (1 - t) * P.dist a b →
            P.dist a z' = t * P.dist a b →
            P.dist z' b = (1 - t) * P.dist a b →
            P.dist z z' = 0) ∧
          (∀ {d k : ℕ} (hd : 1 < d)
              (w : Fin k → ℝ) (H₀ : Price F (d + 1) (by omega))
              (H_e : Fin k → Price F (d + 1) (by omega)),
            (∀ e : Fin k, 0 ≤ w e) →
            (∀ X : MME.TensorObj F d, X.t ≠ 0 →
              H₀.eval (relabelObj F (Fin.castAdd 1) X) ≤
                ∑ e : Fin k, w e * (H_e e).eval (relabelObj F (Fin.castAdd 1) X)) →
            (∃ a b : Fin d,
              let a' : Fin (d + 1) := Fin.castAdd 1 a
              let b' : Fin (d + 1) := Fin.castAdd 1 b
              let y : Fin (d + 1) := Fin.last d
              H₀.dist a' y + H₀.dist y b' = H₀.dist a' b' ∧
              (∑ e : Fin k, w e * (H_e e).dist a' y) ≤ H₀.dist a' y ∧
              (∑ e : Fin k, w e * (H_e e).dist y b') ≤ H₀.dist y b') →
            ∀ T : MME.TensorObj F (d + 1), T.t ≠ 0 →
              H₀.eval T ≤ ∑ e : Fin k, w e * (H_e e).eval T) ∧
          (∀ {d m : ℕ} (hd : 1 < d) (P : Price F d hd)
              (a b z : Fin m → Fin d) (t : Fin m → ℝ) (μ : (Fin m → Bool) → ℝ),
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
              (P : ∀ {d : ℕ} (hd : 1 < d), (Fin d → S₀) → Price F d hd),
            (∀ {d d' : ℕ} (hd : 1 < d) (hd' : 1 < d') (f : Fin d → Fin d')
                (x : Fin d' → S₀) (T : MME.TensorObj F d),
              T.t ≠ 0 → (P hd (x ∘ f)).eval T = (P hd' x).eval (relabelObj F f T)) →
            ∃ (X : SpectralSpace F) (ι : S₀ → X.carrier),
              ∀ {d : ℕ} (hd : 1 < d) (x : Fin d → S₀) (T : MME.TensorObj F d),
                T.t ≠ 0 → (X.price hd (ι ∘ x)).eval T = (P hd x).eval T) ∧
          (∀ {d : ℕ} (hd : 1 < d) (P : Price F d hd),
            ∃ (X : SpectralSpace F) (ι : Fin d → X.carrier),
              (∀ T : MME.TensorObj F d, T.t ≠ 0 → (X.price hd ι).eval T = P.eval T) ∧
              (∀ i j : Fin d, dist (ι i) (ι j) = P.dist i j)))
        (D : ℝ) (_hD : 0 < D),
        let K0 : Set K :=
          { x | ∃ S : Finset ℕ, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S, π (some n) = some n) → σ_K π x = x }
        let O0 : Set K := { x | x ∈ K0 ∧ (0 : WithTop ℚ) ≤ ν x }
        let J : Set K := { x | x ∈ K0 ∧ (0 : WithTop ℚ) < ν x }
        ∀ (X₀ : SpectralSpace F) (x : { z : K // z ∈ J } → X₀.carrier),
          -- Shift invariance on `J`
          (∀ (w : { z : K // z ∈ J }) {r : ℕ} (hr : 1 < r)
              (zs : Fin r → { z : K // z ∈ J }) (hz_add : ∀ k, (zs k).1 + w.1 ∈ J)
              (T : MME.TensorObj F r), T.t ≠ 0 →
            (X₀.price hr (fun k => x ⟨(zs k).1 + w.1, hz_add k⟩)).eval T =
              (X₀.price hr (x ∘ zs)).eval T) →
          -- `Sym(ℕ)` invariance on `J`
          (∀ (π : Equiv.Perm ℕ) {r : ℕ} (hr : 1 < r)
              (zs : Fin r → { z : K // z ∈ J }) (hz_perm : ∀ k, σ_K (Equiv.optionCongr π) (zs k).1 ∈ J)
              (T : MME.TensorObj F r), T.t ≠ 0 →
            (X₀.price hr (fun k => x ⟨σ_K (Equiv.optionCongr π) (zs k).1, hz_perm k⟩)).eval T =
              (X₀.price hr (x ∘ zs)).eval T) →
          -- Star inequality on `J`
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
                        (evalAt (tPow (-r_inf) * uVar u) hinf_J - evalAt (uVar u) hu_J) / (r_inf : ℝ))) →
          -- Valuation continuity at `0`
          (∀ (h0J : (0 : K) ∈ J) (ε : ℝ), 0 < ε →
            ∃ R : ℚ, ∀ z : { z : K // z ∈ J }, (R : WithTop ℚ) ≤ ν z.1 →
              dist (x ⟨0, h0J⟩) (x z) ≤ ε) →
          -- Diameter bound
          (∀ z₁ z₂ : { z : K // z ∈ J }, dist (x z₁) (x z₂) ≤ D) →
          -- Non-constancy assumption
          (∀ h0J : (0 : K) ∈ J, ∃ z : { z : K // z ∈ J }, x z ≠ x ⟨0, h0J⟩) →
          -- Output: ultrametric leaf space `(X, Λ)` indexed by `K0`
          ∃ (X : SpectralSpace F) (Λ : { z : K // z ∈ K0 } → X.carrier),
            (∀ (w : { z : K // z ∈ K0 }) {r : ℕ} (hr : 1 < r)
                (zs : Fin r → { z : K // z ∈ K0 }) (hz_add : ∀ i, (zs i).1 + w.1 ∈ K0)
                (T : MME.TensorObj F r), T.t ≠ 0 →
              (X.price hr (fun i => Λ ⟨(zs i).1 + w.1, hz_add i⟩)).eval T =
                (X.price hr (Λ ∘ zs)).eval T) ∧
            (∀ (π : Equiv.Perm ℕ) {r : ℕ} (hr : 1 < r)
                (zs : Fin r → { z : K // z ∈ K0 }) (hz_perm : ∀ i, σ_K (Equiv.optionCongr π) (zs i).1 ∈ K0)
                (T : MME.TensorObj F r), T.t ≠ 0 →
              (X.price hr (fun i => Λ ⟨σ_K (Equiv.optionCongr π) (zs i).1, hz_perm i⟩)).eval T =
                (X.price hr (Λ ∘ zs)).eval T) ∧
            (∀ (h0K : (0 : K) ∈ K0) (q : ℚ) (u : ℕ) (hqu : tPow q * uVar u ∈ K0),
              dist (Λ ⟨0, h0K⟩) (Λ ⟨tPow q * uVar u, hqu⟩) = 2 * max 0 (1 - (q : ℝ))) ∧
            (∀ (z₁ z₂ : { z : K // z ∈ K0 }) (q : ℚ), (q : WithTop ℚ) ≤ ν (z₁.1 - z₂.1) →
              dist (Λ z₁) (Λ z₂) ≤ 2 * max 0 (1 - (q : ℝ))) ∧
            (∀ {r : ℕ} (hr : 1 < r) (T : MME.TensorObj F r), T.t ≠ 0 →
              ∀ (a b_dir : Fin r → K) (S_var : Finset ℕ) (r_inf : ℚ),
                (∀ i, a i ∈ K0 ∧ b_dir i ∈ K0) →
                (∀ i, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) →
                  σ_K π (a i) = a i ∧ σ_K π (b_dir i) = b_dir i) →
                0 < r_inf →
                ∀ (u : ℕ), u ∉ S_var →
                let evalΛ (c : K) (hc : ∀ i, a i + b_dir i * c ∈ K0) : ℝ :=
                  (X.price hr (fun i => Λ ⟨a i + b_dir i * c, hc i⟩)).eval T
                ∀ (hu_K : ∀ i, a i + b_dir i * uVar u ∈ K0)
                  (hinf_K : ∀ i, a i + b_dir i * (tPow (-r_inf) * uVar u) ∈ K0),
                  (∀ c : K, c ∈ O0 → ∀ hc_K : ∀ i, a i + b_dir i * c ∈ K0,
                    evalΛ c hc_K ≤ evalΛ (uVar u) hu_K) ∧
                  evalΛ (uVar u) hu_K ≤ evalΛ (tPow (-r_inf) * uVar u) hinf_K ∧
                  (∀ (k : ℕ) (c : Fin k → K) (r_j : Fin k → ℚ),
                    (∀ j, c j ∈ O0) →
                    (∀ j, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) → σ_K π (c j) = c j) →
                    (∀ i j, i ≠ j → ν (c i - c j) = 0) →
                    (∀ j, 0 < r_j j) →
                    ∀ hc_j : ∀ j i, a i + b_dir i * (c j + tPow (r_j j) * uVar u) ∈ K0,
                      ∑ j : Fin k, (evalΛ (uVar u) hu_K - evalΛ (c j + tPow (r_j j) * uVar u) (hc_j j)) / (r_j j : ℝ) ≤
                        (evalΛ (tPow (-r_inf) * uVar u) hinf_K - evalΛ (uVar u) hu_K) / (r_inf : ℝ))) := by
  sorry

end SimpleOmega94
