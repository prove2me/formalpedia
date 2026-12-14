-- Prove2me | Theorems.hex_14.hex_fd.Thm_SimpleOmega94_four_star_singular_integral
-- name    : SimpleOmega94.four_star_singular_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T16:22:46.945855+00:00
-- url     : https://prove2.me/theorems/14fd54ba-181d-5a32-af41-3f0568d22b6e
-- title:
--   Unified k-star singular integral identity and boundary limits (Lemma 4.4(2))
-- statement:
--   **Lemma 4.4(2) (Unified $k$-Star Singular Integral Identity and Boundary Limits):**
--
--   Over an infinite field $F$, given a spectral space $X$ obeying coupled convexity, an $S_4$-symmetric homogeneous $4$-star glued at $O$, Lemma 4.3 (`hDiagConcav`), and Lemma 4.4(1) (`hRadialDeriv`), we construct for both symmetric $4$-stars $a = (1, 1, b, b)$ ($b > 0$) and arbitrary positive $3$-stars $a \in \mathbb{R}_{>0}^3$ a continuous potential $G : \mathbb{R}_{>0}^k \to \mathbb{R}$ satisfying:
--
--   1. **Log-scaling:** $G(\lambda s) = G(s) - \Delta \log \lambda$ for all $s \in \mathbb{R}_{>0}^k$ and $\lambda > 0$, where $\Delta = D_k(a) - D_k^*(a)$.
--   2. **Ray integral identity:** For every $s \in \mathbb{R}_{>0}^k$ and $T \ge 0$,
--      \[
--        G(s + T a^{-1}) - G(s) \;=\; -\int_0^T \Theta_k(s + t a^{-1})\,dt,
--      \]
--      where $\Theta_k(w) := D_k(w^{-1}) - D_k^*(w^{-1})$ is the $k$-star excess.
--   3. **Exact boundary limits as $\varepsilon' \downarrow 0$:**
--      - For the symmetric $4$-star $a = (1, 1, b, b)$:
--        \[
--          \lim_{\varepsilon' \downarrow 0} G(\varepsilon', \varepsilon', 1, 1) \;=\; c_{01}(u) - 4 H_4 \log 2 + B_{23}\log\!\Bigl(1 + \frac{\Delta_4}{b_{23}}\Bigr),
--        \]
--        \[
--          \lim_{\varepsilon' \downarrow 0} G(1, 1, \varepsilon', \varepsilon') \;=\; c_{23}(u) - 4 H_4 \log 2 + B_{01}\log\!\Bigl(1 + \frac{\Delta_4}{b_{01}}\Bigr).
--        \]
--      - For any positive $3$-star $a = (a_0, a_1, a_2)$ and any distinct $\{p, q, r\} = \{0, 1, 2\}$:
--        \[
--          \lim_{\varepsilon' \downarrow 0} G\bigl(\varepsilon'\mathbf{1}_{\{p, q\}} + \mathbf{1}_{\{r\}}\bigr) \;=\; c_{pq}(u) + B_S \log\!\Bigl(1 + \frac{\Delta_3}{b_S}\Bigr).
--        \]

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousOn

set_option autoImplicit false

open Filter Topology BigOperators

namespace SimpleOmega94

/-- **Lemma 4.4 (Radial contraction, unified `k`-star singular integral, and boundary limits):**
Over an infinite field `F`, given a `SpectralSpace F` with coupled convexity, an `S_4`-symmetric
homogeneous `4`-star glued at `O`, and Lemma 4.3 (`hDiagConcav`), for every symmetric `4`-star
weight `a = ![1, 1, b, b]` (`b > 0`) and every positive `3`-star weight `a : Fin 3 → ℝ`, there
exists a potential `G` satisfying log-scaling, continuity on the positive orthant, the ray
integral identity `G(s + T v) - G(s) = -∫_0^T Θ_k(s + t v) dt`, and exact boundary limits
`Λ_S(a)` as `ε' ↓ 0`. -/
theorem four_star_singular_integral
    (F : Type) [Field F] [Infinite F]
    (X : SpectralSpace F)
    (hCoupled : ∀ {d m : ℕ} (hd : 1 < d) (hm : 1 < m) (x : Fin d → X.carrier)
        (a b z : Fin m → Fin d) (t : Fin m → ℝ),
      (∀ r, 0 ≤ t r ∧ t r ≤ 1) →
      (∀ r, dist (x (a r)) (x (z r)) = t r * dist (x (a r)) (x (b r)) ∧
            dist (x (z r)) (x (b r)) = (1 - t r) * dist (x (a r)) (x (b r))) →
      ∀ (μ : (Fin m → Bool) → ℝ),
        (∀ v, 0 ≤ μ v) → (∑ v, μ v = 1) →
        (∀ r, (∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => v r = true), μ v) = t r) →
        ∀ (T : MME.TensorObj F m), T.t ≠ 0 →
          (X.price hd x).eval (relabelObj F z T) ≤
            ∑ v : Fin m → Bool, μ v *
              (X.price hd x).eval (relabelObj F (fun r => if v r then b r else a r) T))
    (O : X.carrier) (ray : Fin 4 → ℝ → X.carrier)
    (hray0 : ∀ i : Fin 4, ray i 0 = O)
    (hdistO : ∀ (i : Fin 4) (r : ℝ), 0 ≤ r → dist O (ray i r) = r)
    (hdist_ne : ∀ (i j : Fin 4) (a b : ℝ), i ≠ j → 0 ≤ a → 0 ≤ b →
      dist (ray i a) (ray j b) = a + b)
    (hdist_eq : ∀ (i : Fin 4) (a b : ℝ), 0 ≤ a → 0 ≤ b →
      dist (ray i a) (ray i b) = |a - b|)
    (hHomog : ∀ {d : ℕ} (hd : 1 < d) (idx : Fin d → Fin 4) (r : Fin d → ℝ),
      (∀ s, 0 ≤ r s) → ∀ lam : ℝ, 0 < lam → ∀ T : MME.TensorObj F d, T.t ≠ 0 →
        (X.price hd (fun s => ray (idx s) (lam * r s))).eval T =
          lam * (X.price hd (fun s => ray (idx s) (r s))).eval T)
    (hSymm : ∀ {d : ℕ} (hd : 1 < d) (σ : Equiv.Perm (Fin 4))
      (idx : Fin d → Fin 4) (r : Fin d → ℝ),
      (∀ s, 0 ≤ r s) → ∀ T : MME.TensorObj F d, T.t ≠ 0 →
        (X.price hd (fun s => ray (σ (idx s)) (r s))).eval T =
          (X.price hd (fun s => ray (idx s) (r s))).eval T)
    (hDiagConcav : ∀ (K : Type) [Field K] [Infinite K]
      (H : ScalePrice K 4 (by omega)) (b : ℝ), 0 < b →
      (∀ i j : Fin 4, i ≠ j →
        Price.dist (some H) i j =
          (![1, 1, b, b] : Fin 4 → ℝ) i + (![1, 1, b, b] : Fin 4 → ℝ) j) →
      ∀ (P_prof : Fin 4 → (Fin 4 → ℝ) → ℝ)
        (c_asymp : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ),
      (∀ (ℓ : Fin 4) (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
        Tendsto (fun N : ℕ =>
          Price.eval (some H) (polyMulKObj K ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
          H.scale * Real.log (N : ℝ)) atTop (𝓝 (P_prof ℓ t))) →
      ContinuousOn (P_prof 0) { t : Fin 4 → ℝ | ∀ j, 0 < t j } →
      (∀ (t t' : Fin 4 → ℝ), (∀ j, 0 < t j) → (∀ j, 0 < t' j) →
        (∀ j, j ≠ 0 → j ≠ 1 → t j = t' j) → c_asymp 0 1 t = c_asymp 0 1 t') →
      (∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) → ∀ lam : ℝ, 0 < lam →
        c_asymp 0 1 (fun j => lam * t j) =
          c_asymp 0 1 t + (H.scale - Price.dist (some H) 0 1) * Real.log lam) →
      (∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
        Tendsto (fun m : ℝ => P_prof 0 (Function.update t 1 m) - Price.dist (some H) 0 1 * Real.log m)
          atTop (𝓝 (c_asymp 0 1 t))) →
      (∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
        c_asymp 0 1 (t ∘ (Equiv.swap (2 : Fin 4) 3)) = c_asymp 0 1 t) →
      let b₂₃ : ℝ := 2 * b ^ 2 / (1 + b)
      let Δ₄ : ℝ := H.scale - (2 + b₂₃)
      let B₂₃ : ℝ := H.scale - 2
      let u : Fin 4 → ℝ := ![1 / (1 + b), 1 / (1 + b), b / (1 + b), b / (1 + b)]
      (∀ t₂ t₃ : ℝ, 0 < t₂ → 0 < t₃ →
        c_asymp 0 1 ![1, 1, t₂, t₃] - b * (t₂ + t₃) ≤
          c_asymp 0 1 u + B₂₃ * Real.log (1 + Δ₄ / b₂₃) - B₂₃) ∧
      (0 < B₂₃ / (2 * b) ∧
        c_asymp 0 1 ![1, 1, B₂₃ / (2 * b), B₂₃ / (2 * b)] - b * (B₂₃ / (2 * b) + B₂₃ / (2 * b)) =
          c_asymp 0 1 u + B₂₃ * Real.log (1 + Δ₄ / b₂₃) - B₂₃))
    (hRadialDeriv : ∀ (k : ℕ) (hk : 2 < k) (idx : Fin k → Fin 4), Function.Injective idx →
      ∀ (a ℓ : Fin k → ℝ), (∀ i, 0 < a i) → (∀ i, 0 < ℓ i) →
      let P_A : Price F (k + 1) (by omega) :=
        X.price (by omega : 1 < k + 1) (Fin.snoc (fun i => ray (idx i) (a i)) O)
      let polyProf : (Fin (k + 1) → ℝ) → ℝ := fun t =>
        sSup { r : ℝ | ∃ N : ℕ, 0 < N ∧ (∀ j : Fin (k + 1), j ≠ Fin.last k → 1 ≤ ⌊(N : ℝ) * t j⌋₊) ∧
          r = P_A.eval (polyMulKObj F (Fin.last k) (fun j => ⌊(N : ℝ) * t j⌋₊)) - P_A.scale * Real.log (N : ℝ) }
      let Q_A : (Fin k → ℝ) → ℝ := fun ℓ' =>
        P_A.scale + sSup { y : ℝ | ∃ t : Fin (k + 1) → ℝ, (∀ j, 0 < t j) ∧
          y = polyProf t - ∑ i : Fin k, ℓ' i * t i.castSucc }
      HasDerivAt (fun t : ℝ => Q_A (fun i => ℓ i + t))
        (-(X.price (by omega : 1 < k) (fun i => ray (idx i) (a i / ℓ i))).scale) 0) :
    -- (1) Symmetric `4`-star `a = ![1, 1, b, b]` (`b > 0`)
    (∀ (b : ℝ), 0 < b →
      let a : Fin 4 → ℝ := ![1, 1, b, b]
      let Hk : ℝ := (∑ i : Fin 4, (a i)⁻¹)⁻¹
      let DkStar : ℝ := (∑ i : Fin 4, a i) - ((4 : ℝ) - 2) ^ 2 * Hk
      let Δ : ℝ := (X.price (by omega : 1 < 4) (fun i => ray i (a i))).scale - DkStar
      let u : Fin 4 → ℝ := fun i => 1 - ((4 : ℝ) - 2) * Hk / a i
      let Θ : (Fin 4 → ℝ) → ℝ := fun w =>
        (X.price (by omega : 1 < 4) (fun i => ray i (w i)⁻¹)).scale -
          ((∑ i : Fin 4, (w i)⁻¹) - ((4 : ℝ) - 2) ^ 2 * (∑ i : Fin 4, w i)⁻¹)
      ∃ G : (Fin 4 → ℝ) → ℝ,
        (∀ (s : Fin 4 → ℝ), (∀ i, 0 < s i) → ∀ lam : ℝ, 0 < lam →
          G (fun i => lam * s i) = G s - Δ * Real.log lam) ∧
        ContinuousOn G { s : Fin 4 → ℝ | ∀ i, 0 < s i } ∧
        (∀ (s : Fin 4 → ℝ), (∀ i, 0 < s i) → ∀ T : ℝ, 0 ≤ T →
          G (fun i => s i + T * (a i)⁻¹) - G s =
            -(∫ t in (0 : ℝ)..T, Θ (fun i => s i + t * (a i)⁻¹))) ∧
        (∀ (H : ScalePrice F 4 (by omega)),
          X.price (by omega : 1 < 4) (fun i => ray i (a i)) = some H →
          ∀ (P_prof : Fin 4 → (Fin 4 → ℝ) → ℝ)
            (c_asymp β : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ),
          (∀ (ℓ : Fin 4) (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
            Tendsto (fun N : ℕ =>
              Price.eval (some H) (polyMulKObj F ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
              H.scale * Real.log (N : ℝ)) atTop (𝓝 (P_prof ℓ t))) →
          ContinuousOn (P_prof 0) { t : Fin 4 → ℝ | ∀ j, 0 < t j } →
          (∀ (t t' : Fin 4 → ℝ), (∀ j, 0 < t j) → (∀ j, 0 < t' j) →
            (∀ j, j ≠ 0 → j ≠ 1 → t j = t' j) → c_asymp 0 1 t = c_asymp 0 1 t') →
          (∀ t : Fin 4 → ℝ, (∀ j, 0 < t j) → c_asymp 0 1 t = c_asymp 1 0 t) →
          (∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) → ∀ lam : ℝ, 0 < lam →
            c_asymp 0 1 (fun j => lam * t j) = c_asymp 0 1 t + (H.scale - Price.dist (some H) 0 1) * Real.log lam) →
          (∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
            Tendsto (fun m : ℝ => P_prof 0 (Function.update t 1 m) - Price.dist (some H) 1 0 * Real.log m)
              atTop (𝓝 (c_asymp 1 0 t))) →
          (∀ t : Fin 4 → ℝ, (∀ j, 0 < t j) →
            0 ≤ β 1 0 t ∧ β 1 0 t + β 0 1 t ≤ 1 ∧
            P_prof 0 t ≤ c_asymp 1 0 t + Price.dist (some H) 1 0 *
              Real.log (t 1 + β 1 0 t * ∑ j ∈ (Finset.univ.erase 1).erase 0, t j)) →
          (∀ t : Fin 4 → ℝ, (∀ j, 0 < t j) →
            0 ≤ β 0 1 t ∧ β 0 1 t + β 1 0 t ≤ 1 ∧
            P_prof 1 t ≤ c_asymp 0 1 t + Price.dist (some H) 0 1 *
              Real.log (t 0 + β 0 1 t * ∑ j ∈ (Finset.univ.erase 0).erase 1, t j)) →
          (∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
            c_asymp 0 1 (t ∘ (Equiv.swap (2 : Fin 4) 3)) = c_asymp 0 1 t) →
          let b₂₃ : ℝ := 2 * b ^ 2 / (1 + b)
          let Δ₄ : ℝ := H.scale - (2 + b₂₃)
          let B₂₃ : ℝ := H.scale - 2
          Tendsto (fun ε' : ℝ => G ![ε', ε', 1, 1]) (𝓝[>] (0 : ℝ))
            (𝓝 (c_asymp 0 1 u - 4 * Hk * Real.log 2 + B₂₃ * Real.log (1 + Δ₄ / b₂₃)))) ∧
        (∀ (H : ScalePrice F 4 (by omega)),
          X.price (by omega : 1 < 4) (fun i => ray i (a i)) = some H →
          ∀ (P_prof : Fin 4 → (Fin 4 → ℝ) → ℝ)
            (c_asymp β : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ),
          (∀ (ℓ : Fin 4) (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
            Tendsto (fun N : ℕ =>
              Price.eval (some H) (polyMulKObj F ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
              H.scale * Real.log (N : ℝ)) atTop (𝓝 (P_prof ℓ t))) →
          ContinuousOn (P_prof 2) { t : Fin 4 → ℝ | ∀ j, 0 < t j } →
          (∀ (t t' : Fin 4 → ℝ), (∀ j, 0 < t j) → (∀ j, 0 < t' j) →
            (∀ j, j ≠ 2 → j ≠ 3 → t j = t' j) → c_asymp 2 3 t = c_asymp 2 3 t') →
          (∀ t : Fin 4 → ℝ, (∀ j, 0 < t j) → c_asymp 2 3 t = c_asymp 3 2 t) →
          (∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) → ∀ lam : ℝ, 0 < lam →
            c_asymp 2 3 (fun j => lam * t j) = c_asymp 2 3 t + (H.scale - Price.dist (some H) 2 3) * Real.log lam) →
          (∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
            Tendsto (fun m : ℝ => P_prof 2 (Function.update t 3 m) - Price.dist (some H) 3 2 * Real.log m)
              atTop (𝓝 (c_asymp 3 2 t))) →
          (∀ t : Fin 4 → ℝ, (∀ j, 0 < t j) →
            0 ≤ β 3 2 t ∧ β 3 2 t + β 2 3 t ≤ 1 ∧
            P_prof 2 t ≤ c_asymp 3 2 t + Price.dist (some H) 3 2 *
              Real.log (t 3 + β 3 2 t * ∑ j ∈ (Finset.univ.erase 3).erase 2, t j)) →
          (∀ t : Fin 4 → ℝ, (∀ j, 0 < t j) →
            0 ≤ β 2 3 t ∧ β 2 3 t + β 3 2 t ≤ 1 ∧
            P_prof 3 t ≤ c_asymp 2 3 t + Price.dist (some H) 2 3 *
              Real.log (t 2 + β 2 3 t * ∑ j ∈ (Finset.univ.erase 2).erase 3, t j)) →
          (∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
            c_asymp 2 3 (t ∘ (Equiv.swap (0 : Fin 4) 1)) = c_asymp 2 3 t) →
          let b₀₁ : ℝ := 2 / (1 + b)
          let Δ₄ : ℝ := H.scale - (2 + 2 * b ^ 2 / (1 + b))
          let B₀₁ : ℝ := H.scale - 2 * b
          Tendsto (fun ε' : ℝ => G ![1, 1, ε', ε']) (𝓝[>] (0 : ℝ))
            (𝓝 (c_asymp 2 3 u - 4 * Hk * Real.log 2 + B₀₁ * Real.log (1 + Δ₄ / b₀₁))))) ∧
    -- (2) Arbitrary positive `3`-star `a : Fin 3 → ℝ`
    (∀ (a : Fin 3 → ℝ), (∀ i, 0 < a i) →
      let Hk : ℝ := (∑ i : Fin 3, (a i)⁻¹)⁻¹
      let DkStar : ℝ := (∑ i : Fin 3, a i) - ((3 : ℝ) - 2) ^ 2 * Hk
      let Δ : ℝ := (X.price (by omega : 1 < 3) (fun i => ray i.castSucc (a i))).scale - DkStar
      let u : Fin 3 → ℝ := fun i => 1 - ((3 : ℝ) - 2) * Hk / a i
      let Θ : (Fin 3 → ℝ) → ℝ := fun w =>
        (X.price (by omega : 1 < 3) (fun i => ray i.castSucc (w i)⁻¹)).scale -
          ((∑ i : Fin 3, (w i)⁻¹) - ((3 : ℝ) - 2) ^ 2 * (∑ i : Fin 3, w i)⁻¹)
      ∃ G : (Fin 3 → ℝ) → ℝ,
        (∀ (s : Fin 3 → ℝ), (∀ i, 0 < s i) → ∀ lam : ℝ, 0 < lam →
          G (fun i => lam * s i) = G s - Δ * Real.log lam) ∧
        ContinuousOn G { s : Fin 3 → ℝ | ∀ i, 0 < s i } ∧
        (∀ (s : Fin 3 → ℝ), (∀ i, 0 < s i) → ∀ T : ℝ, 0 ≤ T →
          G (fun i => s i + T * (a i)⁻¹) - G s =
            -(∫ t in (0 : ℝ)..T, Θ (fun i => s i + t * (a i)⁻¹))) ∧
        (∀ (p q r : Fin 3), p ≠ q → p ≠ r → q ≠ r →
          ∀ (H : ScalePrice F 3 (by omega)),
          X.price (by omega : 1 < 3) (fun i => ray i.castSucc (a i)) = some H →
          ∀ (P_prof : Fin 3 → (Fin 3 → ℝ) → ℝ)
            (c_asymp β : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ),
          (∀ (ℓ : Fin 3) (t : Fin 3 → ℝ), (∀ j, 0 < t j) →
            Tendsto (fun N : ℕ =>
              Price.eval (some H) (polyMulKObj F ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
              H.scale * Real.log (N : ℝ)) atTop (𝓝 (P_prof ℓ t))) →
          (∀ (t t' : Fin 3 → ℝ), (∀ j, 0 < t j) → (∀ j, 0 < t' j) →
            (∀ j, j ≠ p → j ≠ q → t j = t' j) → c_asymp p q t = c_asymp p q t') →
          (∀ t : Fin 3 → ℝ, (∀ j, 0 < t j) → c_asymp p q t = c_asymp q p t) →
          (∀ (t : Fin 3 → ℝ), (∀ j, 0 < t j) → ∀ lam : ℝ, 0 < lam →
            c_asymp p q (fun j => lam * t j) = c_asymp p q t + (H.scale - Price.dist (some H) p q) * Real.log lam) →
          (∀ (t : Fin 3 → ℝ), (∀ j, 0 < t j) →
            Tendsto (fun m : ℝ => P_prof p (Function.update t q m) - Price.dist (some H) q p * Real.log m)
              atTop (𝓝 (c_asymp q p t))) →
          (∀ t : Fin 3 → ℝ, (∀ j, 0 < t j) →
            0 ≤ β q p t ∧ β q p t + β p q t ≤ 1 ∧
            P_prof p t ≤ c_asymp q p t + Price.dist (some H) q p *
              Real.log (t q + β q p t * ∑ j ∈ (Finset.univ.erase q).erase p, t j)) →
          (∀ t : Fin 3 → ℝ, (∀ j, 0 < t j) →
            0 ≤ β p q t ∧ β p q t + β q p t ≤ 1 ∧
            P_prof q t ≤ c_asymp p q t + Price.dist (some H) p q *
              Real.log (t p + β p q t * ∑ j ∈ (Finset.univ.erase p).erase q, t j)) →
          let b_S : ℝ := a r * u r
          let B_S : ℝ := H.scale - (a p + a q)
          let Δ_3 : ℝ := H.scale - DkStar
          Tendsto (fun ε' : ℝ => G (fun j => if j = p ∨ j = q then ε' else 1))
            (𝓝[>] (0 : ℝ)) (𝓝 (c_asymp p q u + B_S * Real.log (1 + Δ_3 / b_S))))) := by
  sorry

end SimpleOmega94
