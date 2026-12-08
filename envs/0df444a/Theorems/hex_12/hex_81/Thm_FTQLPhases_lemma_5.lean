-- Prove2me | Theorems.hex_12.hex_81.Thm_FTQLPhases_lemma_5
-- name    : FTQLPhases.lemma_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:55.865746+00:00
-- url     : https://prove2.me/theorems/12818318-2e3e-501a-90e3-257339d241d9
-- title:
--   Lemma 5 — the residual noise of a noisy locally reversible LC circuit is local stochastic with explicit strength (corrected: strict threshold $\tau<(2ez)^{-\gamma(r\ell)^D}/\ell$)
-- statement:
--   On a $D$-dimensional lattice family (at most $z$ nearest neighbours, balls of radius $R$ with $\le\gamma R^D$ sites), let $\Lambda:\Sigma_1\to\Sigma_2$ be an $(r_1,\ell)$ locally reversible LC circuit with reversal circuit $\tilde\Lambda:\Sigma_2\to\Sigma_1$ an $(r_2,\ell)$ LC circuit, $r=\max(r_1,r_2)\ge1$, $\ell\ge1$. Let noise $N_i\in L_\tau$ act before each layer $C_i$, with $0<\tau<(2ez)^{-\gamma(r\ell)^D}/\ell$. Then there is one channel $\tilde N^\Lambda$ with $\Lambda^N(\rho_1)\approx\tilde N^\Lambda\circ\Lambda(\rho_1)$ for all $\rho_1\in\Sigma_1$ (42) and $\tilde N^\Lambda\in L_\eta$ with
--   $$\eta=\frac{(\ell\tau)^{1/\gamma(r\ell)^D}}{(2ez)^{-1}-(\ell\tau)^{1/\gamma(r\ell)^D}}.\qquad(43)$$
--
--   Differences from the source:
--   - encoding: systems of growing size n; ≈ is ‖·‖₁ = 1/Ω(poly(n)) (Eq. (1)) → families indexed by k with n_k = |V_k| qudits; f(k) ≤ C (n_k + 1)^(−c) for constants C, c > 0 and all k; reason: for real-valued quantities a bound for all k with a larger C is the same as a bound for all large n
--   - reading: "for all ρ ∈ Σ, X(ρ) ≈ Y(ρ)" → one pair of decay constants for all ρ ∈ Σ(n) (the sup form of Definition 7); reason: with state-dependent constants the statement says nothing about the family of sets; Definition 7 writes the sup explicitly
--   - reading: gates may add unentangled qudits or trace out qudits (p. 3) → one register of qudit slots per system; added or traced-out qudits are idle slots in a fixed state, reset by local channels; noise acts on every slot; reason: keeps all maps on one Hilbert space per system; adding or discarding a qudit is a local reset channel on an idle slot
--   - reading: range-r gate: supported in a ball of radius ≤ r of a lattice in ℝ^D; z nearest neighbours, balls of ≤ γ(rt)^D sites → region of diameter ≤ r in the site graph (extended graph distance); lattice family with ≤ z neighbours per site and ≤ γR^D sites per ball of radius R ≥ 1; reason: Appendix D (Eq. (D6)) lets one layer spread a support by r; graph and Euclidean distances on a regular lattice agree up to constants absorbed in γ
--   - reading: the gate C̃_{i,α} of the reversal "corresponding" to C_{i,α} → C̃_{i,α} and C_{i,α} act within a common region of range r = max(r₁, r₂); reason: the reversal gate undoes C_{i,α} at its location; this is what bounds the dressed channel (Eq. (41))
--   - correction: τ ≤ (2ez)^(−γ(rℓ)^D)/ℓ → 0 < τ < (2ez)^(−γ(rℓ)^D)/ℓ; reason: at equality the denominator of (43) vanishes and Lemma 8 (applied in Appendix D with ℓτ in place of τ) requires ℓτ < τ₀ strictly; excluded: the single boundary value τ = (2ez)^(−γ(rℓ)^D)/ℓ, where (43) is undefined, and τ = 0
--   - encoding: range r, depth ℓ → r = max(r₁, r₂) ≥ 1 and ℓ ≥ 1 (natural numbers); reason: a circuit of range 0 also has range 1; at rℓ = 0 the printed exponent 1/γ(rℓ)^D is undefined
--   - reading: Λ^N(ρ₁) ≈ Ñ^Λ ∘ Λ(ρ₁) ∀ ρ₁ ∈ Σ₁, Ñ^Λ ∈ L_η with η ≤ (43) → one residual channel family for all ρ₁, in L_η with η equal to the right side of (43) (r, ℓ may depend on n, η then depends on k); reason: L_η is monotone in η, so η = (43) is the strongest form of "η ≤ (43)"; r and ℓ are not assumed bounded in Lemma 5
-- source:
--   C. V. Coane, S. Gu, A. Kubica, Fault Tolerant Quantum Phases of Matter, arXiv:2609.39879v1, Lemma 5, p. 13 (proof in Appendix D)

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_4e.hex_74.Def_FTQLPhases_Lattice
import Definitions.hex_cb.hex_0a.Def_FTQLPhases_Noise
import Definitions.hex_21.hex_28.Def_FTQLPhases_Circuits
import Definitions.hex_ff.hex_02.Def_FTQLPhases_Phases

/-!
Coane, Gu, Kubica, arXiv:2609.39879v1, Lemma 5, p. 13 (proof in Appendix D).
`Λ` is an `(r₁, ℓ)` LC circuit, locally reversible w.r.t. `Σ₁` with reversal gates `rg`
(Eq. (2)); its reversal circuit `Λ̃` is an `(r₂, ℓ)` LC circuit; `r = max(r₁, r₂)`; `Λ : Σ₁ → Σ₂`,
`Λ̃ : Σ₂ → Σ₁`. `r, ℓ` may depend on `n`; `r ≥ 1`, `ℓ ≥ 1` (a range-`0` circuit is also range `1`).
Noise `N_i ∈ L_τ` acts before layer `C_i` (Appendix D, `Λ^N = C_ℓ ∘ N_ℓ ∘ … ∘ C_1 ∘ N_1`).
Correction: the printed hypothesis `τ ≤ (2ez)^{−γ(rℓ)^D}/ℓ` is read with `<` (at equality the
denominator of (43) vanishes and Lemma 8 needs `ℓτ < τ₀`); `τ > 0`. The conclusion has one
residual channel `Ñ^Λ` for all `ρ₁` (uniform `≈`), in `L_η` with `η` the right side of (43).
-/

open Matrix

namespace FTQLPhases

/-- **Lemma 5.** The residual noise of a noisy locally reversible LC circuit is local stochastic:
`Λ^N(ρ₁) ≈ Ñ^Λ ∘ Λ(ρ₁)` for all `ρ₁ ∈ Σ₁` with `Ñ^Λ ∈ L_η`,
`η = (ℓτ)^{1/γ(rℓ)^D} / [(2ez)^{−1} − (ℓτ)^{1/γ(rℓ)^D}]`. -/
theorem lemma_5 {V : ℕ → Type} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)] {d : ℕ} [NeZero d]
    (G : ∀ k, SimpleGraph (V k)) (D z : ℕ) (γ : ℝ) (hlat : IsLatticeFamily G D z γ)
    (S₁ S₂ : ∀ k, Set (Op (V k) d)) (hS₁ : IsConvexStates S₁) (hS₂ : IsConvexStates S₂)
    (ℓ r₁ r₂ : ℕ → ℕ) (Λ : ∀ k, LCCircuit (V k) d (ℓ k))
    (rg : ∀ k i, Fin ((Λ k).m i) → SupOp (Cfg (V k) d) (Cfg (V k) d))
    (rr : ∀ k i, Fin ((Λ k).m i) → Finset (V k))
    (hΛ : ∀ k, (Λ k).IsRange (G k) (r₁ k))
    (hΛt : ∀ k, ((Λ k).reversal (rg k) (rr k)).IsRange (G k) (r₂ k))
    (hrev : IsLocRevWith G ℓ Λ rg rr (fun k => max (r₁ k) (r₂ k)) S₁)
    (hmap₁ : MapsTo (fun k => (Λ k).apply) S₁ S₂)
    (hmap₂ : MapsTo (fun k => ((Λ k).reversal (rg k) (rr k)).apply) S₂ S₁)
    (hℓ : ∀ k, 1 ≤ ℓ k) (hr : ∀ k, 1 ≤ max (r₁ k) (r₂ k))
    (τ : ℝ) (hτ : 0 < τ)
    (hτc : ∀ k, τ < (2 * Real.exp 1 * z) ^ (-(γ * ((max (r₁ k) (r₂ k) * ℓ k : ℕ) : ℝ) ^ D)) / ℓ k)
    (N : ∀ k, Fin (ℓ k) → SupOp (Cfg (V k) d) (Cfg (V k) d))
    (hN : ∀ k i, N k i ∈ LocStoch (V := V k) (d := d) τ) :
    let ex : ℕ → ℝ := fun k => (γ * ((max (r₁ k) (r₂ k) * ℓ k : ℕ) : ℝ) ^ D)⁻¹
    let η : ℕ → ℝ := fun k =>
      ((ℓ k : ℝ) * τ) ^ ex k / ((2 * Real.exp 1 * z)⁻¹ - ((ℓ k : ℝ) * τ) ^ ex k)
    ∃ Nt : ∀ k, SupOp (Cfg (V k) d) (Cfg (V k) d),
      (∀ k, Nt k ∈ LocStoch (V := V k) (d := d) (η k)) ∧
      UnifSmall (famSize V) S₁
        (fun k ρ => trDist ((Λ k).noisyBefore (N k) ρ) (Nt k ((Λ k).apply ρ))) := by sorry

end FTQLPhases
