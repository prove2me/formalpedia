-- Prove2me | Theorems.hex_02.hex_d7.Thm_BosonAntiConc_lemma_3
-- name    : BosonAntiConc.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:23.790639+00:00
-- url     : https://prove2.me/theorems/02d7c9a5-0171-59eb-b40c-8cb2605c176f
-- title:
--   Lemma 3 — the lowering and raising maps are $U(m)$-intertwiners
-- statement:
--   For every $k\ge1$ and every $U\in U(m)$:
--
--   1. the lowering map $L_k:W_k\to W_{k-1}$ is an intertwiner from $\omega_k$ to $\omega_{k-1}$: $L_k\circ\omega_k(U)=\omega_{k-1}(U)\circ L_k$;
--   2. the raising map $R_k:W_{k-1}\to W_k$ is an intertwiner from $\omega_{k-1}$ to $\omega_k$: $R_k\circ\omega_{k-1}(U)=\omega_k(U)\circ R_k$.
--
--   Equivariance of $L$ and $R$ is what allows Schur's lemma to act on the ladder structure of $\mathcal W$.
--
--   **Formalization Note** `lowerMap m k` and `raiseMap m k` are the paper's $L_{k+1}$ and $R_{k+1}$, so the Lean statement is quantified over $k\in\mathbb N$.
--
--   Differences from the source:
--   - encoding: L_k : W_k → W_{k−1}, R_k : W_{k−1} → W_k for k ≥ 1 → lowerMap m k = L_{k+1}, raiseMap m k = R_{k+1} for k ∈ ℕ; reason: index shift; the paper's k = 0 case involves no W_{−1} and is vacuous
--   - reading: (ii) 'the lowering map satisfy the following equivariance property' → the equivariance of the raising map R_k; reason: slip in the wording of (ii): the displayed identity concerns R_k
--   - generalization: m ≥ 1 modes (implicit) → every m ∈ ℕ, including the degenerate m = 0; reason: all objects are trivial at m = 0; for m ≥ 1 the statement is the source's
-- source:
--   H. Mhiri, H. Thomas, L. Monbroussou, U. Chabaud, Z. Holmes, E. Kashefi, Boson sampling beyond the dilute regime: second moments and anti-concentration, arXiv:2604.14323v1, Section B 2, Lemma 3, p. 22 (Eqs. (B80)–(B83))

import Mathlib
import Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics
import Definitions.hex_62.hex_0b.Def_BosonAntiConc_Fock
import Definitions.hex_56.hex_17.Def_BosonAntiConc_Photonic
import Definitions.hex_62.hex_c4.Def_BosonAntiConc_Irreps
import Definitions.hex_ef.hex_04.Def_BosonAntiConc_Special
open Matrix MeasureTheory Filter Topology Asymptotics

namespace BosonAntiConc

/-- **Lemma 3** (arXiv:2604.14323v1, Lemma 3, p. 22). For every `k ≥ 1` and `U ∈ U(m)`:
(i) the lowering map `L_k : W_k → W_{k−1}` is a `U(m)`-intertwiner, `L_k ∘ ω_k(U) = ω_{k−1}(U) ∘ L_k`;
(ii) the raising map `R_k : W_{k−1} → W_k` is a `U(m)`-intertwiner, `R_k ∘ ω_{k−1}(U) = ω_k(U) ∘ R_k`.
In Lean `lowerMap m k` and `raiseMap m k` are the paper's `L_{k+1}` and `R_{k+1}`. -/
theorem lemma_3 (m k : ℕ) (U : Matrix.unitaryGroup (Fin m) ℂ) :
    lowerMap m k ∘ₗ omegaU m (k + 1) U = omegaU m k U ∘ₗ lowerMap m k ∧
    raiseMap m k ∘ₗ omegaU m k U = omegaU m (k + 1) U ∘ₗ raiseMap m k := by sorry

end BosonAntiConc
