-- Prove2me | Theorems.hex_23.hex_da.Thm_MeloNoisyFermion_lemma_3
-- name    : MeloNoisyFermion.lemma_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:23:04.057415+00:00
-- url     : https://prove2.me/theorems/23dac5d8-cbe1-51d1-bc9b-51c014fad29d
-- title:
--   Lemma 3 — the extreme points of $\bar S_1=\operatorname{conv}\{\varrho_1(\lambda)\}$ are the states $\varphi_1(x)$
-- statement:
--   Let $\bar S_1=\operatorname{conv}\{\varrho_1(\lambda):\lambda\in[-1,1]^4\}$, with $\varrho_1(\lambda)=\frac12(\varrho_{M_1(\lambda)}+\varrho_{M_1(-\lambda)})$. The extreme points of $\bar S_1$ are exactly the states $\varphi_1(x)=\frac12(|x\rangle\langle x|+|\neg x\rangle\langle\neg x|)$, $x\in\{0,1\}^4$, where $|x\rangle\langle x|=\prod_{k=1}^4\frac12(I+(-1)^{x_k}ic_{2k-1}c_{2k})$ and $\neg x$ is the bitwise negation of $x$.
--
--   Differences from the source:
--   - encoding: |x⟩, the joint eigenvector of i c_{2k−1} c_{2k} with eigenvalue (−1)^{x_k} → the projector |x⟩⟨x| = ∏_k (I + (−1)^{x_k} i c_{2k−1} c_{2k})/2 (bit 0 ↔ +1, as on p. 13); reason: φ_1(x) only involves the projectors, which fix the vectors up to phase
--   - encoding: extreme points of S̄1 → Set.extremePoints ℝ in the real vector space of 16 × 16 complex matrices; reason: convexity is real convexity of operators
--   - encoding: abstract Majorana operators c_1, ..., c_2m on the 2^m-dimensional Fock space (C_2m) → the Jordan–Wigner matrices FermiCap.Gaussian.majorana m (j − 1) on Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ (paper index j ↦ 0-based j − 1); reason: every Hermitian family with {c_j, c_k} = 2δ_jk I on ℂ^{2^m} is unitarily equivalent to this one (footnote ∥, p. 3), and every notion used (parity, Gaussian states, correlation matrix, Λ, trace norm, positivity) is invariant under that unitary; no instance is added or lost
-- source:
--   de Melo, Ćwikliński, Terhal, The Power of Noisy Fermionic Quantum Computation, arXiv:1208.5334v3, Lemma 3, p. 14

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_66.hex_0d.Def_MeloNoisyFermion_Basic
import Definitions.hex_82.hex_3a.Def_MeloNoisyFermion_A8

open Matrix
open scoped ComplexOrder Kronecker

namespace MeloNoisyFermion

open FermiCap.Gaussian

/-- **Lemma 3** (arXiv:1208.5334v3, pp. 14–15): the extreme points of
`S̄1 = conv{ρ_1(λ) : λ ∈ [−1, 1]^4}` are exactly the states `φ_1(x) = (|x⟩⟨x| + |¬x⟩⟨¬x|)/2`,
`x ∈ {0, 1}^4`. -/
theorem lemma_3 :
    Set.extremePoints ℝ (convexHull ℝ (Set.range fun lam : {lam : Fin 4 → ℝ // ∀ k, |lam k| ≤ 1} =>
        rhoType 0 lam.1)) = Set.range (phiType 0) := by sorry

end MeloNoisyFermion
