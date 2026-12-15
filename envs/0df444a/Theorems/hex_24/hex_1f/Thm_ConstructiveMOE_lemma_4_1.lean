-- Prove2me | Theorems.hex_24.hex_1f.Thm_ConstructiveMOE_lemma_4_1
-- name    : ConstructiveMOE.lemma_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:09.917461+00:00
-- url     : https://prove2.me/theorems/241fda7d-854d-599e-bf60-09c5a46d39ce
-- title:
--   Lemma 4.1 — $\Phi$ of (1.3) is a channel
-- statement:
--   Section 3 parameters: $k=2^s$ ($s\ge1$), an integer $m\ge1$, an integer $\eta>\sqrt{k(k-1)}$, $L>3$. The map $\Phi$ defined in (1.3) is a channel: it is linear, completely positive ($\Phi\otimes\mathrm{id}_s$ maps positive semidefinite matrices to positive semidefinite matrices for every $s$) and trace preserving.
--
--   Differences from the source:
--   - encoding: generators $a_j=P^jQP^{-j}$ indexed by $j=1,\dots,k$ → indexed by `i : Fin k` with $j=i+1$; reason: Lean convention; same matrices, relabelled index
--   - reading: $R=\sum_{q\in\{-\eta,\dots,\eta\}^r\setminus\{0\}}(T_{A_q}/L)^{2m}$ (3.13) → the sum runs over the integer coordinate vectors $q$ (two $q$ with the same net point $A_q$ each contribute), as printed; reason: follows the display (3.13) literally; the trace bound (3.14) counts $(2\eta+1)^r$ terms, which matches a sum over $q$
--   - encoding: linear maps $M_d(\mathbb C)\to M_k(\mathbb C)$ and their tensor product → functions on matrices; $\Phi\otimes\Phi$ is defined through matrix units, $(\Phi\otimes\Psi)(X)=\sum X_{(a,c),(b,e)}\Phi(E_{ab})\otimes\Psi(E_{ce})$; reason: for linear maps this is the tensor product on all of $M_d\otimes M_d$; same instances
-- source:
--   L. Shou, A. V. Gorshkov, A constructive violation of additivity of minimum output von Neumann entropy, arXiv:2609.23946v2, Lemma 4.1, p. 8

import Mathlib
import Definitions.hex_3c.hex_d9.Def_ConstructiveMOE_Damping

open Matrix

namespace ConstructiveMOE

/-- **Lemma 4.1**, Shou–Gorshkov, arXiv:2609.23946v2, p. 8. Section 3 parameters: `k = 2^s` (`s ≥ 1`),
an integer `m ≥ 1`, an integer `η > √(k(k − 1))` and `L > 3`. The map `Φ` defined in (1.3) is a
channel: linear, completely positive (`Φ ⊗ id_s` maps positive semidefinite matrices to positive
semidefinite matrices for every `s`) and trace preserving. -/
theorem lemma_4_1 (k m η : ℕ) [NeZero k] (L : ℝ) (hk : ∃ s : ℕ, 1 ≤ s ∧ k = 2 ^ s) (hm : 1 ≤ m)
    (hη : Real.sqrt ((k * (k - 1) : ℕ) : ℝ) < (η : ℝ)) (hL : 3 < L) :
    IsChannel (Phi k m η L) := by sorry

end ConstructiveMOE
