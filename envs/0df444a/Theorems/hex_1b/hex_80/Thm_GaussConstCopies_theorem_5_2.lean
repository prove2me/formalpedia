-- Prove2me | Theorems.hex_1b.hex_80.Thm_GaussConstCopies_theorem_5_2
-- name    : GaussConstCopies.theorem_5_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:01.959483+00:00
-- url     : https://prove2.me/theorems/1b80a121-fbc0-5d28-9efe-da3fcdd78bb4
-- title:
--   Theorem 5.2 — fermionic robustness: $p(\psi)\ge1-\tau\Rightarrow F_{G_m}(\psi)^2\ge1-8\tau$
-- statement:
--   For every number of fermionic modes $m$, every pure state $\psi\in P(H_m)$ and every real $\tau$: if the two-copy test $P=\mathrm{proj}\ker\Lambda$, $\Lambda=\sum_jc_j\otimes c_j$, accepts with probability $p(\psi)\ge1-\tau$, then
--   $$F_{G_m}(\psi)^2=\Big(\sup_{\phi\in G_m}|\langle\phi|\psi\rangle|\Big)^2\ \ge\ 1-8\tau .$$
--   The constant is $C_{7/12}=1/(1-\tfrac78)=8$.
--
--   Differences from the source:
--   - encoding: fermionic Fock space F_∧(ℂ^m) with Majoranas c_1, …, c_{2m} → Jordan–Wigner model ℓ²({0,1}^m) with the published FermiCap.Gaussian.majorana m p, p = 0, …, 2m−1 (c_{2k−1}, c_{2k} ↦ p = 2k−2, 2k−1); reason: the identification of p. 10; 0-based indices only relabel
--   - encoding: G_m = G⁺_m ∪ G⁻_m, the Gaussian-unitary orbits of standard basis states (p. 10) → Gf m: unit vectors U|x⟩, U unitary with U c_j U† = Σ_k R_kj c_k for some R ∈ SO(2m), x ∈ {0,1}^m; reason: the paper's description of G_m; global phases are included because such U are determined only up to a phase
--   - encoding: pure states ψ ∈ P(H) → unit vectors ψ (‖ψ‖ = 1); reason: every quantity in the statement is invariant under a global phase, so it depends only on the ray
-- source:
--   Briët, Castro-Silva, Walter, Witteveen, arXiv:2610.06794v2, Theorem 5.2, p. 11

import Definitions.hex_32.hex_05.Def_GaussConstCopies_Fermion
import Definitions.hex_9f.hex_da.Def_GaussConstCopies_TwoCopyTest

namespace GaussConstCopies

/-- **Theorem 5.2** (arXiv:2610.06794v2, Theorem 5.2, p. 11). For every number of fermionic modes
`m`, every pure state `ψ ∈ P(H_m)` and every `τ`: if `p(ψ) ≥ 1 − τ` for the two-copy test
`P = proj(ker Λ)`, then `F_{G_m}(ψ)² ≥ 1 − 8τ`. -/
theorem theorem_5_2 (m : ℕ) (ψ : FockF m) (hψ : ‖ψ‖ = 1) (τ : ℝ)
    (h : 1 - τ ≤ pAcc (PF m) ψ) :
    1 - 8 * τ ≤ fid (Gf m) ψ ^ 2 := by sorry

end GaussConstCopies
