-- Prove2me | Theorems.hex_3e.hex_e8.Thm_GaussConstCopies_lemma_5_1
-- name    : GaussConstCopies.lemma_5_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:56:34.442735+00:00
-- url     : https://prove2.me/theorems/3ee80e98-f947-5bb0-a3f0-5ba8929387cc
-- title:
--   Lemma 5.1 — $\psi\in G_m\iff\Lambda|\psi\rangle^{\otimes2}=0\iff p(\psi)=1$ (no parity assumption)
-- statement:
--   For every number of modes $m$ and every pure state $\psi$ on the $m$-mode fermionic Fock space $H_m$ (no fixed-parity assumption), the following are equivalent:
--
--   1. $\psi$ is a pure fermionic Gaussian state, $\psi\in G_m$;
--   2. $\Lambda|\psi\rangle^{\otimes2}=0$, where $\Lambda=\sum_{j=1}^{2m}c_j\otimes c_j$;
--   3. $p(\psi)=1$, where $P$ is the orthogonal projection onto $\ker\Lambda$.
--
--   Differences from the source:
--   - encoding: fermionic Fock space F_∧(ℂ^m) with Majoranas c_1, …, c_{2m} → Jordan–Wigner model ℓ²({0,1}^m) with the published FermiCap.Gaussian.majorana m p, p = 0, …, 2m−1 (c_{2k−1}, c_{2k} ↦ p = 2k−2, 2k−1); reason: the identification of p. 10; 0-based indices only relabel
--   - encoding: G_m = G⁺_m ∪ G⁻_m, the Gaussian-unitary orbits of standard basis states (p. 10) → Gf m: unit vectors U|x⟩, U unitary with U c_j U† = Σ_k R_kj c_k for some R ∈ SO(2m), x ∈ {0,1}^m; reason: the paper's description of G_m; global phases are included because such U are determined only up to a phase
--   - encoding: pure states ψ ∈ P(H) → unit vectors ψ (‖ψ‖ = 1); reason: every quantity in the statement is invariant under a global phase, so it depends only on the ray
-- source:
--   Briët, Castro-Silva, Walter, Witteveen, arXiv:2610.06794v2, Lemma 5.1, p. 10

import Definitions.hex_32.hex_05.Def_GaussConstCopies_Fermion
import Definitions.hex_9f.hex_da.Def_GaussConstCopies_TwoCopyTest

namespace GaussConstCopies

/-- **Lemma 5.1** (arXiv:2610.06794v2, Lemma 5.1, p. 10). For every number of modes `m` and every
pure state `ψ` on the fermionic Fock space `H_m` (no parity assumption), the following are
equivalent: (i) `ψ ∈ G_m`; (ii) `Λ |ψ⟩^{⊗2} = 0`; (iii) `p(ψ) = 1`, where `P` is the projection onto
`ker Λ`. -/
theorem lemma_5_1 (m : ℕ) (ψ : FockF m) (hψ : ‖ψ‖ = 1) :
    (ψ ∈ Gf m ↔ (lamF m).mulVec (fun x => tensorVec ψ ψ x) = 0) ∧
      ((lamF m).mulVec (fun x => tensorVec ψ ψ x) = 0 ↔ pAcc (PF m) ψ = 1) := by sorry

end GaussConstCopies
