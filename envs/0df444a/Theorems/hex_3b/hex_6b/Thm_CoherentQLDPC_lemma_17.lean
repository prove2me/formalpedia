-- Prove2me | Theorems.hex_3b.hex_6b.Thm_CoherentQLDPC_lemma_17
-- name    : CoherentQLDPC.lemma_17
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:24.012231+00:00
-- url     : https://prove2.me/theorems/3b6b3e41-7b64-5b75-8c63-b3de79224c98
-- title:
--   Lemma 17 — $\|W_{\mathcal J}\|_\diamond\le\lambda_{\rm MW}^{|J|}$
-- statement:
--   Let $a=2\sin|\eta|$ with $|\eta|\le\pi/2$ and $a\le1$, and $\lambda_{\rm MW}=2^D a^{1/(2r)}$. For a local coherent error of depth $D$ and support bound $r\ge1$, minimum-weight corrections $C_s$ and a compatible collection $\mathcal J$ of connected qubit sets with at least $d$ qubits, let
--   $$W_{\mathcal J}=\sum_{B\subseteq\Lambda}\ \sum_{s\in\Sigma:\ \mathcal J\subseteq\mathcal C_d(B,s)}R_s\circ F_B\circ\mathcal E .$$
--
--   **Lemma 17.** For every nonempty compatible collection $\mathcal J$, with $J=\bigcup_{K\in\mathcal J}K$,
--   $$\|W_{\mathcal J}\|_\diamond\le\lambda_{\rm MW}^{|J|}.$$
--
--   The bound resums all error locations away from $J$ before taking norms, so the contribution of a family of large components decays with their total size.
--
--   Differences from the source:
--   - generalization: gates e^{−iηh} with 1 ≤ |supp h| ≤ r, supports pairwise disjoint within a layer → each location has a designated support S_α (nonempty, |S_α| ≤ r, pairwise disjoint within a layer) on which h_α is supported; H and S_B are built from the S_α; reason: taking S_α = supp h_α gives exactly the paper's class; the arguments use only the sets S_α
--   - generalization: d is the code distance → any natural number d; reason: the proof uses only Lemma 16(2), which does not involve the distance
--   - reading: the standing assumption "Assume a ≤ 1" of Appendix C 5 → hypothesis 2 sin|η| ≤ 1; reason: the lemma is stated under it
--   - reading: C_s a fixed minimum-weight correction → every choice of minimum-weight corrections C_s; reason: the lemma holds for each choice
--   - encoding: logical errors and diamond norms as real numbers → values in [0, ∞] (ℝ≥0∞) and bounds through ENNReal.ofReal; reason: all quantities are finite and nonnegative; no instance changes
-- source:
--   Han, Zhao, Xu, Wang, Liu, Coherent error threshold for quantum LDPC codes, arXiv:2609.20537v1, Lemma 17, eq. (C28), p. 17

import Mathlib
import Definitions.hex_d1.hex_7e.Def_CoherentQLDPC_MinWeight

open Matrix
open scoped ENNReal

namespace CoherentQLDPC

/-- **Lemma 17**, arXiv:2609.20537v1, p. 17. Let `a = 2 sin|η|` with `|η| ≤ π/2` and `a ≤ 1`, and
`λ_MW = 2^D a^{1/(2r)}`. For every choice of minimum-weight corrections and every nonempty
compatible collection `J` of connected qubit sets with at least `d` qubits, with
`J = ⋃_{K ∈ J} K`, `‖W_J‖_⋄ ≤ λ_MW^{|J|}` (C28). -/
theorem lemma_17 {n D r d : ℕ} (hr : 1 ≤ r) (C : StabilizerCode n) (hC : C.IsValid)
    (c : Circuit n D r) (η : ℝ) (hη : |η| ≤ Real.pi / 2) (ha : 2 * Real.sin |η| ≤ 1)
    (Cs : C.Syn → PauliWord n) (hCs : C.IsMWCorrection Cs)
    (J : Finset (Finset (Fin n))) (hJ : J.Nonempty) (hJc : C.IsCompatible d J) :
    dnorm (C.WJ c Cs η d J) ≤
      ENNReal.ofReal (lambdaMW D r (2 * Real.sin |η|) ^ (J.biUnion id).card) := by sorry

end CoherentQLDPC
