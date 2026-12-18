-- Prove2me | Theorems.hex_3a.hex_da.Thm_OptLindbladSim_lemma_A_1
-- name    : OptLindbladSim.lemma_A_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:58:40.333341+00:00
-- url     : https://prove2.me/theorems/3adab8f7-3dcd-58fd-bfd1-b63e5da14e61
-- title:
--   Lemma A.1 — p(S_11(0)) = 0, ‖S_11(0)‖ ≤ 1, Δ = Δ_1 + Δ_0, ‖(Δ_1)_kj‖ ≤ √θ d^{k−j−1}, ‖(Δ_0)_kj‖ ≤ θd^{k−j−1}, ‖(Δ_0)_jj‖ ≤ 1 − d ≤ θ
-- statement:
--   Let $J\ge1$, $\delta\ge0$, $\alpha_H,\alpha_B>0$ with $\alpha\delta\le1/2$, and let $(U_H,U_B)$ satisfy (4)-(5). For the transducer $S$ of (65), $S_{11}(0)$, $\Delta=S_{11}-S_{11}(0)$, $\Delta_0,\Delta_1$ of (147), $\mu=\kappa^2+\beta^2$, $d=(1-\mu)/(1+\mu)$, $\theta=1-d^2$: $p(S_{11}(0))=0$ and $\|S_{11}(0)\|\le1$ (149); $\Delta=\Delta_1+\Delta_0$ (150); for $k>j$, $\|(\Delta_1)_{kj}\|\le\sqrt\theta\,d^{k-j-1}$ (151) and $\|(\Delta_0)_{kj}\|\le\theta d^{k-j-1}$; and for every $j$, $\|(\Delta_0)_{jj}\|\le1-d\le\theta$ (152).
--
--   Differences from the source:
--   - generalization: H_S = (ℂ²)^{⊗s}, ancilla registers A_H, A_B of qubits with |0⟩ = |0…0⟩ → arbitrary finite index types ι, AH, AB with distinguished basis states oH, oB; reason: the argument never uses the qubit structure; the qubit registers are the instance ι = Bits s, AH = Bits a_H, AB = Bits a_B
--   - encoding: δ = t/J, a time step (t ≥ 0) → a real parameter δ ≥ 0; reason: every δ ≥ 0 is t/J for t = Jδ ≥ 0; the item states no bound on δ beyond the one printed
--   - encoding: the block maps (Δ_s)_kj : K_j → K_k → blkKJ (Δ_s) k j = Π_k Δ_s Π_j as an operator on K (zero off K_j → K_k), with its operator norm; reason: extending by zero does not change the norm
-- source:
--   Chen, Gao, Wang, Zhou, Query-Optimal and Gate-Efficient Lindbladian Simulation, arXiv:2609.18757v2, Lemma A.1, p. 48

import Definitions.hex_49.hex_aa.Def_OptLindbladSim_PrivateBlock
import Definitions.hex_16.hex_a4.Def_OptLindbladSim_Polynomials

set_option autoImplicit false
set_option synthInstance.maxSize 4096
open scoped Matrix ComplexConjugate ComplexOrder

namespace OptLindbladSim

open LindbladQueryOptimal.Simulation

/-- Lemma A.1 (Bounds for `S_11(0)`, `Δ_0` and `Δ_1`), arXiv:2609.18757v2, p. 48: if `αδ ≤ 1/2`,
then `p(S_11(0)) = 0`, `‖S_11(0)‖ ≤ 1` (149), `Δ = Δ_1 + Δ_0` (150), and for `k > j`,
`‖(Δ_1)_kj‖ ≤ √θ d^{k−j−1}` (151), `‖(Δ_0)_kj‖ ≤ θ d^{k−j−1}`, and `‖(Δ_0)_jj‖ ≤ 1 − d ≤ θ` (152). -/
theorem lemma_A_1 {AH AB ι : Type} [Fintype AH] [Fintype AB] [Fintype ι]
    [DecidableEq AH] [DecidableEq AB] [DecidableEq ι] {m : ℕ} (J : ℕ) (hJ : 1 ≤ J)
    (oH : AH) (oB : AB) (δ αH αB : ℝ) (hδ : 0 ≤ δ) (hαH : 0 < αH) (hαB : 0 < αB)
    (hαδ : alphaTot αH αB * δ ≤ 1 / 2)
    (H : Op ι) (L : Fin m → Op ι) (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι))
    (hUH : IsHermBlockEnc oH αH UH H) (hUB : IsJumpEnc oB αB UB L) :
    Polynomial.aeval (S11zero J oH oB UH UB) pPoly = 0 ∧
    spectral (S11zero J oH oB UH UB) ≤ 1 ∧
    Delta J oH oB δ αH αB UH UB =
      Delta1 J oH oB δ αH αB UH UB + Delta0 J oH oB δ αH αB UH UB ∧
    (∀ j k : Fin J, j < k →
      spectral (blkKJ (Delta1 J oH oB δ αH αB UH UB) k j) ≤
          Real.sqrt (thetaP (muP (kappa δ αH) (betaP δ αB))) *
            dP (muP (kappa δ αH) (betaP δ αB)) ^ (k.val - j.val - 1) ∧
      spectral (blkKJ (Delta0 J oH oB δ αH αB UH UB) k j) ≤
          thetaP (muP (kappa δ αH) (betaP δ αB)) *
            dP (muP (kappa δ αH) (betaP δ αB)) ^ (k.val - j.val - 1)) ∧
    ∀ j : Fin J,
      spectral (blkKJ (Delta0 J oH oB δ αH αB UH UB) j j) ≤
          1 - dP (muP (kappa δ αH) (betaP δ αB)) ∧
      1 - dP (muP (kappa δ αH) (betaP δ αB)) ≤ thetaP (muP (kappa δ αH) (betaP δ αB)) := by sorry

end OptLindbladSim
