-- Prove2me | Theorems.hex_11.hex_cc.Thm_TomamichelThesis_AEP_lemma_B_5
-- name    : TomamichelThesis.AEP.lemma_B_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:35:13.805566+00:00
-- url     : https://prove2.me/theorems/11cc27fa-6f26-5a8e-887a-62fea183aa36
-- title:
--   Lemma B.5 — duality $H_\alpha(A|B)_\rho+H_{2-\alpha}(A|C)_\rho=0$ for pure sub-normalized $\rho_{ABC}$
-- statement:
--   Let $\rho\in\mathcal S_\le(\mathcal H_{ABC})$ be pure, i.e. $\rho=|\theta\rangle\langle\theta|$ with $0<\|\theta\|^2\le1$, and $\alpha\in[0,1)\cup(1,2]$. Then $H_\alpha(A|B)_\rho+H_{2-\alpha}(A|C)_\rho=0$, where $H_\alpha(A|B)_\rho=S_\alpha(\rho_{AB}\|1_A\otimes\rho_B)$.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert space H, operators L(H), P(H), S=(H), S≤(H) → Matrix ι ι ℂ over a finite index type ι; P(H) = PosSemidef; S=(H) = IsNormalized (PSD, trace 1); S≤(H) = IsSubnormalized (PSD, 0 < tr ≤ 1); reason: Lean convention for finite-dimensional systems; same instances
--   - encoding: pure ρ ∈ S≤(H_ABC) → ρ = |θ⟩⟨θ| (pureOp θ) for θ : a × b × c → ℂ with 0 < ∑‖θ‖² ≤ 1; reason: a rank-one positive operator with 0 < tr ≤ 1 is exactly |θ⟩⟨θ| with 0 < ‖θ‖² ≤ 1
--   - encoding: S(A‖B) = tr A(log B − log A) (thesis sign, minus the conventional relative entropy), binary log → relEnt / renyi / relMin defined with the thesis sign and Real.logb 2; reason: the thesis convention (6.8)-(6.10), restated literally; no change of instance
--   - encoding: entropies with values in [−∞, +∞] (S_α = −∞ when the limit of Def. 6.1 diverges) → EReal-valued entropies; relEnt and renyi (α > 1) are ⊥ when supp ρ ⊄ supp σ, log₂ 0 = ⊥; reason: the values of the limits of Definition 6.1 (p. 93, p. 96 case (1)); same instances
--   - encoding: S_0 as the limit α → 0 → renyi 0 A B = log tr(Π_A B); reason: the value of the continuous extension of (6.9)
-- source:
--   arXiv:1203.2142v2, Lemma B.5, p. 162

import Mathlib
import Definitions.hex_ee.hex_70.Def_TomamichelThesis_AEP_Basic
import Definitions.hex_d6.hex_76.Def_TomamichelThesis_AEP_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Filter Topology

namespace TomamichelThesis.AEP

/-- **Lemma B.5** (Tomamichel, arXiv:1203.2142v2, p. 162, PDF 168). Let `ρ ∈ S≤(H_ABC)` be pure
and `α ∈ [0, 1) ∪ (1, 2]`. Then `H_α(A|B)_ρ + H_{2−α}(A|C)_ρ = 0`.

A pure `ρ ∈ S≤(H_ABC)` is `ρ = |θ⟩⟨θ|` with `0 < ‖θ‖² ≤ 1`; `H_α(A|B)_ρ = S_α(ρ_AB‖1_A ⊗ ρ_B)`
(p. 162). -/
theorem lemma_B_5 {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c]
    (θ : a × b × c → ℂ) (hθ0 : 0 < ∑ x, ‖θ x‖ ^ 2) (hθ1 : ∑ x, ‖θ x‖ ^ 2 ≤ 1)
    (α : ℝ) (hα0 : 0 ≤ α) (hα2 : α ≤ 2) (hα1 : α ≠ 1) :
    condRenyi α (margAB (TomamichelThesis.PurDist.pureOp θ)) + condRenyi (2 - α) (margAC (TomamichelThesis.PurDist.pureOp θ)) = 0 := by sorry

end TomamichelThesis.AEP
