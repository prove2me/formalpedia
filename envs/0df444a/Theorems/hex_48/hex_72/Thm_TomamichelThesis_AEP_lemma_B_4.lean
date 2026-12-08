-- Prove2me | Theorems.hex_48.hex_72.Thm_TomamichelThesis_AEP_lemma_B_4
-- name    : TomamichelThesis.AEP.lemma_B_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:35:26.618222+00:00
-- url     : https://prove2.me/theorems/48720c76-56f9-504a-9c7b-c3c4098b577f
-- title:
--   Lemma B.4 — data processing of $S_\alpha$ under TP-CPMs for $\alpha\in[0,2]$
-- statement:
--   Let $\alpha\in[0,2]$, let $A,B\in\mathcal P(\mathcal H)$ and let $\mathcal E$ be a TP-CPM. Then $S_\alpha(A\|B)\le S_\alpha(\mathcal E(A)\|\mathcal E(B))$.
--
--   Differences from the source:
--   - generalization: S_1 ≡ S set only when tr A = 1 (p. 94) → at α = 1 the statement is the data-processing inequality of S(A‖B) = tr A(log B − log A) for every A ∈ P(H); reason: for tr A = 1 it is the source statement; for other A the relative entropy is still monotone under TP-CPMs
--   - encoding: finite-dimensional Hilbert space H, operators L(H), P(H), S=(H), S≤(H) → Matrix ι ι ℂ over a finite index type ι; P(H) = PosSemidef; S=(H) = IsNormalized (PSD, trace 1); S≤(H) = IsSubnormalized (PSD, 0 < tr ≤ 1); reason: Lean convention for finite-dimensional systems; same instances
--   - encoding: S(A‖B) = tr A(log B − log A) (thesis sign, minus the conventional relative entropy), binary log → relEnt / renyi / relMin defined with the thesis sign and Real.logb 2; reason: the thesis convention (6.8)-(6.10), restated literally; no change of instance
--   - encoding: entropies with values in [−∞, +∞] (S_α = −∞ when the limit of Def. 6.1 diverges) → EReal-valued entropies; relEnt and renyi (α > 1) are ⊥ when supp ρ ⊄ supp σ, log₂ 0 = ⊥; reason: the values of the limits of Definition 6.1 (p. 93, p. 96 case (1)); same instances
--   - encoding: TP-CPM E ∈ L(L(H), L(H′)) (Definition 2.2) → a ℂ-linear map E : Matrix ι ι ℂ →ₗ Matrix κ κ ℂ with (E ⊗ id_k) positive for every finite auxiliary index type k and tr E(M) = tr M; reason: Definition 2.2 with the thesis standing assumption of finite dimension; same maps
--   - encoding: S_0 as the limit α → 0 → renyi 0 A B = log tr(Π_A B); reason: the value of the continuous extension of (6.9)
-- source:
--   arXiv:1203.2142v2, Lemma B.4, p. 162

import Mathlib
import Definitions.hex_ee.hex_70.Def_TomamichelThesis_AEP_Basic
import Definitions.hex_d6.hex_76.Def_TomamichelThesis_AEP_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Filter Topology

namespace TomamichelThesis.AEP

/-- **Lemma B.4** (Monotonicity of Rényi Entropy; Tomamichel, arXiv:1203.2142v2, p. 162,
PDF 168). Let `α ∈ [0, 2]`, let `A, B ∈ P(H)` and let `E` be a TP-CPM. Then
`S_α(A‖B) ≤ S_α(E(A)‖E(B))`.

At `α = 1`, `S_1 ≡ S` (the relative entropy (6.8)) for every `A ∈ P(H)`. -/
theorem lemma_B_4 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α : ℝ) (hα0 : 0 ≤ α) (hα2 : α ≤ 2)
    (A B : Matrix ι ι ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (hE : IsTPCPM E) :
    renyi α A B ≤ renyi α (E A) (E B) := by sorry

end TomamichelThesis.AEP
