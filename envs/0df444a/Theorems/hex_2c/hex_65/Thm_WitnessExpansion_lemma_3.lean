-- Prove2me | Theorems.hex_2c.hex_65.Thm_WitnessExpansion_lemma_3
-- name    : WitnessExpansion.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:51:03.559944+00:00
-- url     : https://prove2.me/theorems/2c65697e-2385-5ab7-a11b-817943c58a3b
-- title:
--   Lemma 3 — reduction to a relative unitary
-- statement:
--   For every real $\alpha>0$ and every state $\rho$ on $\mathbb C^d\otimes\mathbb C^d$, $\|\rho\|^\alpha_{\tilde S,U_{\rm loc}(d,d),\alpha}=\mathbb E_U\big[\mathrm{Tr}[(I-S)(I\otimes U)\rho(I\otimes U^\dagger)]^\alpha\big]$ with $U$ Haar distributed on $U(d)$ (C5).
--
--   Differences from the source:
--   - reading: the subscript U ∼ μ_{U_loc(d,d)} in (C5) → U Haar distributed on U(d) (haarProb ⊤ on unitaryGroup (Fin d)); reason: the sentence following (C5) and the proof (C6) say U = U_A†U_B is Haar on U(d); U ↦ I ⊗ U needs U ∈ U(d)
--   - encoding: real-order WE norm (∫_G Tr(U†W̃Uρ)^α dμ_G)^{1/α} (Eq. (8)) → weMomentR / weNormR with Real.rpow; base Re Tr(U†W̃Uρ) ≥ 0 for positive semidefinite seeds and states; reason: same quantity; Real.rpow is only applied to nonnegative bases
--   - encoding: the groups U_diag(d), U_loc(d,d), G_X, M_n as sets of unitaries → Subgroup.closure of that set in U(D); reason: each set is already a group, so the generated subgroup is the set itself
--   - encoding: normalized Haar measure μ_G of the compact group G → haarProb G: Mathlib's Haar measure of the closure Ḡ normalized to mass 1, pushed forward to U(D); reason: every group of the paper is closed, so Ḡ = G; for a finite group it is the uniform average
-- source:
--   arXiv:2606.27105v1, Lemma 3, p. 27

import Mathlib
import Definitions.hex_9c.hex_1d.Def_WitnessExpansion_Entanglement

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion


/-- **Lemma 3** (reduction to a relative unitary), arXiv:2606.27105v1, p. 27. For every real
`α > 0` and every state `ρ` on `ℂ^d ⊗ ℂ^d`,
`‖ρ‖^α_{S̃,U_loc(d,d),α} = E_U[Tr[(I−S)(I⊗U)ρ(I⊗U†)]^α]` with `U` Haar distributed on `U(d)` (C5).
The left side is the Eq. (8) moment `∫_{U_loc} Tr(V†S̃Vρ)^α dμ`. -/
theorem lemma_3 (d : ℕ) (α : ℝ) (hα : 0 < α) (ρ : Matrix (Bip d) (Bip d) ℂ) (hρ : IsState ρ) :
    weMomentR (swapStd d) (localUnitaries d) α ρ =
      ∫ U, (((1 - swapOp d) * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (U : Matrix (Fin d) (Fin d) ℂ)) *
          ρ * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ star (U : Matrix (Fin d) (Fin d) ℂ))).trace.re) ^ α
        ∂(haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ))) := by sorry

end WitnessExpansion
