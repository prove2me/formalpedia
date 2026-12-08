-- Prove2me | Theorems.hex_42.hex_3e.Thm_EntPurification_eq_23_local_monotone
-- name    : EntPurification.eq_23_local_monotone
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:21:48.978483+00:00
-- url     : https://prove2.me/theorems/423e454b-dc60-5906-a543-62366c839e3b
-- title:
--   Sec. III, Eq. (23): $I_q$ and $I_c$ are nonincreasing under local operations $\Lambda_A\otimes\Lambda_B$
-- statement:
--   For every bipartite density matrix $\rho$ and TCP maps $\Lambda_A$ of Alice and $\Lambda_B$ of Bob (any finite outputs), $I_q((\Lambda_A\otimes\Lambda_B)(\rho))\le I_q(\rho)$ and $I_c((\Lambda_A\otimes\Lambda_B)(\rho))\le I_c(\rho)$.
--
--   Differences from the source:
--   - encoding: max over local measurements M_A, M_B (Eq. (21)) → Ic: sSup over POVMs with finite outcome sets Fin k, Fin l; reason: the set of values is nonempty and bounded above (by Iq); max vs sup is the attainment question, not used
--   - encoding: finite-dimensional Hilbert spaces H_dA ⊗ H_dB, operators and vectors on them → finite index types A, B; operators Matrix (A × B) (A × B) ℂ (Kronecker order), vectors A × B → ℂ, density matrices WildeQIT.IsDensityOperator, channels Kraus-form WildeQIT.QChannel; reason: every finite-dimensional Hilbert space with a basis is ℂ^A; every TCP map has a Kraus form
--   - encoding: log, S, H, η (base unspecified; bits by the paper's normalization: an EPR pair has Ep = 1) → Real.logb 2, published vnEntropy and binaryEntropy in bits; reason: the paper's values (Ep = 1 on Bell states, Ic = k for k EPR pairs, C₁ = 1 − H) fix base 2
-- source:
--   arXiv:quant-ph/0202044v3, Sec. III, Eq. (23) (Iq nonincreasing under local operations), p. 5

import Mathlib
import Definitions.hex_1b.hex_82.Def_EntPurification_Measures
import Definitions.hex_ef.hex_a6.Def_EntPurification_LOq

/-!
Terhal, Horodecki, Leung, DiVincenzo, *The entanglement of purification*,
arXiv:quant-ph/0202044v3, Sec. III, Eq. (23), p. 5.
-/

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ENNReal

namespace EntPurification

open WildeQIT

/-- **Sec. III, Eq. (23)** (p. 5). The quantum and the classical mutual information are
nonincreasing under local operations `Λ_A ⊗ Λ_B` (TCP maps of Alice and of Bob):
`Iq((Λ_A ⊗ Λ_B)(ρ)) ≤ Iq(ρ)` and `Ic((Λ_A ⊗ Λ_B)(ρ)) ≤ Ic(ρ)`. -/
theorem eq_23_local_monotone {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityOperator ρ)
    {A'' B'' : Type} [Fintype A''] [DecidableEq A''] [Fintype B''] [DecidableEq B'']
    (NA : QChannel A A'') (NB : QChannel B B'') :
    Iq (chanAB NA NB ρ) ≤ Iq ρ ∧ Ic (chanAB NA NB ρ) ≤ Ic ρ := by sorry

end EntPurification
