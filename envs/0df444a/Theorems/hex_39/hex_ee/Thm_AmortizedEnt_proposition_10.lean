-- Prove2me | Theorems.hex_39.hex_ee.Thm_AmortizedEnt_proposition_10
-- name    : AmortizedEnt.proposition_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:12:46.563655+00:00
-- url     : https://prove2.me/theorems/39ee5e39-c7d6-5289-aeaf-9e5cf4afc505
-- title:
--   Proposition 10 — equality $E_S^A(\mathcal N)=E_S(R;B)_\omega$ when $\omega=\mathcal N(\rho_{RA})$
-- statement:
--   Let $E_S$ be an entanglement measure subadditive with respect to states. If $\mathcal N_{A\to B}$ is teleportation-simulable with associated resource state $\omega_{RB}=\mathcal N_{A\to B}(\rho_{RA})$ for some input state $\rho_{RA}$, then
--   $$E_S^A(\mathcal N)=E_S(R;B)_\omega.$$
--
--   Differences from the source:
--   - encoding: finite-dimensional systems of nonzero dimension; quantum channels (CPTP maps) → finite nonempty index types; channels as finite normalized Kraus families (published WildeQIT.QChannel); reason: the same objects in finite dimension; Nonempty only excludes zero-dimensional spaces, which the paper never uses
--   - reading: an entanglement measure is "any function of a bipartite quantum state" → an EReal-valued function that is finite (≠ ⊤) on states, besides LOCC monotone, zero on product states and non-negative; reason: the paper subtracts its values in (2.1) and treats them as real numbers
--   - encoding: values in [0, +∞] (entanglement quantities, capacities) → EReal; reason: Lean convention; the same values
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, Proposition 10, p. 10 (PDF p. 10)

import Mathlib
import Definitions.hex_3c.hex_bf.Def_AmortizedEnt_EntMeasure
import Definitions.hex_37.hex_b4.Def_AmortizedEnt_Simulation

open Matrix
open scoped Kronecker ComplexOrder

namespace AmortizedEnt

/-- **Proposition 10** (arXiv:1707.07721v3, p. 10, Eq. (2.40)). Let `E_S` be an entanglement measure
subadditive with respect to states. If `N_{A→B}` is teleportation-simulable with associated
resource state `ω_{RB} = N_{A→B}(ρ_{RA})` for some input state `ρ_{RA}`, then
`E_S^A(N) = E_S(R;B)_ω`. -/
theorem proposition_10 {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    [Nonempty B]
    {R : Type} [Fintype R] [DecidableEq R]
    (E : BipFun) (hE : IsEntanglementMeasure E) (hsub : IsSubadditive E)
    (N : WildeQIT.QChannel A B) (ρ : Matrix (R × A) (R × A) ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) (h : IsTeleSimulable N (applyRight N ρ)) :
    amortized E N = E.val (applyRight N ρ) := by sorry

end AmortizedEnt
