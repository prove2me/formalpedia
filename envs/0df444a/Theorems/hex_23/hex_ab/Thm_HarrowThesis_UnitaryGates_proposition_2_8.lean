-- Prove2me | Theorems.hex_23.hex_ab.Thm_HarrowThesis_UnitaryGates_proposition_2_8
-- name    : HarrowThesis.UnitaryGates.proposition_2_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:41:12.015482+00:00
-- url     : https://prove2.me/theorems/23ab68c7-e35c-5a97-91c2-919803090531
-- title:
--   Proposition 2.8 — $C^E_\to(U)\le2\log d$ and $C^E_\leftarrow(U)\le2\log d$ for $U\in\mathcal U_{d\times d}$
-- statement:
--   If $U\in\mathcal U_{d\times d}$ is a unitary on $\mathbb C^d\otimes\mathbb C^d$, then its entanglement-assisted forward and backward classical capacities satisfy $C^E_\to(U)\le2\log d$ and $C^E_\leftarrow(U)\le2\log d$ (logarithm base 2), where $C^E_\to(U)=\max\{C_1:\langle U\rangle+\infty[qq]\ge C_1[c\to c]\}$ and $C^E_\leftarrow(U)$ likewise with $[c\leftarrow c]$.
--
--   Differences from the source:
--   - encoding: U ∈ U_{d×d} → a unitary on ℂ^{Fin d × Fin d} with d ≥ 1 ([NeZero d]); reason: U_{d×d} is the unitary group of ℂ^d ⊗ ℂ^d; d = 0 has no states
--   - reading: ⟨U⟩ ≥ β in the sense of Definitions 1.16 and 1.18 → AsymRes.Ge of the Chapter 1 draft, duplicated here: integer k ≥ 1; a protocol on any rearrangement of the depth-ℓ list; η-validity required for every input state extending the test state; ⟨U⟩ = (U^{⊗n})_n without test state; reason: same readings as the Chapter 1 mission (recorded there); duplicated because drafts cannot import drafts
--   - reading: ∞[qq] (unlimited entanglement) in (C₁, 0, −∞) ∈ CCE(U) → ⟨U⟩ + R[qq] ≥ C[c → c] for some finite R > 0; reason: the thesis never defines ∞ as a rate; as in DHW05 and the uses on p. 20 ("[q → q] + ∞[qq] ≥ 2R[c → c]") and p. 74 ("max{C : ⟨U⟩ + ∞[qq] ≥ C[c → c]} =: C^E_→(U)"), it means entanglement is consumed at some finite rate
--   - reading: C^E_→(U) := max{C₁ : (C₁, 0, −∞) ∈ CCE(U)} and C^E_←(U) likewise (p. 61) → supremum in EReal of {0} ∪ {C > 0 : ∃ R > 0, ⟨U⟩ + R[qq] ≥ C[c → c]} (resp. [c ← c]); reason: the maximum exists (closedness, p. 61) and equals the supremum; C₁ = 0 is always achievable; EReal has no junk value
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Proposition 2.8, p. 62

import Mathlib
import Definitions.hex_28.hex_25.Def_HarrowThesis_UnitaryGates_Capacities

open scoped Matrix ComplexOrder ComplexConjugate Kronecker

namespace HarrowThesis.UnitaryGates

/-- **Proposition 2.8**, Harrow, arXiv:quant-ph/0512255v1, p. 62. If `U ∈ U_{d×d}` (a unitary on
`ℂ^d ⊗ ℂ^d`), then `C^E_→(U) ≤ 2 log d` and `C^E_←(U) ≤ 2 log d`. -/
theorem proposition_2_8 {d : ℕ} [NeZero d] (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) :
    capEFwd U ≤ ((2 * Real.logb 2 d : ℝ) : EReal) ∧
    capEBwd U ≤ ((2 * Real.logb 2 d : ℝ) : EReal) := by sorry

end HarrowThesis.UnitaryGates
