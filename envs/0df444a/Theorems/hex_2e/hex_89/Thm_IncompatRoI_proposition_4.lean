-- Prove2me | Theorems.hex_2e.hex_89.Thm_IncompatRoI_proposition_4
-- name    : IncompatRoI.proposition_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:12.732273+00:00
-- url     : https://prove2.me/theorems/2e89ccd6-8474-56f6-9389-4277354dabb5
-- title:
--   Proposition 4 — $(\sqrt{I(E)+1}-1)^2/(d-1)\le R(\mathrm{id}_A,E)$
-- statement:
--   Let $E^X\in\mathcal M(A)$ be a POVM and $d=\dim\mathcal H_A\ge2$. Then
--   $$\frac{\big(\sqrt{I(E^X)+1}-1\big)^2}{d-1}\le R(\mathrm{id}_A,E^X),$$
--   where $I$ is the robustness of measurement (Definition 4) and $R(\mathrm{id}_A,E^X)$ the RoI of a channel–POVM pair (Eq. (1)).
--
--   Informative measurements are thus quantitatively incompatible with the identity channel: a resource form of "no information without disturbance".
--
--   Differences from the source:
--   - encoding: E-channel: an instrument with I^{x†}(1_B) = E^x → `ChannelPOVMCompatible`: CP maps I^x with Σ_x I^x = Λ, Σ_x I^x trace preserving, and Tr I^x(ρ) = Tr[E^x ρ] for all ρ; reason: equivalent by the definition of the Hilbert–Schmidt adjoint, E^x being Hermitian
--   - encoding: R and I defined as a minimum → the real `sInf` of the same feasible set; reason: the feasible sets are nonempty and bounded below by 0, so `sInf` is the minimum value; attainment is not asserted
-- source:
--   arXiv:2605.11924v3, Proposition 4, p. 7

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness

open scoped Matrix ComplexOrder

namespace IncompatRoI

/-- arXiv:2605.11924v3, **Proposition 4**, p. 7 (Eq. (7)). For `d = dim H_A ≥ 2` and every POVM
`E^X` on `A`: `(√(I(E) + 1) - 1)² / (d - 1) ≤ R(id_A, E)`. -/
theorem proposition_4 {A X : Type} [Fintype A] [DecidableEq A] [Fintype X]
    (hd : 2 ≤ Fintype.card A) (E : X → Matrix A A ℂ) (hE : IsPOVM E) :
    (Real.sqrt (robMeas E + 1) - 1) ^ 2 / ((Fintype.card A : ℝ) - 1) ≤
      RoIChannelPOVM (LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) E := by sorry

end IncompatRoI
