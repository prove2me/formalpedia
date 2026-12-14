-- Prove2me | Theorems.hex_20.hex_b8.Thm_XiaoAffineDiag_proposition_5
-- name    : XiaoAffineDiag.proposition_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:41.177419+00:00
-- url     : https://prove2.me/theorems/20b8f249-558b-5dc7-ba47-79cd1f1e4b3a
-- title:
--   Proposition 5 — $UPU^\dagger\in\mathcal{XD}^{(\ell-1)}_n$ and commutators in $\mathcal D^{(\ell-2)}_n$ ($\ell\ge2$)
-- statement:
--   Let $\ell\ge2$. For every $U\in\mathcal{AD}^{(\ell)}_n$ and $P\in\mathcal P_n$, the propagated error $UPU^\dagger$ lies in $\mathcal{XD}^{(\ell-1)}_n=\{D\,X(a):D\in\mathcal D^{(\ell-1)}_n\}$. For all $E_1,E_2\in\mathcal{XD}^{(\ell-1)}_n$, the group commutator $E_1E_2E_1^{-1}E_2^{-1}$ lies in $\mathcal D^{(\ell-2)}_n$, where $\mathcal D^{(0)}_n=\{e^{i\phi}I_n\}$ is the group of global phases. In particular this holds for any two propagated errors, through the same or through different $\mathcal{AD}^{(\ell)}$ circuits.
--
--   Differences from the source:
--   - generalization: the commutator of any two propagated errors $UPU^\dagger$ → the commutator of any two elements of $\mathcal{XD}^{(\ell-1)}_n$; reason: the proof (S19) shows exactly this, and propagated errors are elements of $\mathcal{XD}^{(\ell-1)}_n$ by the first clause
--   - encoding: $U^\dagger$, $E^{-1}$ → the inverse in the unitary group; reason: equal to the adjoint for unitaries
-- source:
--   Xiao, Hangleiter, Bonilla Ataides, Mehta, Menon, Lukin, Gullans, Efficient fidelity simulation of high-rate magic distillation circuits, arXiv:2610.03605v1, Proposition 5, SM p. 5 (PDF p. 12)

import Mathlib
import Definitions.hex_e2.hex_ea.Def_XiaoAffineDiag_PauliString
import Definitions.hex_25.hex_c8.Def_XiaoAffineDiag_cliffordLevel
import Definitions.hex_a9.hex_64.Def_XiaoAffineDiag_adGroup

open Matrix

namespace XiaoAffineDiag

/-- **Proposition 5** (arXiv:2610.03605v1, SM p. 5, PDF p. 12). Let `ℓ ≥ 2`. Every propagated
error `U P U†` with `U ∈ AD(ℓ)_n` and `P ∈ P_n` lies in `XD(ℓ−1)_n = {D X(a) : D ∈ D(ℓ−1)_n}`, and
the group commutator `E₁ E₂ E₁⁻¹ E₂⁻¹` of any two elements of `XD(ℓ−1)_n` (in particular of any two
propagated errors, through the same or different `AD(ℓ)` circuits) lies in `D(ℓ−2)_n`, where
`D(0)_n` is the group of global phases. -/
theorem proposition_5 (n ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    (∀ U ∈ adGroup n ℓ, ∀ P ∈ pauliGroup n, U * P * U⁻¹ ∈ xdLevel n (ℓ - 1)) ∧
    (∀ E₁ ∈ xdLevel n (ℓ - 1), ∀ E₂ ∈ xdLevel n (ℓ - 1),
      E₁ * E₂ * E₁⁻¹ * E₂⁻¹ ∈ diagLevel n (ℓ - 2)) := by sorry

end XiaoAffineDiag
