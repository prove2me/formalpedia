-- Prove2me | Theorems.hex_27.hex_e3.Thm_RegChannelRenyi_lemma_3_6
-- name    : RegChannelRenyi.lemma_3_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:54:17.579477+00:00
-- url     : https://prove2.me/theorems/27e36d81-6b8d-51a7-95f1-e7d9192d80fa
-- title:
--   Lemma 3.6: C_s(E,F) as a supremum of differences of measured Rényi divergences (43)
-- statement:
--   Let $s\in[0,1)$ and $E,F\in\mathrm{CPTP}(A,B)$. Then $C_s(E,F)=\sup\{D_{\frac1{1-s},M}(E_R(\rho)\|F_R(\sigma))-D_{\frac1{1-s},M}(\rho\|\sigma)\}$ (43), the supremum over finite references $R$ and $\rho,\sigma\in S(AR)$ with $\rho\ll\sigma$ ($D_{1,M}=D_M$ at $s=0$).
--
--   Differences from the source:
--   - encoding: values in [−∞, +∞] → EReal (+∞ = ⊤); reason: Lean convention; same values
--   - encoding: suprema over finite reference systems R of unrestricted dimension and pure inputs |ψ⟩_RA → R = ℂ^{k+1} for k : ℕ and unit vectors ψ on Fin (k+1) × a; reason: every finite-dimensional R is isomorphic to some ℂ^{k+1}; R = 0 contributes nothing
--   - encoding: D_{1/(1−s),M} at s = 0 → D_{1,M} = D_M (measured relative entropy); reason: the paper's α = 1 case of (6)
-- source:
--   Schmitt and Sutter, arXiv:2609.29885v1, Lemma 3.6, p. 6

import Mathlib
import Definitions.hex_2c.hex_8d.Def_RegChannelRenyi_Variational

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology

noncomputable section

namespace RegChannelRenyi

/-- Lemma 3.6 (arXiv:2609.29885v1, p. 6): for `s ∈ [0,1)` and `E, F ∈ CPTP(A,B)`,
`C_s(E,F) = sup_{ρ,σ ∈ S(AR), ρ ≪ σ} D_{1/(1−s),M}(E_R(ρ)‖F_R(σ)) − D_{1/(1−s),M}(ρ‖σ)` (43). -/
theorem lemma_3_6 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (E F : MatrixMap a b ℂ)
    (hE : IsCPTP E) (hF : IsCPTP F) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Cvar E F s = ⨆ (k : ℕ) (ρ : Matrix (Fin (k + 1) × a) (Fin (k + 1) × a) ℂ)
        (σ : Matrix (Fin (k + 1) × a) (Fin (k + 1) × a) ℂ)
        (_ : IsDensity ρ ∧ IsDensity σ ∧ SuppLE ρ σ),
      (measured (1 / (1 - s)) (idTensor (Fin (k + 1)) E ρ) (idTensor (Fin (k + 1)) F σ) -
        measured (1 / (1 - s)) ρ σ) := by sorry

end RegChannelRenyi
