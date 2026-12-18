-- Prove2me | Theorems.hex_1d.hex_2d.Thm_BosonAntiConc_proposition_9
-- name    : BosonAntiConc.proposition_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:23.85249+00:00
-- url     : https://prove2.me/theorems/1d2d72e8-df58-5cb2-80f7-e6f3518d9267
-- title:
--   Proposition 9 — $\sum_R g_{n-k}(|R\rangle\langle R|)$ in closed form
-- statement:
--   For $0\le k\le n$,
--   $$\sum_{R\in\Phi_m^n}g_{n-k}\big(|R\rangle\langle R|\big)=|\Phi_m^n|\,\frac{n!\,k!}{(n-k)!}\,\frac{\big(n-k+\frac{m+1}{2}\big)_k}{\big(\frac{m+1}{2}\big)_k},$$
--   with real Pochhammer symbols $(x)_k=x(x+1)\cdots(x+k-1)$.
--
--   Summing the purities over all output patterns is the step that turns the second moment into the closed form of $P_2(m,n)$.
--
--   Differences from the source:
--   - generalization: m ≥ 1 modes (implicit) → every m ∈ ℕ, including the degenerate m = 0; reason: at m = 0 both sides are 1 (n = 0) or 0 (n > 0, Φ empty); for m ≥ 1 the statement is the source's
-- source:
--   H. Mhiri, H. Thomas, L. Monbroussou, U. Chabaud, Z. Holmes, E. Kashefi, Boson sampling beyond the dilute regime: second moments and anti-concentration, arXiv:2604.14323v1, Section C 3, Proposition 9, p. 39 (Eq. (C101))

import Mathlib
import Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics
import Definitions.hex_62.hex_0b.Def_BosonAntiConc_Fock
import Definitions.hex_56.hex_17.Def_BosonAntiConc_Photonic
import Definitions.hex_62.hex_c4.Def_BosonAntiConc_Irreps
import Definitions.hex_ef.hex_04.Def_BosonAntiConc_Special
open Matrix MeasureTheory Filter Topology Asymptotics

namespace BosonAntiConc

/-- **Proposition 9** (arXiv:2604.14323v1, Proposition 9, p. 39). For `0 ≤ k ≤ n`,
`Σ_{R ∈ Φ_m^n} g_{n−k}(|R⟩⟨R|) = |Φ_m^n| · n! k!/(n−k)! · (n − k + (m+1)/2)_k / ((m+1)/2)_k`,
with real Pochhammer symbols. -/
theorem proposition_9 (m n k : ℕ) (hk : k ≤ n) :
    ∑ R : Cfg m n, gk m n (n - k) (fockProj R) =
      (((Fintype.card (Cfg m n) : ℝ) * (n.factorial : ℝ) * (k.factorial : ℝ) /
          ((n - k).factorial : ℝ) *
          poch ((n : ℝ) - k + ((m : ℝ) + 1) / 2) k / poch (((m : ℝ) + 1) / 2) k : ℝ) : ℂ) := by sorry

end BosonAntiConc
