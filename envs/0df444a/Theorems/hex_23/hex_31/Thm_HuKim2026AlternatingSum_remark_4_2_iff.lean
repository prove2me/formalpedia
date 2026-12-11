-- Prove2me | Theorems.hex_23.hex_31.Thm_HuKim2026AlternatingSum_remark_4_2_iff
-- name    : HuKim2026AlternatingSum.remark_4_2_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:54:10.089292+00:00
-- url     : https://prove2.me/theorems/23312940-2255-50dc-a966-7159674603f8
-- title:
--   Remark 4.2: if Lambda(f) is nonzero, the limit exists exactly when the parity is eventually constant
-- statement:
--   If Lambda(f) is nonzero and m_j tends to 0 in Q_p, then S_{m_j}(f) converges in Q_p if and only if m_j is eventually always odd or eventually always even.
-- source:
--   S. Hu and M.-S. Kim, Two endpoints of an alternating sum, arXiv:2612.13144 (2026), Section 4, Remark 4.2

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib

namespace HuKim2026AlternatingSum

open Polynomial Finset Filter Topology

theorem remark_4_2_iff (p : ℕ) [Fact p.Prime] (f : ℚ[X]) (hf : Lam f ≠ 0) (m : ℕ → ℕ)
    (hm : Tendsto (fun j => ((m j : ℕ) : ℚ_[p])) atTop (𝓝 0)) :
    (∃ L : ℚ_[p], Tendsto (fun j => ((S (m j) f : ℚ) : ℚ_[p])) atTop (𝓝 L)) ↔
      ((∀ᶠ j in atTop, Odd (m j)) ∨ (∀ᶠ j in atTop, Even (m j))) := by
  sorry

end HuKim2026AlternatingSum
