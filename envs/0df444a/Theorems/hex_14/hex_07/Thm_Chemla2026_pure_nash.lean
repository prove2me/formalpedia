-- Prove2me | Theorems.hex_14.hex_07.Thm_Chemla2026_pure_nash
-- name    : Chemla2026.pure_nash
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:59:04.155958+00:00
-- url     : https://prove2.me/theorems/1407e34d-bd62-53c3-ab90-d629d5dbc385
-- title:
--   A pure equilibrium with shortfall 2 eta
-- statement:
--   If both bidders always bid (J - 2) eta, no swap gains anything and the shortfall is exactly 2 eta.
-- source:
--   M. Chemla, A Square-Root Revenue Shortfall in First-Price Auctions, arXiv:2612.11418v1 (2026), Proof of Theorem 2.2(B)

import Definitions.hex_b5.hex_cf.Def_Chemla2026_Defs
import Mathlib

namespace Chemla2026

theorem pure_nash (J : ℕ) (η : ℝ) (hη : 0 < η) (hJ : 2 ≤ J) :
    let p : Fin (J + 1) → ℝ := fun x => if x = ⟨J - 2, by omega⟩ then 1 else 0
    IsDist (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) ∧
    swapGap η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) 0 = 0 ∧
    swapGap η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) 1 = 0 ∧
    shortfall η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) J = 2 * η := by sorry

end Chemla2026
