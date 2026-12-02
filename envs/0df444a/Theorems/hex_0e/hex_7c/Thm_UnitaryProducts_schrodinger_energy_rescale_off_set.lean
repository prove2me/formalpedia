-- Prove2me | Theorems.hex_0e.hex_7c.Thm_UnitaryProducts_schrodinger_energy_rescale_off_set
-- name    : UnitaryProducts.schrodinger_energy_rescale_off_set
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:13:58.601443+00:00
-- url     : https://prove2.me/theorems/0e7cc846-c2f3-50df-8f63-1749186ea8d1
-- title:
--   Unitary Products: schrodinger energy rescale off set
-- statement:
--   If $U$ solves $iU' = HU$ on $[0,T]$ outside $S$, then $t \mapsto U(ct)$ solves the equation of
--   $cH(ct)$ on $[0, T/c]$ outside the preimage of $S$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/EnergyRescale.lean#L29-L40
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/EnergyRescale.lean#L29-L40

module
public import Definitions.hex_6a.hex_9c.Def_UnitaryProducts_Evolution_ExplicitSchedule
public import Definitions.hex_c3.hex_49.Def_UnitaryProducts_Evolution_EnergyRescale
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.schrodinger_energy_rescale_off_set {H U : ℝ → 𝕄} {T c : ℝ}
    (hc : 0 < c) (S : Set ℝ)
    (hU : ∀ t ∈ Icc 0 T, t ∉ S →
      HasDerivWithinAt U (-I • (H t * U t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 (T / c), t ∉ (fun x : ℝ ↦ c * x) ⁻¹' S →
      HasDerivWithinAt (fun x ↦ U (c * x))
        (-I • ((c • H (c * t)) * U (c * t))) (Icc 0 (T / c)) t := by sorry
