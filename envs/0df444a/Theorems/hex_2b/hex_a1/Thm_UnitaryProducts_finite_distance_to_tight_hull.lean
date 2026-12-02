-- Prove2me | Theorems.hex_2b.hex_a1.Thm_UnitaryProducts_finite_distance_to_tight_hull
-- name    : UnitaryProducts.finite_distance_to_tight_hull
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:16:25.76326+00:00
-- url     : https://prove2.me/theorems/2ba1c5b1-1c04-5917-b5ad-d06d9e34f5c1
-- title:
--   Unitary Products: finite distance to tight hull
-- statement:
--   Distance from a finite band with attained extreme eigenvalues to an exterior point.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/ExactGap.lean#L39-L56
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/ExactGap.lean#L39-L56

module
public import Definitions.hex_65.hex_f8.Def_UnitaryProducts_Comparison_EndpointGap
public import Definitions.hex_86.hex_92.Def_UnitaryProducts_Spectral_ExactGap
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Finset
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.finite_distance_to_tight_hull (ev : Fin d → ℝ)
    (S : Finset (Fin d)) (hS : S.Nonempty) {m r z : ℝ}
    (hin : ∀ i ∈ S, |ev i - m| ≤ r)
    (hleft : ∃ i ∈ S, ev i = m - r) (hright : ∃ i ∈ S, ev i = m + r)
    (hout : r ≤ |z - m|) :
    S.inf' hS (fun i ↦ |ev i-z|) = |z-m|-r := by sorry
