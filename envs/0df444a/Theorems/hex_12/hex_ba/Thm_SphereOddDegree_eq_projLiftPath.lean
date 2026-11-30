-- Prove2me | Theorems.hex_12.hex_ba.Thm_SphereOddDegree_eq_projLiftPath
-- name    : SphereOddDegree.eq_projLiftPath
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:55:52.871554+00:00
-- url     : https://prove2.me/theorems/12bae6af-5971-584d-a465-6110ef0c6459
-- title:
--   Sphere Odd Degree: eq proj Lift Path
-- statement:
--   Uniqueness of the lift with fixed start point: any continuous lift of `γ`
--   starting at `e` equals `projLiftPath`. This is the unique characterisation of
--   the lifted path, specialised to `proj n`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L176-L178
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L176-L178

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval
variable (n : ℕ) (γ : C(unitInterval, RP n)) (e : Sphere n) (h : γ 0 = proj n e)

theorem SphereOddDegree.eq_projLiftPath {Γ : C(unitInterval, Sphere n)}
    (hΓ : proj n ∘ Γ = γ) (hΓ0 : Γ 0 = e) : Γ = projLiftPath n γ e h := by sorry
