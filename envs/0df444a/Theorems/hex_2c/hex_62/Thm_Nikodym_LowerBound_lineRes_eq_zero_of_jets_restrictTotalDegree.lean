-- Prove2me | Theorems.hex_2c.hex_62.Thm_Nikodym_LowerBound_lineRes_eq_zero_of_jets_restrictTotalDegree
-- name    : Nikodym.LowerBound.lineRes_eq_zero_of_jets_restrictTotalDegree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:40:16.40693+00:00
-- url     : https://prove2.me/theorems/2c626770-4adb-51ee-b589-c4d03c8a5475
-- title:
--   Lower Bound: line Res eq zero of jets restrict Total Degree
-- statement:
--   Blueprint L02: `lineRes_eq_zero_of_jets` with the degree bound packaged as membership in
--   `P_{d, ≤ r(q-1)-1}`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Vanishing.lean#L89-L96
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Vanishing.lean#L89-L96

import Definitions.hex_38.hex_68.Def_Nikodym_LowerBound_Lines_Jets
import Definitions.hex_84.hex_7a.Def_Nikodym_LowerBound_Lines_Vanishing
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]

theorem Nikodym.LowerBound.lineRes_eq_zero_of_jets_restrictTotalDegree (b v : Fin d → F)
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : I ≤ lineIdeal (liftPt b) (liftPt v)) (r : ℕ)
    {g : MvPolynomial (Fin d) K}
    (hdeg : g ∈ restrictTotalDegree (Fin d) K (r * (Fintype.card F - 1) - 1))
    (hr : 1 ≤ r * (Fintype.card F - 1))
    (hg : ∀ a : F, a ≠ 0 → g ∈ jetIdeal I (liftPt (b + a • v)) r) :
    lineRes (liftPt b) (liftPt v) g = 0 := by sorry
