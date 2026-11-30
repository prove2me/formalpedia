-- Prove2me | Theorems.hex_2f.hex_8f.Thm_Nikodym_LowerBound_mem_lineIdeal_of_jets
-- name    : Nikodym.LowerBound.mem_lineIdeal_of_jets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:48:24.751614+00:00
-- url     : https://prove2.me/theorems/2f8feb0c-1ba5-4a44-9eb2-5dabd1db68b2
-- title:
--   Lower Bound: mem line Ideal of jets
-- statement:
--   Blueprint L02: the membership form of `lineRes_eq_zero_of_jets`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Vanishing.lean#L79-L85
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Vanishing.lean#L79-L85

import Definitions.hex_38.hex_68.Def_Nikodym_LowerBound_Lines_Jets
import Definitions.hex_84.hex_7a.Def_Nikodym_LowerBound_Lines_Vanishing
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]

theorem Nikodym.LowerBound.mem_lineIdeal_of_jets (b v : Fin d → F) {I : Ideal (MvPolynomial (Fin d) K)}
    (hI : I ≤ lineIdeal (liftPt b) (liftPt v)) (r : ℕ) {g : MvPolynomial (Fin d) K}
    (hdeg : g.totalDegree ≤ r * (Fintype.card F - 1) - 1)
    (hr : 1 ≤ r * (Fintype.card F - 1))
    (hg : ∀ a : F, a ≠ 0 → g ∈ jetIdeal I (liftPt (b + a • v)) r) :
    g ∈ lineIdeal (liftPt b) (liftPt v) := by sorry
