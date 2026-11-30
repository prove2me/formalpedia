-- Prove2me | Theorems.hex_2b.hex_39.Thm_Nikodym_LowerBound_dvd_lineRes_of_mem_jetIdeal_liftPt
-- name    : Nikodym.LowerBound.dvd_lineRes_of_mem_jetIdeal_liftPt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:39:41.661173+00:00
-- url     : https://prove2.me/theorems/2b399316-45ad-52d9-b334-944fce9c5397
-- title:
--   Lower Bound: dvd line Res of mem jet Ideal lift Pt
-- statement:
--   Blueprint L01: the finite-field form of jet-to-divisibility, with points and directions
--   lifted along `algebraMap F K`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Jets.lean#L81-L89
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Jets.lean#L81-L89

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_38.hex_68.Def_Nikodym_LowerBound_Lines_Jets
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Algebra F K]

theorem Nikodym.LowerBound.dvd_lineRes_of_mem_jetIdeal_liftPt (b v : Fin d → F) (a : F)
    {I : Ideal (MvPolynomial (Fin d) K)}
    (hI : I ≤ lineIdeal (liftPt b) (liftPt v)) {g : MvPolynomial (Fin d) K} (r : ℕ)
    (hg : g ∈ jetIdeal I (liftPt (b + a • v)) r) :
    (Polynomial.X - Polynomial.C (algebraMap F K a)) ^ r ∣
      lineRes (liftPt b) (liftPt v) g := by sorry
