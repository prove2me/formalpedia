-- Prove2me | Theorems.hex_3f.hex_f5.Thm_Nikodym_LowerBound_card_finsuppAntidiag_le_choose
-- name    : Nikodym.LowerBound.card_finsuppAntidiag_le_choose
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:41.147354+00:00
-- url     : https://prove2.me/theorems/3ff5e3af-0994-5409-8631-8691b497b821
-- title:
--   Lower Bound: card finsupp Antidiag le choose
-- statement:
--   Blueprint B02(ii), counting: the number of exponent vectors `α : Fin s →₀ ℕ` of degree exactly
--   `v` is at most `(t + m).choose m` when `v ≤ t` and `s ≤ m + 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/ComponentDegree.lean#L52-L66
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/ComponentDegree.lean#L52-L66

import Definitions.hex_29.hex_9d.Def_Nikodym_LowerBound_Algebra_HypersurfaceDegree
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_43.hex_a7.Def_Nikodym_LowerBound_Algebra_ComponentDegree
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module Filter
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {N : ℕ}

theorem Nikodym.LowerBound.card_finsuppAntidiag_le_choose {s m v t : ℕ} (hs : s ≤ m + 1) (hv : v ≤ t) :
    ((Finset.univ : Finset (Fin s)).finsuppAntidiag v).card ≤ (t + m).choose m := by sorry
