-- Prove2me | Theorems.hex_10.hex_5b.Thm_APFPaper5_K1_Foundation_turn_number_in_mark_space
-- name    : APFPaper5.K1.Foundation.turn_number_in_mark_space
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-12-02T21:56:59.762153+00:00
-- url     : https://prove2.me/theorems/105b214f-797c-5598-b855-37e2345412c1
-- title:
--   Two scores determined by the turn coordinates
-- statement:
--   For a real bilinear score, choose three vectors e, z and w with self-score two and zero cross scores in all six orders. Suppose an additive, real-homogeneous map T preserves every pair score, fixes e and takes z to αe+xz+yw. Then α=0 and x²+y²=1. The scores of (e+z)/2 and (e−z)/2 against T((e+z)/2) are (1+x)/2 and (1−x)/2, respectively. For the original occupant’s finite, injectively indexed selection of tested distinctions, these are coefficient-space identities under the same vector and map hypotheses.
-- source:
--   Sib v15 frozen source: Theorems/Thm_APFPaper5_K1_rank_three.lean:62; Papers/Paper 05 - Quantum Structure - Hilbert Space and Born Rule/Paper_5_Quantum_Structure_Hilbert_Born_Supplement_v7.33.tex, 353-391;3038-3041; Artifacts_2026-11-12_session/claude/EthanBrooke-01WrrBvu/RULING_three_yeses_2026-11-12.md, 1 and standing

import Definitions.hex_94.hex_23.Def_APFK1_FiniteRecordScore
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open APFOccupantScore.APFPaper5.K1
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem APFPaper5.K1.Foundation.turn_number_in_mark_space (B : V → V → ℝ) (hB : IsBilinear B) (e z w : V) (T : V → V)
    (alpha x y : ℝ)
    (hee : B e e = 2) (hzz : B z z = 2) (hww : B w w = 2)
    (hez : B e z = 0) (hze : B z e = 0) (hew : B e w = 0) (hwe : B w e = 0)
    (hzw : B z w = 0) (hwz : B w z = 0)
    (hTadd : ∀ a b : V, T (a + b) = T a + T b)
    (hTsmul : ∀ (r : ℝ) (a : V), T (r • a) = r • T a)
    (hiso : ∀ a b : V, B (T a) (T b) = B a b) (hTe : T e = e)
    (hTz : T z = alpha • e + x • z + y • w) :
    alpha = 0 ∧ x * x + y * y = 1 ∧
      B ((1 / 2 : ℝ) • (e + z)) (T ((1 / 2 : ℝ) • (e + z))) = (1 + x) / 2 ∧
      B ((1 / 2 : ℝ) • (e + (-1 : ℝ) • z)) (T ((1 / 2 : ℝ) • (e + z))) = (1 - x) / 2 := by sorry
