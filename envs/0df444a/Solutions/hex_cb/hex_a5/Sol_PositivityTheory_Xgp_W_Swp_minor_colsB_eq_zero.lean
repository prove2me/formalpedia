-- Prove2me | solution 1 for PositivityTheory.Xgp.W.Swp.minor_colsB_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:57:36.482702+00:00
-- url     : https://prove2.me/submissions/fead106a-7c77-41e9-8b71-f84afaa532aa

import Mathlib
import Definitions.hex_1b.hex_fe.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorUpdateColLin
import Definitions.hex_b9.hex_2f.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorColsBEqZero
import Theorems.hex_b7.hex_39.Thm_PositivityTheory_Xgp_W_Swp_minor_colsB
import Theorems.hex_98.hex_34.Thm_PositivityTheory_Xgp_W_Swp_block_swap
import Theorems.hex_8c.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minor_stepCols_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {N j : ℕ}
open PositivityTheory.Xgp.W.Swp
variable {a b ca cb : Fin N} (s : Swp N j a b ca cb)
include s
variable {R : Type} [CommRing R]
namespace PositivityTheory.Xgp.W.Swp
theorem _root_.solution {A : Matrix (Fin N) (Fin N) R} (hA : IsBlockDiag j A) (I : Finset (Fin N))
    (hI : ¬ IsStepRows N j a I) : minorIJ A I (colsB N j a ca cb) = 0 := by
  rw [s.minor_colsB]
  exact minor_stepCols_eq_zero s.hj _ I (s.block_swap hA) hI
end PositivityTheory.Xgp.W.Swp
