-- Prove2me | solution 1 for PositivityTheory.Xgp.W.muI_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:35:33.615561+00:00
-- url     : https://prove2.me/submissions/1b060a80-46ca-43b4-ab43-cfa001aec139

import Mathlib
import Definitions.hex_1b.hex_fe.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorUpdateColLin
import Definitions.hex_b9.hex_2f.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorColsBEqZero
import Theorems.hex_1c.hex_f4.Thm_PositivityTheory_Xgp_W_cols_whole
import Theorems.hex_69.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_minorIJ_one
import Theorems.hex_e4.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minorIJ_mul_of_support
import Theorems.hex_86.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_support_omIdx
import Theorems.hex_b2.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_support_wIdx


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
namespace PositivityTheory.Xgp.W
theorem _root_.solution {R : Type} [CommRing R] (hj : j ≤ N) (b : Fin N) {H H' : Matrix (Fin N) (Fin N) R}
    (hH : IsBlockDiag j H) (e : H' * H = 1) : muI N j b H' * muI N j b H = 1 := by
  unfold muI
  split_ifs with hp
  · exact one_mul 1
  · rcases cols_whole hj hp with ⟨-, h⟩ | ⟨-, -, h⟩
    · rw [h, ← minorIJ_mul_of_support _ _ _ _ (support_wIdx hH), e, CPts.minorIJ_one]
    · rw [h, ← minorIJ_mul_of_support _ _ _ _ (support_omIdx hH), e, CPts.minorIJ_one]
end PositivityTheory.Xgp.W
