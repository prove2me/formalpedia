-- Prove2me | Theorems.hex_22.hex_50.Thm_PositivityTheory_Xgp_W_exists_local_frame
-- name    : PositivityTheory.Xgp.W.exists_local_frame
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:09:07.752988+00:00
-- url     : https://prove2.me/theorems/22507df4-1533-539a-9eaf-6b227d643b26
-- title:
--   W: exists local frame
-- statement:
--   The W construction uses the exists local frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorUpdateColLin.lean#L199-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorUpdateColLin.lean#L199-L318

import Mathlib
import Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
import Definitions.hex_1b.hex_fe.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorUpdateColLin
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

theorem PositivityTheory.Xgp.W.exists_local_frame {L : Type} [Field L] (O : Subring L) [IsLocalRing O] (hj : j ≤ N)
    (h : Matrix (Fin N) (Fin N) L) (hb : IsBlockDiag j h) (hd : h.det ≠ 0)
    (hP : ∀ i, IsProperStep N j i → ∃ η : L, η ≠ 0 ∧ (∀ I, η * minorIJ h I (stepCols N j i) ∈ O) ∧
      ∃ I, η * minorIJ h I (stepCols N j i) ≠ 0 ∧ (η * minorIJ h I (stepCols N j i))⁻¹ ∈ O) :
    ∃ b : Matrix (Fin N) (Fin N) L, IsBlockDiag j b ∧ b.BlockTriangular id ∧ (∀ a, b a a ≠ 0) ∧
      (∀ a c, (h * b) a c ∈ O) ∧ ∀ a c, (h * b)⁻¹ a c ∈ O := by sorry
