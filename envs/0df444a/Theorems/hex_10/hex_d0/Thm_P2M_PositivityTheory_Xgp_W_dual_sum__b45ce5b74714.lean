-- Prove2me | Theorems.hex_10.hex_d0.Thm_P2M_PositivityTheory_Xgp_W_dual_sum__b45ce5b74714
-- name    : P2M_PositivityTheory_Xgp_W_dual_sum__b45ce5b74714
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:46:24.885585+00:00
-- url     : https://prove2.me/theorems/10d0c3db-0991-5bf4-84d7-fdd0cb43f995
-- title:
--   P2 M Positivity Theory Xgp W dual sum  b45ce5b74714: P2 M Positivity Theory Xgp W dual sum  b45ce5b74714
-- statement:
--   The P2 M Positivity Theory Xgp W dual sum  b45ce5b74714 construction uses the P2 M Positivity Theory Xgp W dual sum  b45ce5b74714 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorColsBEqZero.lean#L307-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorColsBEqZero.lean#L307-L321

import Mathlib
import Definitions.hex_1b.hex_fe.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorUpdateColLin
import Definitions.hex_b9.hex_2f.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorColsBEqZero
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

theorem P2M_PositivityTheory_Xgp_W_dual_sum__b45ce5b74714 {R : Type} [CommRing R] {κ : Type} [Fintype κ] (i : Fin N) (u : κ → Finset (Fin N) → R)
    (u' : Finset (Fin N) → κ → R)
    (hu : ∀ I I', IsStepRows N j i I → IsStepRows N j i I' → ∑ m, u' I m * u m I' = if I = I' then 1 else 0)
    (H H' : Matrix (Fin N) (Fin N) R) (J J' : Finset (Fin N))
    (hw : ∀ I, ¬ IsStepRows N j i I → minorIJ H I J = 0) :
    ∑ m, (∑ I, (if IsStepRows N j i I then minorIJ H' J' I else 0) * u' I m) * ∑ I', u m I' * minorIJ H I' J =
      minorIJ (H' * H) J' J := by sorry

alias «PositivityTheory».«Xgp».«W».«dual_sum'» := P2M_PositivityTheory_Xgp_W_dual_sum__b45ce5b74714
