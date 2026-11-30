-- Prove2me | Theorems.hex_11.hex_34.Thm_P2M_SquareStatements_Sing_valAt_sum_mul__2818131a60a8
-- name    : P2M_SquareStatements_Sing_valAt_sum_mul__2818131a60a8
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:01:02.626518+00:00
-- url     : https://prove2.me/theorems/11341983-0ccc-59a9-a08e-af668f87b825
-- title:
--   P2 M Square Statements Sing val At sum mul  2818131a60a8: P2 M Square Statements Sing val At sum mul  2818131a60a8
-- statement:
--   The P2 M Square Statements Sing val At sum mul  2818131a60a8 construction uses the P2 M Square Statements Sing val At sum mul  2818131a60a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MultihomogeneousSquares/BlockDiagMinorNeZero.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MultihomogeneousSquares/BlockDiagMinorNeZero.lean#L24-L32

import Definitions.hex_14.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SingSt
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_a0.hex_64.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_BlockDiagMinorNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SquareStatements SquareStatements.Sing
open MvPolynomial Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB
  GlobalTheory.CompanionTheory.Ar.PB.CPts GlobalTheory.CompanionTheory.Ar.PB.ValRing GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {x : (Σ k, ι k) → Ω} {w : (Σ k, ι k) → ℂ}

theorem P2M_SquareStatements_Sing_valAt_sum_mul__2818131a60a8 (hw : w ∈ mcPts (mCoordIdeal x)) {σ : Type} (S : Finset σ) (a b : σ → Ω)
    (ha : ∀ m, a m ∈ regRing x w) (hb : ∀ m, b m ∈ regRing x w) :
    valAt x (∑ m ∈ S, a m * b m) w = ∑ m ∈ S, valAt x (a m) w * valAt x (b m) w := by sorry

alias «SquareStatements».«Sing».«valAt_sum_mul'» := P2M_SquareStatements_Sing_valAt_sum_mul__2818131a60a8
