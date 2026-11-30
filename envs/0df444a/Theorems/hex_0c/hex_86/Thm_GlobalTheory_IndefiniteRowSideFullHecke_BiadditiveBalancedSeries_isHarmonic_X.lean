-- Prove2me | Theorems.hex_0c.hex_86.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BiadditiveBalancedSeries_isHarmonic_X
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BiadditiveBalancedSeries.isHarmonic_X
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:11:32.27189+00:00
-- url     : https://prove2.me/theorems/0c86179e-8603-4d8b-aa8b-e25a0881190d
-- title:
--   Biadditive Balanced Series: is Harmonic X
-- statement:
--   The Biadditive Balanced Series construction uses the is Harmonic X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/BiadditiveBalancedSeries.lean#L210-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/BiadditiveBalancedSeries.lean#L210-L217

import Mathlib
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_21.hex_f5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasSubstEv
import Definitions.hex_95.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BiadditiveBalancedSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BiadditiveBalancedSeries
variable {E : Type} [Field E] [NumberField E]
variable {k : Type} [Field k]

theorem GlobalTheory.IndefiniteRowSideFullHecke.BiadditiveBalancedSeries.isHarmonic_X [IsCMField E] (r : (E →+* k) → ℕ) {n : ℕ}
    (p : (Σ τ : E →+* k, Fin (r τ)) × Fin n) :
    IsHarmonic r (MvPolynomial.X p : MvPolynomial _ k) := by sorry
