-- Prove2me | Theorems.hex_15.hex_c0.Thm_PositivityTheory_ThKG_Loc_Bump_irr_inner
-- name    : PositivityTheory.ThKG.Loc.Bump.irr_inner
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:24:58.936134+00:00
-- url     : https://prove2.me/theorems/15c034cd-4bcc-5370-b16c-d33ab6bd1cbc
-- title:
--   Bump: irr inner
-- statement:
--   The Bump construction uses the irr inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/DictIrr.lean#L130-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/DictIrr.lean#L130-L173

import Definitions.hex_53.hex_79.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_ExistsDensity
import Definitions.hex_10.hex_db.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_DenseC
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_c4.hex_23.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_DictIrr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Bump
open MeasureTheory Filter Topology Set
open scoped SchwartzMap RealInnerProductSpace ContDiff
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

theorem PositivityTheory.ThKG.Loc.Bump.irr_inner (hS : WeakInt) (l : 𝓢(X, ℂ) →L[ℂ] ℂ) (g : 𝓢(X, ℂ)) (hg : g ≠ 0)
    (h : ∀ L a, l (SchwartzMap.smulLeftCLM ℂ (ex L) (SchwartzMap.compSubConstCLM ℂ a g)) = 0) : l = 0 := by sorry
