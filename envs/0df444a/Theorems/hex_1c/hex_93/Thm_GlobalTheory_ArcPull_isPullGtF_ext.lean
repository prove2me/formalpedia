-- Prove2me | Theorems.hex_1c.hex_93.Thm_GlobalTheory_ArcPull_isPullGtF_ext
-- name    : GlobalTheory.ArcPull.isPullGtF_ext
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:09:06.125226+00:00
-- url     : https://prove2.me/theorems/1c930090-8cf6-55b5-a452-c8abad3811d3
-- title:
--   Arc Pull: is Pull Gt F ext
-- statement:
--   The Arc Pull construction uses the is Pull Gt F ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PullQkSurjective.lean#L239-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PullQkSurjective.lean#L239-L258

import Mathlib
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
open GlobalTheory.TorusExt
attribute [local instance] gtGroup
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} (hD : IsPullDeg φ D D') {F : Type} [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing R') F]
variable (hG : GlobalFnsSt) (hF : Compat φ F)

theorem GlobalTheory.ArcPull.isPullGtF_ext {F' : Type} [Field F'] [Algebra (FractionRing R) F'] [Algebra (FractionRing R') F']
    (hF' : Compat φ F') (f : F →+* F') (hf' : f.comp (algebraMap (FractionRing R') F) = algebraMap (FractionRing R') F')
    {k : ℕ} {p : QkPt D F k} {p' : QkPt D' F k} {q : QkPt D F' k} {q' : QkPt D' F' k} (h : IsPullGtF φ hD F p.g p'.g)
    (hq : QkExt f p q) (hq' : QkExt f p' q') : IsPullGtF φ hD F' q.g q'.g := by sorry
