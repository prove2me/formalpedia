-- Prove2me | Theorems.hex_13.hex_fd.Thm_GlobalTheory_PullIsoCongr_lbIso_pull_congr
-- name    : GlobalTheory.PullIsoCongr.lbIso_pull_congr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:31:20.3138+00:00
-- url     : https://prove2.me/theorems/13fd4e45-b5a4-4471-942a-7f9ea18566f5
-- title:
--   Pull Iso Congr: lb Iso pull congr
-- statement:
--   The Pull Iso Congr construction uses the lb Iso pull congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleIsoPullbackPairTransfer.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleIsoPullbackPairTransfer.lean#L10-L17

import Mathlib
import Definitions.hex_6e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomProdPow
import Definitions.hex_38.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoPullbackPairTransfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc GlobalTheory.ActFin
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.PullIsoCongr

theorem GlobalTheory.PullIsoCongr.lbIso_pull_congr (X Y : Scheme.{0}) (Q₁ Q₂ : LB X) (m m' : Y ⟶ X) (h₁ : Q₁.IsLB) (h₂ : Q₂.IsLB)
    (e : LBIso Q₁ Q₂) (f : LBIso (Q₁.pull m) (Q₁.pull m')) : LBIso (Q₂.pull m) (Q₂.pull m') := by sorry
