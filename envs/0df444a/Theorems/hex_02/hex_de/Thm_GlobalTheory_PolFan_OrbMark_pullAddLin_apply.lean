-- Prove2me | Theorems.hex_02.hex_de.Thm_GlobalTheory_PolFan_OrbMark_pullAddLin_apply
-- name    : GlobalTheory.PolFan.OrbMark.pullAddLin_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:31:51.152607+00:00
-- url     : https://prove2.me/theorems/02de07c8-ae16-5dbc-af69-79c534329c0e
-- title:
--   Orb Mark: pull Add Lin apply
-- statement:
--   The Orb Mark construction uses the pull Add Lin apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PullAddInjective.lean#L26-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PullAddInjective.lean#L26-L26

import Mathlib
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_2a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullAddInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.OrbMark
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

theorem GlobalTheory.PolFan.OrbMark.pullAddLin_apply (f : X →+ Y) (u : LinearMap.BilinForm ℤ Y) : pullAddLin f u = pullAdd f u := by sorry

attribute [defeq] GlobalTheory.PolFan.OrbMark.pullAddLin_apply
