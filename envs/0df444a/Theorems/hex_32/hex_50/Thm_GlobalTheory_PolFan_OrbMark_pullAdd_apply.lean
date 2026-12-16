-- Prove2me | Theorems.hex_32.hex_50.Thm_GlobalTheory_PolFan_OrbMark_pullAdd_apply
-- name    : GlobalTheory.PolFan.OrbMark.pullAdd_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:28:06.381328+00:00
-- url     : https://prove2.me/theorems/32506248-83e9-5e7e-9c3b-f36d59198c59
-- title:
--   Orb Mark: pull Add apply
-- statement:
--   The Orb Mark construction uses the pull Add apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PullAddInjective.lean#L13-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PullAddInjective.lean#L13-L13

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

theorem GlobalTheory.PolFan.OrbMark.pullAdd_apply (f : X →+ Y) (u : LinearMap.BilinForm ℤ Y) (x y : X) : pullAdd f u x y = u (f x) (f y) := by sorry

attribute [defeq] GlobalTheory.PolFan.OrbMark.pullAdd_apply
