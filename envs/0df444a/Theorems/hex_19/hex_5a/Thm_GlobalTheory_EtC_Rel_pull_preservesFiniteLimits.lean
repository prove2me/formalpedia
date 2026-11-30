-- Prove2me | Theorems.hex_19.hex_5a.Thm_GlobalTheory_EtC_Rel_pull_preservesFiniteLimits
-- name    : GlobalTheory.EtC.Rel.pull_preservesFiniteLimits
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:14:30.89807+00:00
-- url     : https://prove2.me/theorems/195a36bb-1cf2-533e-ae39-0d904d3eb8ec
-- title:
--   Rel: pull preserves Finite Limits
-- statement:
--   The Rel construction uses the pull preserves Finite Limits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PullPreservesFiniteLimits.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PullPreservesFiniteLimits.lean#L12-L19

import Mathlib
import Definitions.hex_c4.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsContinuousForgetForget
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyEquivEllAdicCohomology
import Definitions.hex_b3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PullPreservesFiniteLimits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Rel
set_option backward.isDefEq.respectTransparency.types false

theorem GlobalTheory.EtC.Rel.pull_preservesFiniteLimits (R : Type) [CommRing R] {X Y : Scheme.{0}} (f : Y ⟶ X) :
    PreservesFiniteLimits (pull R f) := by sorry
