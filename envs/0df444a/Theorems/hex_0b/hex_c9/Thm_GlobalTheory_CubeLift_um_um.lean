-- Prove2me | Theorems.hex_0b.hex_c9.Thm_GlobalTheory_CubeLift_um_um
-- name    : GlobalTheory.CubeLift.um_um
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T12:29:36.887113+00:00
-- url     : https://prove2.me/theorems/0bc9a4ef-e1d9-4145-8550-96ae28b404bd
-- title:
--   Cube Lift: um um
-- statement:
--   The Cube Lift construction uses the um um property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/IsNilpotentOfRd.lean#L159-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/IsNilpotentOfRd.lean#L159-L160

import Mathlib
import Definitions.hex_60.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsNilpotentOfRd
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
open AddMonoidAlgebra
open GlobalTheory GlobalTheory.CubeLift
variable {A : Type} [CommRing A] {X Y W : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup W]

theorem GlobalTheory.CubeLift.um_um (g : Y →+ W) (f : X →+ Y) (u : (A[X])ˣ) : um g (um f u) = um (g.comp f) u := by sorry
