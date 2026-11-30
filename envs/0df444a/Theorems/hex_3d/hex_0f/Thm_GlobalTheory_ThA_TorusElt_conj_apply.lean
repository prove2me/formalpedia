-- Prove2me | Theorems.hex_3d.hex_0f.Thm_GlobalTheory_ThA_TorusElt_conj_apply
-- name    : GlobalTheory.ThA.TorusElt.conj_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:31:30.273229+00:00
-- url     : https://prove2.me/theorems/3d0fe29c-3141-55f9-a8a3-680ec7a56091
-- title:
--   Torus Elt: conj apply
-- statement:
--   The Torus Elt construction uses the conj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselTorusElementProperties.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselTorusElementProperties.lean#L43-L45

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_74.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselTorusElementProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.TorusElt
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
noncomputable section
variable {k r : ℕ} {α : ℂ}

theorem GlobalTheory.ThA.TorusElt.conj_apply (hα : α ≠ 0) (n : B.Mat k r) (i j : Fin (2 * r + k + 1)) :
    (aT k r α * n * (aT k r α)⁻¹) i j = dg k r α i * n i j * (dg k r α j)⁻¹ := by sorry
