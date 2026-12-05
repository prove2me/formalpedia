-- Prove2me | Theorems.hex_3f.hex_24.Thm_GlobalTheory_SmoothCyclicApprox_smoothVec_of_smoothOnH
-- name    : GlobalTheory.SmoothCyclicApprox.smoothVec_of_smoothOnH
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:58:15.234431+00:00
-- url     : https://prove2.me/theorems/3f24cdae-6057-5e83-8125-3c91bb7bd3ef
-- title:
--   Smooth Cyclic Approx: smooth Vec of smooth On H
-- statement:
--   The Smooth Cyclic Approx construction uses the smooth Vec of smooth On H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmoothCycOfKFinSmooth.lean#L31-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmoothCycOfKFinSmooth.lean#L31-L44

import Mathlib
import Definitions.hex_36.hex_bc.Def_Formalism_PeriodIntegrals_LowCyc
import Definitions.hex_7f.hex_f6.Def_Formalism_PeriodIntegrals_KFinSmooth
import Definitions.hex_43.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LowerSmoothStability_ExistsFinStableOfMemSSup
import Definitions.hex_89.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousWordTranslate
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothCycOfKFinSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.SmoothCyclicApprox
open Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GardingVec GlobalTheory.SmoothCyclic
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.SmoothCyclicApprox.smoothVec_of_smoothOnH {G : Matrix (Fin n) (Fin n) ℂ} (hG : IsUnit G) {v : H}
    (hv : PI.UpqRep.SmoothOnH G fun g => σ g v) : SmoothVec {X | Xᴴ * G + G * X = 0} σ v := by sorry
