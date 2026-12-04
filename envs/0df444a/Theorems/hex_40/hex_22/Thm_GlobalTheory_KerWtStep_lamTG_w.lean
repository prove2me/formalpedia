-- Prove2me | Theorems.hex_40.hex_22.Thm_GlobalTheory_KerWtStep_lamTG_w
-- name    : GlobalTheory.KerWtStep.lamTG_w
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:21:31.323755+00:00
-- url     : https://prove2.me/theorems/4022fd46-17f3-5060-bb7b-125accf504ed
-- title:
--   Ker Wt Step: lam TG w
-- statement:
--   The Ker Wt Step construction uses the lam TG w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TrueWeightConsecutiveStepsPartition.lean#L26-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TrueWeightConsecutiveStepsPartition.lean#L26-L45

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_d6.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetLL
import Definitions.hex_38.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueWeightConsecutiveStepsPartition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Forms GlobalTheory.KerJ NumberField Classical
noncomputable section
open GlobalTheory GlobalTheory.KerWtStep
open Formalism.MainNotions.GL3Columns
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {Pm : PeriodMap D.R C}

theorem GlobalTheory.KerWtStep.lamTG_w (M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A Pm) (j : ℕ) (hj : j ≤ D.R.m)
    (τ : D.what₂.Tau) (r : Fin (D.R.N j)) : (((lamTG M j τ).w r : ℤ) : ℚ) = lamTr D u τ j r := by sorry
