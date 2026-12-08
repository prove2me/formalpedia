-- Prove2me | Theorems.hex_01.hex_0d.Thm_GlobalTheory_T_lastPeriodClasses_give_tailReading
-- name    : GlobalTheory.T.lastPeriodClasses_give_tailReading
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T04:27:23.004937+00:00
-- url     : https://prove2.me/theorems/010d9a37-7bb4-50b2-b30b-314fb43b6641
-- title:
--   T: last Period Classes give tail Reading
-- statement:
--   The T construction uses the last Period Classes give tail Reading property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LastPeriodClassesGiveTailReadingStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LastPeriodClassesGiveTailReadingStatement.lean#L10-L11

import Mathlib
import Definitions.hex_bc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastPeriodClassesGiveTailReading
import Definitions.hex_6c.hex_af.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OnFramesRdApply
import Definitions.hex_ad.hex_57.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TailRd
import Definitions.hex_5f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastPeriodClassesGiveTailReadingStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.KJInf Formalism.L2.Forms GlobalTheory.SeeSaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lastPeriodClasses_give_tailReading : ∀ (D : D7) (c : Comm D) (t : Tup c) (ρ : RealD c) (A : ClsT ρ t), A.Is → t.cP ≠ 0 → t.TailRd := by sorry
