-- Prove2me | Theorems.hex_21.hex_41.Thm_GlobalTheory_WachRoots_shiftSer_eq_graded
-- name    : GlobalTheory.WachRoots.shiftSer_eq_graded
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:16:53.048277+00:00
-- url     : https://prove2.me/theorems/2141ac1b-cbc7-5381-8276-97739ede7830
-- title:
--   Wach Roots: shift Ser eq graded
-- statement:
--   The Wach Roots construction uses the shift Ser eq graded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusMatrixFrameAtPrimitiveRootFactor.lean#L36-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusMatrixFrameAtPrimitiveRootFactor.lean#L36-L45

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_e1.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffExpSub
import Definitions.hex_32.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionLinesOfLatticeAtLevels
import Definitions.hex_c4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeExpansionAtLowLevelPoints
import Definitions.hex_da.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeAtLevelsIffUpToLevel
import Definitions.hex_66.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusMatrixFrameAtPrimitiveRootFactor
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WachRoots
open PowerSeries GlobalTheory.SenLines GlobalTheory.SenLines.Coords GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachPlace
variable {F M : Type} [Field F] [AddCommGroup M] [Module F M]

theorem GlobalTheory.WachRoots.shiftSer_eq_graded {r : ℕ} (d : Fin r → M) :
    shiftSer 0 (Submodule.span F (Set.range d)) =
      gradedSer fun a : ℤ => Submodule.span F (d '' {k | a ≤ (fun _ => (0 : ℤ)) k}) := by sorry
