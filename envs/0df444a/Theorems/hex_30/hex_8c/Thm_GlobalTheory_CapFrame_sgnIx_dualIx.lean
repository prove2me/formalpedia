-- Prove2me | Theorems.hex_30.hex_8c.Thm_GlobalTheory_CapFrame_sgnIx_dualIx
-- name    : GlobalTheory.CapFrame.sgnIx_dualIx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:18:39.796223+00:00
-- url     : https://prove2.me/theorems/308cd73f-78fa-5ac7-b3d0-343d1cacf834
-- title:
--   Cap Frame: sgn Ix dual Ix
-- statement:
--   The Cap Frame construction uses the sgn Ix dual Ix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrameWConjMatrixUnits.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrameWConjMatrixUnits.lean#L32-L36

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_a9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameWConjMatrixUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CapFrame
open Formalism.QuantumDeterminants
variable {k r : ℕ}

theorem GlobalTheory.CapFrame.sgnIx_dualIx (i : Fin (2 * r + k + 1)) : sgnIx k r (dualIx k r i) = sgnIx k r i := by sorry
