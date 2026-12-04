-- Prove2me | Theorems.hex_17.hex_7e.Thm_PositivityTheory_RgBcC_cf_apply
-- name    : PositivityTheory.RgBcC.cf_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T07:08:23.669193+00:00
-- url     : https://prove2.me/theorems/177e4413-9a9f-5220-bd07-a1c9d5b223b0
-- title:
--   Rg Bc C: cf apply
-- statement:
--   The Rg Bc C construction uses the cf apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ConjugateTransposeDerivatives/CfSandwich.lean#L13-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ConjugateTransposeDerivatives/CfSandwich.lean#L13-L13

import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_ae.hex_d3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ConjugateTransposeDerivatives_CfSandwich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
namespace PositivityTheory.RgBcC.Cxa
end PositivityTheory.RgBcC.Cxa
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat hb)
open Cxa

theorem PositivityTheory.RgBcC.cf_apply {n : ℕ} (H : Mat n) (m : Md n) : cf n H m = (((H * hbM m).trace.re : ℝ) : ℂ) := by sorry
