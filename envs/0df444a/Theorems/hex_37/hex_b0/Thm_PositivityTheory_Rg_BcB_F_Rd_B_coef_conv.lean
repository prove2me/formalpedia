-- Prove2me | Theorems.hex_37.hex_b0.Thm_PositivityTheory_Rg_BcB_F_Rd_B_coef_conv
-- name    : PositivityTheory.Rg.BcB.F.Rd.B.coef_conv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:42:52.273556+00:00
-- url     : https://prove2.me/theorems/37b0469d-4dc0-5306-abf3-02ba704309b7
-- title:
--   B: coef conv
-- statement:
--   The B construction uses the coef conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/GelfandValueContinuity/InfLim.lean#L23-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/GelfandValueContinuity/InfLim.lean#L23-L74

import Definitions.hex_be.hex_cd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_ReadLimit
import Definitions.hex_23.hex_95.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PInfConv
import Definitions.hex_cd.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_GelfandValueContinuity_InfLim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Finset Filter Topology
open scoped Classical
open PositivityTheory.RgBcC.Bridge PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.InfiniteConvergence
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Rd PositivityTheory.Rg.BcB.F.Rd.B

theorem PositivityTheory.Rg.BcB.F.Rd.B.coef_conv (m : ℕ) (x : ℕ → Fin (m + 1) → ℂ) (t : ℕ → ℂ)
    (ht : ∀ l, Tendsto (fun k => GlobalTheory.Dec.gelfVal (x k) l) atTop (𝓝 (t l))) :
    ∀ i, ∃ c, Tendsto (fun k => (cq m (x k)).coeff i) atTop (𝓝 c) := by sorry
