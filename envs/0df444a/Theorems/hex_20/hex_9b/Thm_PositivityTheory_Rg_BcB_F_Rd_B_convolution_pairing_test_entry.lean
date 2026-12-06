-- Prove2me | Theorems.hex_20.hex_9b.Thm_PositivityTheory_Rg_BcB_F_Rd_B_convolution_pairing_test_entry
-- name    : PositivityTheory.Rg.BcB.F.Rd.B.convolution_pairing_test_entry
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:02:59.839634+00:00
-- url     : https://prove2.me/theorems/209bcd04-9740-5fde-99d7-ddbc0ba29702
-- title:
--   B: convolution pairing test entry
-- statement:
--   The B construction uses the convolution pairing test entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/LimitbConv.lean#L44-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/LimitbConv.lean#L44-L57

import Definitions.hex_95.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PCompat
import Definitions.hex_3d.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LimitbConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
attribute [local instance] PositivityTheory.Rg.BcB.E.borelH lc_G sc_G lc_GLf sc_GLf t2_GL_finite_adeles borelSpaceH
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Rd PositivityTheory.Rg.BcB.F.Rd.B
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
attribute [local instance] sc_H lc_H t2_block_group

theorem PositivityTheory.Rg.BcB.F.Rd.B.convolution_pairing_test_entry (μ : Measure (H E a b)) [IsFiniteMeasureOnCompacts μ] [SFinite μ] [μ.IsMulLeftInvariant]
    (φ₁ φ₂ g : H E a b → ℂ) (h₁ : IsTestH φ₁) (h₂ : IsTestH φ₂) (hg : Continuous g) :
    ∫ y, (∫ z, φ₁ z * φ₂ (z⁻¹ * y) ∂μ) * g y ∂μ = ∫ z, φ₁ z * ∫ w, φ₂ w * g (z * w) ∂μ ∂μ := by sorry
