-- Prove2me | Theorems.hex_48.hex_7b.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Lim5_concl_subseq
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5.concl_subseq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:19:35.207497+00:00
-- url     : https://prove2.me/theorems/487b9d49-bc39-5ba0-8778-783a47c35660
-- title:
--   Lim5: concl subseq
-- statement:
--   The Lim5 construction uses the concl subseq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/TwistStripLimits/ConclSubseq.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/TwistStripLimits/ConclSubseq.lean#L48-L52

import Definitions.hex_88.hex_c5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_Bounds
import Definitions.hex_07.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PAscAll
import Definitions.hex_db.hex_81.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PExpFin
import Definitions.hex_bb.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PExpTw
import Definitions.hex_95.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PChord
import Definitions.hex_00.hex_e0.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_ProjOf
import Definitions.hex_f9.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSliceTens
import Definitions.hex_85.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSlice
import Definitions.hex_91.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PrHolds
import Definitions.hex_b0.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMap
import Definitions.hex_f6.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_SqIntCritHolds
import Definitions.hex_d9.hex_a0.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_TopNeg
import Definitions.hex_4c.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_NormalisedExistence_ExistsNormed
import Definitions.hex_cf.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_DiagonalInfinityValues_InfGLValDiag
import Definitions.hex_b5.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_ConclSubseq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5.concl_subseq {N : ℕ} {Ω : ∀ M : ℕ, Set (Submodule ℂ (Kinf E M → ℂ))}
    {Θ : ∀ M : ℕ, Set (Subgroup (GL (Fin M) (Af E)))} {V : ℕ → Submodule ℂ (Sm E N)} {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (h : Concl Ω Θ (V ∘ ψ)) : Concl Ω Θ V := by sorry
