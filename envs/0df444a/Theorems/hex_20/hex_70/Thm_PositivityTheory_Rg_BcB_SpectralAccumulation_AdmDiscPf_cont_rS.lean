-- Prove2me | Theorems.hex_20.hex_70.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_AdmDiscPf_cont_rS
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.AdmDiscPf.cont_rS
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-11T05:50:23.242978+00:00
-- url     : https://prove2.me/theorems/2070b670-510c-5742-ae6c-380b9826d650
-- title:
--   Adm Disc Pf: cont r S
-- statement:
--   The Adm Disc Pf construction uses the cont r S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/ContinuousAdmissibleReps/AdmissibleDiscreteSpaces.lean#L111-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/ContinuousAdmissibleReps/AdmissibleDiscreteSpaces.lean#L111-L121

import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_31.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PPrAdm
import Definitions.hex_8e.hex_d4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_ContinuousAdmissibleReps_AdmissibleDiscreteSpaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.LevelTypeProj PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.AdmDiscPf
variable {E : Type} [Field E] {n : ℕ}

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.AdmDiscPf.cont_rS (W : Submodule ℂ (Kinf E n → ℂ)) :
    ∀ u ∈ rS (lI (W ⊓ contK E n)), Continuous u := by sorry
