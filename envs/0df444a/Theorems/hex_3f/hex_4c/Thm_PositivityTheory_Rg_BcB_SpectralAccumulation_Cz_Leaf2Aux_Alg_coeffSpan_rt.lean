-- Prove2me | Theorems.hex_3f.hex_4c.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_Leaf2Aux_Alg_coeffSpan_rt
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Alg.coeffSpan_rt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:34:58.144565+00:00
-- url     : https://prove2.me/theorems/3f4c0242-1d86-504f-8a7d-01ac084d6998
-- title:
--   Alg: coeff Span rt
-- statement:
--   The Alg construction uses the coeff Span rt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/CptRepMemTypePart.lean#L67-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/CptRepMemTypePart.lean#L67-L79

import Definitions.hex_c8.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_GrowPHolds
import Definitions.hex_91.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PrHolds
import Definitions.hex_f5.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_CptRepMemTypePart
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory ComplexConjugate
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CapOrth GlobalTheory.LevelTypeProj GlobalTheory.PRep
  GlobalTheory.CuspRep.LocEx PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.PrAdm
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Alg
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Alg.coeffSpan_rt {K Y : Type} [Group K] [AddCommGroup Y] [Module ℂ Y] (ρ : Representation ℂ K Y)
    {f : K → ℂ} (hf : f ∈ GlobalTheory.Published.AutFin.coeffSpan ρ) (k₀ : K) :
    (fun k => f (k * k₀)) ∈ GlobalTheory.Published.AutFin.coeffSpan ρ := by sorry
