-- Prove2me | Theorems.hex_25.hex_81.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_BlockCapelli_qdet_slice
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockCapelli.qdet_slice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:39:46.387554+00:00
-- url     : https://prove2.me/theorems/2581e0b7-ec1b-5d18-9f0f-c6ac6fb37ce4
-- title:
--   Block Capelli: qdet slice
-- statement:
--   The Block Capelli construction uses the qdet slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PBlocksCapA.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PBlocksCapA.lean#L13-L27

import Definitions.hex_b2.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PBlocksDefs
import Definitions.hex_76.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_InfInd2Holds
import Definitions.hex_2b.hex_1e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PBlocksCapA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.CompanionTheory.CTFin GlobalTheory.BlockCap PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockCapelli
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockCapelli.qdet_slice {n : Fin 2 → ℕ} (h : ∑ i, n i = n 0 + n 1) (τ : E →+* ℂ) (i : Fin 2) (w : ℂ)
    (ψ : Sm E (n 0 + n 1)) (m : ∀ j, GA E (n j)) (θ : Sm E (n i))
    (hθ : ∀ y, ψ.1 (leviEmb (Ad E) (stdBlocks n h) (Function.update m i y)) = θ.1 y) :
    (Formalism.REAL.qdet (fun p q : Fin (n i) => Eop (a := n 0 + n 1) τ (stdBlocks n h ⟨i, p⟩) (stdBlocks n h ⟨i, q⟩)) w ψ).1
      (leviEmb (Ad E) (stdBlocks n h) m) = (Formalism.REAL.qdet (Eop (a := n i) τ) w θ).1 (m i) := by sorry
