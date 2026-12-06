-- Prove2me | Theorems.hex_23.hex_b5.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_BlockCapelli_capS_expand
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockCapelli.capS_expand
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:39:39.640738+00:00
-- url     : https://prove2.me/theorems/23b5146f-2498-5ea8-96c6-0006a647bdd6
-- title:
--   Block Capelli: cap S expand
-- statement:
--   The Block Capelli construction uses the cap S expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PBlocksCapA.lean#L61-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PBlocksCapA.lean#L61-L77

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

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockCapelli.capS_expand {n : Fin 2 → ℕ} (τ : E →+* ℂ) (w : ℂ) (G : Sm E (n 0 + n 1)) {k : ℕ}
    (b : Fin k → Sm E (n 0)) (q : Fin k → Sm E (n 1))
    (hG : ∀ p, G.1 (lev (Ad E) (n 0) (n 1) p) = ∑ i, (b i).1 p.1 * (q i).1 p.2) (p : GA E (n 0) × GA E (n 1)) :
    (capS (n 0) (n 1) τ w G).1 (lev (Ad E) (n 0) (n 1) p) = ∑ i, (b i).1 p.1 * (cap τ w (q i)).1 p.2 := by sorry
