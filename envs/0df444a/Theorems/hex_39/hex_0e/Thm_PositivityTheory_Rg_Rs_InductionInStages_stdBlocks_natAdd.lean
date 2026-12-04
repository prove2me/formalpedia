-- Prove2me | Theorems.hex_39.hex_0e.Thm_PositivityTheory_Rg_Rs_InductionInStages_stdBlocks_natAdd
-- name    : PositivityTheory.Rg.Rs.InductionInStages.stdBlocks_natAdd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:40:36.29107+00:00
-- url     : https://prove2.me/theorems/390eedfd-f83b-5889-aebe-6bed50a37012
-- title:
--   Induction In Stages: std Blocks nat Add
-- statement:
--   The Induction In Stages construction uses the std Blocks nat Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PStagesA.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PStagesA.lean#L28-L33

import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_7f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipLevIntegral
import Definitions.hex_51.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericFiniteByInduction
import Definitions.hex_a4.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PStagesA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InductionInStages
variable {R : Type} [CommRing R] {a d₁ d₂ r s : ℕ}

theorem PositivityTheory.Rg.Rs.InductionInStages.stdBlocks_natAdd (h₁ : ∑ _ : Fin d₁, a = r) (h₂ : ∑ _ : Fin d₂, a = s) (H : ∑ _ : Fin (d₁ + d₂), a = r + s)
    (b : Fin d₂) (i : Fin a) :
    stdBlocks (fun _ : Fin (d₁ + d₂) => a) H ⟨Fin.natAdd d₁ b, i⟩ = Fin.natAdd r (stdBlocks (fun _ : Fin d₂ => a) h₂ ⟨b, i⟩) := by sorry
