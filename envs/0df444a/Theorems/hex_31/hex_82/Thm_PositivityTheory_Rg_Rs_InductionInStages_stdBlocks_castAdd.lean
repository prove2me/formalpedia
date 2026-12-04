-- Prove2me | Theorems.hex_31.hex_82.Thm_PositivityTheory_Rg_Rs_InductionInStages_stdBlocks_castAdd
-- name    : PositivityTheory.Rg.Rs.InductionInStages.stdBlocks_castAdd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:40:37.015159+00:00
-- url     : https://prove2.me/theorems/318269bf-9e4e-53a8-bc6b-8020e971f21a
-- title:
--   Induction In Stages: std Blocks cast Add
-- statement:
--   The Induction In Stages construction uses the std Blocks cast Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PStagesA.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PStagesA.lean#L23-L26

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

theorem PositivityTheory.Rg.Rs.InductionInStages.stdBlocks_castAdd (h₁ : ∑ _ : Fin d₁, a = r) (H : ∑ _ : Fin (d₁ + d₂), a = r + s) (b : Fin d₁) (i : Fin a) :
    stdBlocks (fun _ : Fin (d₁ + d₂) => a) H ⟨Fin.castAdd d₂ b, i⟩ = Fin.castAdd s (stdBlocks (fun _ : Fin d₁ => a) h₁ ⟨b, i⟩) := by sorry
