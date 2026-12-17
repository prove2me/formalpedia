-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Choice.IndefiniteRowSideFullHecke.sum_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:30:03.194844+00:00
-- url     : https://prove2.me/submissions/b53211dc-7fde-452a-99df-7fad86c46a3e

import Definitions.hex_d2.hex_a7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_ShufStd
import Definitions.hex_36.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_UnitPowerEqResiduePower
import Definitions.hex_76.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_SumPairSignEqRho

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B
  PositivityTheory.Rg.BcB.F.Choice PositivityTheory.Rg.BcB.F
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Choice PositivityTheory.Rg.BcB.F.Choice.IndefiniteRowSideFullHecke
namespace PositivityTheory.Rg.BcB.F.Choice.IndefiniteRowSideFullHecke
theorem _root_.solution {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) (g : α → ℤ) :
    ∑ k ∈ S, g k = ∑ k, if k ∈ S then g k else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]
end PositivityTheory.Rg.BcB.F.Choice.IndefiniteRowSideFullHecke
