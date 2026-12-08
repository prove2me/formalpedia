-- Prove2me | solution 1 for GlobalTheory.FinPl.Comm.DualCosets.inDual_of_lifts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:25:57.256389+00:00
-- url     : https://prove2.me/submissions/354f2854-82e5-4dc8-8ef1-7b40aa921fbe

import Mathlib
import Definitions.hex_13.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceMatrixOfIsNonarchimedeanLocalField
import Definitions.hex_c6.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierPairingPairCharIndicatorDualLatticeIndicaStatement
import Definitions.hex_0b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierPairingPairCharIndicatorCosetIndicatorStatement
import Definitions.hex_bd.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierPairingCharIndicatorDualLatticeCosets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix IsLocalRing GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (cosetInd mainDatum InDual Lifts)
open GlobalTheory.FinPl.Comm (fpair)
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.Comm GlobalTheory.FinPl.Comm.DualCosets
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.FinPl.Comm.DualCosets
theorem _root_.solution {L : Submodule 𝒪[k] (n → k)} {F : n → k} {f : Module.Dual 𝓀[k] (Red L)} (h : Lifts L F f) :
    InDual L F := by
  intro y hy
  obtain ⟨s, hs, -⟩ := h ⟨y, hy⟩
  rw [← hs]
  exact s.2
end GlobalTheory.FinPl.Comm.DualCosets
