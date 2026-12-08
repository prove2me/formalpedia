-- Prove2me | solution 1 for GlobalTheory.T.gluedLatticeDatum_mainPart_mem_schwartzBruhat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:02:35.449421+00:00
-- url     : https://prove2.me/submissions/2e2ec349-d835-4ee9-9423-0a0ad7aea8e8

import Mathlib
import Definitions.hex_ba.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GluedLatticeDatumMainPartMemSchwartzBruhat
import Definitions.hex_13.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceMatrixOfIsNonarchimedeanLocalField
import Definitions.hex_b3.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GluedLatticeDatumMainPartMemSchwartzBruhatStatement
import Theorems.hex_e3.hex_4a.Thm_GlobalTheory_FinPl_Comm_mainDatum_mem_SB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix IsLocalRing GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (cosetInd mainDatum)
open GlobalTheory.FinPl.Comm (fpair)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n n' : Type) [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] (q : Unif k) (χ : AddChar 𝓀[k] ℂ) (ε : 𝓀[k]ˣ) (P : Pair k n') (Q : Pair k n), mainDatum q χ ε P Q ∈ SB (Matrix n n' k) := by
  first | exact @GlobalTheory.FinPl.Comm.mainDatum_mem_SB | exact GlobalTheory.FinPl.Comm.mainDatum_mem_SB | (intros; apply GlobalTheory.FinPl.Comm.mainDatum_mem_SB <;> assumption)
end _root_.GlobalTheory.T
