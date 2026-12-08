-- Prove2me | Theorems.hex_1c.hex_11.Thm_GlobalTheory_FinPl_Comm_DualCosets_dualInd_supp
-- name    : GlobalTheory.FinPl.Comm.DualCosets.dualInd_supp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T00:22:28.236543+00:00
-- url     : https://prove2.me/theorems/1c11fe83-f74f-545e-a9fe-121a17e9601e
-- title:
--   Dual Cosets: dual Ind supp
-- statement:
--   The Dual Cosets construction uses the dual Ind supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FourierPairingCharIndicatorDualLatticeCosets.lean#L94-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FourierPairingCharIndicatorDualLatticeCosets.lean#L94-L99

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

theorem GlobalTheory.FinPl.Comm.DualCosets.dualInd_supp (q : Unif k) (L : Submodule 𝒪[k] (n → k)) (η : n → k) (h : dualInd L η ≠ 0) :
    InDual L (q.1 • η) := by sorry
