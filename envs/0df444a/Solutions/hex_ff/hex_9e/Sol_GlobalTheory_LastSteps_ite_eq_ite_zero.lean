-- Prove2me | solution 1 for GlobalTheory.LastSteps.ite_eq_ite_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:50:11.95524+00:00
-- url     : https://prove2.me/submissions/dd1be52c-d419-40c1-8246-a6e1a1ab92b4

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TopStep GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
noncomputable section
open GlobalTheory GlobalTheory.LastSteps
namespace GlobalTheory.LastSteps
theorem _root_.solution {α : Type} [Zero α] {p q : Prop} {_ : Decidable p} {_ : Decidable q} {a b : α} (h : p ↔ q)
    (h' : q → a = b) : (if p then a else 0) = if q then b else 0 := by
  by_cases hq : q
  · rw [if_pos hq, if_pos (h.2 hq), h' hq]
  · rw [if_neg hq, if_neg (fun hp => hq (h.1 hp))]
end GlobalTheory.LastSteps
