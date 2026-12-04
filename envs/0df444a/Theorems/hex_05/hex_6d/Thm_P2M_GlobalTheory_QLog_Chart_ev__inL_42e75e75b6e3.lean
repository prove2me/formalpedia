-- Prove2me | Theorems.hex_05.hex_6d.Thm_P2M_GlobalTheory_QLog_Chart_ev__inL_42e75e75b6e3
-- name    : P2M_GlobalTheory_QLog_Chart_ev__inL_42e75e75b6e3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:42:46.815651+00:00
-- url     : https://prove2.me/theorems/056d30e9-5211-5fac-bd69-1ceae495d887
-- title:
--   P2 M Global Theory QLog Chart ev  in L 42e75e75b6e3: P2 M Global Theory QLog Chart ev  in L 42e75e75b6e3
-- statement:
--   The P2 M Global Theory QLog Chart ev  in L 42e75e75b6e3 construction uses the P2 M Global Theory QLog Chart ev  in L 42e75e75b6e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHausdorffOfProjective.lean#L101-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHausdorffOfProjective.lean#L101-L110

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNatura
import Definitions.hex_2f.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHausdorffOfProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open TensorProduct
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.Chart
open GlobalTheory.CEval
variable {p : ℕ} {O : Type} [CommRing O] [IsHausdorff (Ideal.span {(p : O)}) O]
  {G : PDivGroup p O} {d : ℕ} (c : _root_.GlobalTheory.QLog.Chart G d)

theorem P2M_GlobalTheory_QLog_Chart_ev__inL_42e75e75b6e3 (n : ℕ) (s : MvPowerSeries (Fin d) O) :
    c.ev₂ n (inL s) = c.ev n s ⊗ₜ[O] (1 : G.A n) := by sorry

alias «GlobalTheory».«QLog».«Chart».«ev₂_inL» := P2M_GlobalTheory_QLog_Chart_ev__inL_42e75e75b6e3
