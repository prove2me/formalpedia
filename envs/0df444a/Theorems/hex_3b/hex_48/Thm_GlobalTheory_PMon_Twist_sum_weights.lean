-- Prove2me | Theorems.hex_3b.hex_48.Thm_GlobalTheory_PMon_Twist_sum_weights
-- name    : GlobalTheory.PMon.Twist.sum_weights
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:48:22.766504+00:00
-- url     : https://prove2.me/theorems/3b48124b-43d2-59c0-ac48-91bb02aaa1b8
-- title:
--   Twist: sum weights
-- statement:
--   The Twist construction uses the sum weights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTateTwistTotalWeightZeroProof.lean#L79-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTateTwistTotalWeightZeroProof.lean#L79-L109

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_98.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLubinTateCharacterUnramifiedPeriodStatement
import Definitions.hex_d5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScalGLCommute
import Definitions.hex_bb.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasHodgeTateWeightFrameCharacterTwistStatement
import Definitions.hex_a5.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateTwistTotalWeightZeroProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Twist
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]
omit [DecidableEq n]

theorem GlobalTheory.PMon.Twist.sum_weights (r N : ℕ) (hr : 0 < r) (w : Fin r → n → ℤ) (hN : Fintype.card n = N) :
    ∑ m : Fin (r * N), ∑ j, (w ⟨(m : ℕ) % r, Nat.mod_lt _ hr⟩ j + if (m : ℕ) = 0 then -∑ m, ∑ j, w m j else 0) = 0 := by sorry
