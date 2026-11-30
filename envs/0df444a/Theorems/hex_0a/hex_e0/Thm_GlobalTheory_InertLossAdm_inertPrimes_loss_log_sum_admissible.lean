-- Prove2me | Theorems.hex_0a.hex_e0.Thm_GlobalTheory_InertLossAdm_inertPrimes_loss_log_sum_admissible
-- name    : GlobalTheory.InertLossAdm.inertPrimes_loss_log_sum_admissible
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:08:08.526949+00:00
-- url     : https://prove2.me/theorems/0ae081d6-6993-567c-a843-7f424a8062a9
-- title:
--   Inert Loss Adm: inert Primes loss log sum admissible
-- statement:
--   The Inert Loss Adm construction uses the inert Primes loss log sum admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPrimesLossLogSumAdmissible.lean#L12-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPrimesLossLogSumAdmissible.lean#L12-L47

import Mathlib
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_ac.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LossSumPrimes
import Definitions.hex_b5.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertLossPrimeSum
import Definitions.hex_9b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPrimesLossLogSumAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
open GlobalTheory GlobalTheory.InertLossAdm

theorem GlobalTheory.InertLossAdm.inertPrimes_loss_log_sum_admissible : ∀ {eps : ℝ} (Fm : FamP eps), 0 < eps → eps < 1 / 52 → ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x, x0 ≤ x → ∀ hx : Fm.x1 < x, ∀ i : Fm.Ix x, Formalism.MainNotions.WeightDegreeSizes.InertPrimeLossBound (Fm.D x i) (Fm.L x i) Fm.GK Fm.cX.err C := by sorry
