-- Prove2me | Theorems.hex_18.hex_b0.Thm_GlobalTheory_Katz_quasiInt_of_cob1_int_of_lin_int
-- name    : GlobalTheory.Katz.quasiInt_of_cob1_int_of_lin_int
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:19:08.915583+00:00
-- url     : https://prove2.me/theorems/18b0c18e-924f-587e-a8f7-06d04e8584e2
-- title:
--   Katz: quasi Int of cob1 int of lin int
-- statement:
--   The Katz construction uses the quasi Int of cob1 int of lin int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KatzQuasiIntegralCriterion.lean#L9-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KatzQuasiIntegralCriterion.lean#L9-L64

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_ff.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreePartIntegralDifferentialOfCoboundaryStatement
import Definitions.hex_13.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KatzQuasiIntegralCriterion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory GlobalTheory.Katz

theorem GlobalTheory.Katz.quasiInt_of_cob1_int_of_lin_int : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k), IsLaw μ → ∀ f : MvPowerSeries (Fin d) (Fr p k), (∀ i, ∃ w : WittVector p k, lin f i = algebraMap (WittVector p k) (Fr p k) w) → cob1 (fun i => Katz.lift p (μ i)) f ∈ intBy p k _ 1 → f ∈ quasiInt p k (Fin d) := by sorry
