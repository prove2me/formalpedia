-- Prove2me | Theorems.hex_38.hex_49.Thm_GlobalTheory_TorsionForm_FlatAcyc_dz_mul_leibniz
-- name    : GlobalTheory.TorsionForm.FlatAcyc.dz_mul_leibniz
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:32:05.186702+00:00
-- url     : https://prove2.me/theorems/3849e487-64de-45df-9c29-f62c1094d559
-- title:
--   Flat Acyc: dz mul leibniz
-- statement:
--   The Flat Acyc construction uses the dz mul leibniz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L197-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L197-L202

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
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
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [SMul ℂ V]

theorem GlobalTheory.TorsionForm.FlatAcyc.dz_mul_leibniz {φ ψ : V → ℂ} {P : V} (hφ : DifferentiableAt ℝ φ P)
    (hψ : DifferentiableAt ℝ ψ P) (v : V) :
    d10 (fun Q => φ Q * ψ Q) P v = d10 φ P v * ψ P + φ P * d10 ψ P v := by sorry
