-- Prove2me | Theorems.hex_2e.hex_9b.Thm_GlobalTheory_QuasiPeriodicExp_fibre_exp
-- name    : GlobalTheory.QuasiPeriodicExp.fibre_exp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:18:55.117389+00:00
-- url     : https://prove2.me/theorems/2e9bb715-f426-5c4e-96d4-1536c3d426cf
-- title:
--   Quasi Periodic Exp: fibre exp
-- statement:
--   The Quasi Periodic Exp construction uses the fibre exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaQuasiPeriodicNormalForm.lean#L46-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaQuasiPeriodicNormalForm.lean#L46-L94

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_48.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusFundamentalDomainCovers
import Definitions.hex_70.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmooth
import Definitions.hex_80.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaQuasiPeriodicNormalForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.QuasiPeriodicExp

theorem GlobalTheory.QuasiPeriodicExp.fibre_exp {g : ℕ} {A : Matrix (Fin g) (Fin g) ℂ} (hA : (A.map Complex.im).det ≠ 0)
    {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f) (hf0 : ∀ z, f z ≠ 0)
    (hper : ∀ l ∈ stdLat g, ∃ c : ℂ, ∀ z, f (z + per A l) = c * f z) (z : Fin g → ℂ) :
    f z = f 0 * Complex.exp ((fun k => (f 0)⁻¹ * fderiv ℂ f 0 (Pi.single k 1)) ⬝ᵥ z) := by sorry
