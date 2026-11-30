-- Prove2me | Theorems.hex_28.hex_c7.Thm_GlobalTheory_TorsionForm_Pullback_dz_smul_I_scalar
-- name    : GlobalTheory.TorsionForm.Pullback.dz_smul_I_scalar
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:41:05.18293+00:00
-- url     : https://prove2.me/theorems/28c79c88-d59e-57e8-8304-52a53836faf7
-- title:
--   Pullback: dz smul I scalar
-- statement:
--   The Pullback construction uses the dz smul I scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L70-L73

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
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
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable {m : ℕ}

theorem GlobalTheory.TorsionForm.Pullback.dz_smul_I_scalar (f : Pt E g → ℂ) (P v : Pt E g) :
    d10 f P (Complex.I • v) = Complex.I • d10 f P v := by sorry
