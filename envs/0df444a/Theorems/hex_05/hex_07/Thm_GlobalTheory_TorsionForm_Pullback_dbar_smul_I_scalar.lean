-- Prove2me | Theorems.hex_05.hex_07.Thm_GlobalTheory_TorsionForm_Pullback_dbar_smul_I_scalar
-- name    : GlobalTheory.TorsionForm.Pullback.dbar_smul_I_scalar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:47:00.498878+00:00
-- url     : https://prove2.me/theorems/0507c758-c751-560b-8a51-b68b91bc4d46
-- title:
--   Pullback: dbar smul I scalar
-- statement:
--   The Pullback construction uses the dbar smul I scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L80-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L80-L83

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

theorem GlobalTheory.TorsionForm.Pullback.dbar_smul_I_scalar (f : E → ℂ) (b v : E) :
    d01 f b (Complex.I • v) = -Complex.I • d01 f b v := by sorry
