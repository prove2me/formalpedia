-- Prove2me | Theorems.hex_31.hex_a4.Thm_GlobalTheory_HTSummand_le_pow_smul_of_le_smul
-- name    : GlobalTheory.HTSummand.le_pow_smul_of_le_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:39:33.663783+00:00
-- url     : https://prove2.me/theorems/31a48c87-5fad-5f27-8843-945bd3c05360
-- title:
--   HTSummand: le pow smul of le smul
-- statement:
--   The HTSummand construction uses the le pow smul of le smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveTensorOfFibreProjective.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveTensorOfFibreProjective.lean#L29-L35

import Mathlib
import Definitions.hex_16.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorModOfTmul
import Definitions.hex_07.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveTensorOfFibreProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.HTSummand

theorem GlobalTheory.HTSummand.le_pow_smul_of_le_smul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (I : Ideal R)
    (K : Submodule R M) (hK : K ≤ I • K) (j : ℕ) : K ≤ (I ^ j) • K := by sorry
