-- Prove2me | Theorems.hex_19.hex_ae.Thm_GlobalTheory_AzumayaResidue_mem_smul_top_of_one_tmul_eq_zero
-- name    : GlobalTheory.AzumayaResidue.mem_smul_top_of_one_tmul_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:28:57.877019+00:00
-- url     : https://prove2.me/theorems/19ae9ea6-1081-4c72-b114-b587cd68374e
-- title:
--   Azumaya Residue: mem smul top of one tmul eq zero
-- statement:
--   The Azumaya Residue construction uses the mem smul top of one tmul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsResidueIdempotent.lean#L89-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsResidueIdempotent.lean#L89-L94

import Mathlib
import Definitions.hex_16.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaBaseChange
import Definitions.hex_cd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOneTmulEq
import Definitions.hex_9d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsResidueIdempotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open scoped TensorProduct
open GlobalTheory GlobalTheory.AzumayaResidue

theorem GlobalTheory.AzumayaResidue.mem_smul_top_of_one_tmul_eq_zero (A : Type) [CommRing A] [IsLocalRing A] (Λ : Type)
    [Ring Λ] [Algebra A Λ] (y : Λ) (h : (1 : ResidueField A) ⊗ₜ[A] y = 0) :
    y ∈ (maximalIdeal A) • (⊤ : Submodule A Λ) := by sorry
