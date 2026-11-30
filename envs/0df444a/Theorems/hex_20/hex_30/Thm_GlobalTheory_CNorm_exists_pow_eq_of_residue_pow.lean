-- Prove2me | Theorems.hex_20.hex_30.Thm_GlobalTheory_CNorm_exists_pow_eq_of_residue_pow
-- name    : GlobalTheory.CNorm.exists_pow_eq_of_residue_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:26:22.31053+00:00
-- url     : https://prove2.me/theorems/203040bf-4f9f-5797-9596-991481fa4a7b
-- title:
--   CNorm: exists pow eq of residue pow
-- statement:
--   The CNorm construction uses the exists pow eq of residue pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsEqPowMulPthPowAdicCompletionUnit.lean#L29-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsEqPowMulPthPowAdicCompletionUnit.lean#L29-L43

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_06.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsEqPowMulPthPowAdicCompletionUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm IsLocalRing
open scoped WithZero TensorProduct
open GlobalTheory GlobalTheory.CNorm

theorem GlobalTheory.CNorm.exists_pow_eq_of_residue_pow {R : Type*} [CommRing R] [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] {n : ℕ} (hn : IsUnit (n : R)) {u : R} (hu : IsUnit u)
    (c : ResidueField R) (hc : c ^ n = residue R u) : ∃ v : R, v ^ n = u := by sorry
