-- Prove2me | Theorems.hex_3c.hex_db.Thm_GlobalTheory_CNorm_exists_unit_norm_eq_of_algHom
-- name    : GlobalTheory.CNorm.exists_unit_norm_eq_of_algHom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:13:44.114097+00:00
-- url     : https://prove2.me/theorems/3cdb9a7b-a346-404b-89e5-08a0e8959a08
-- title:
--   CNorm: exists unit norm eq of alg Hom
-- statement:
--   The CNorm construction uses the exists unit norm eq of alg Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsUnitNormEqOfAlgHom.lean#L8-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsUnitNormEqOfAlgHom.lean#L8-L44

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_07.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitNormEqOfAlgHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
open GlobalTheory GlobalTheory.CNorm

theorem GlobalTheory.CNorm.exists_unit_norm_eq_of_algHom : ∀ (K A : Type) [Field K] [CommRing A] [Algebra K A] [Module.Finite K A] [IsReduced A] (ψ : A →ₐ[K] K) (c : K), c ≠ 0 → ∃ y : Aˣ, Algebra.norm K (y : A) = c := by sorry
