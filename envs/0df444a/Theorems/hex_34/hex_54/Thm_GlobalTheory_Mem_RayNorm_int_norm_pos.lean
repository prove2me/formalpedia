-- Prove2me | Theorems.hex_34.hex_54.Thm_GlobalTheory_Mem_RayNorm_int_norm_pos
-- name    : GlobalTheory.Mem.RayNorm.int_norm_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:26:24.086804+00:00
-- url     : https://prove2.me/theorems/34542ac7-eb11-53c8-a41f-5abf4b24f12c
-- title:
--   Ray Norm: int norm pos
-- statement:
--   The Ray Norm construction uses the int norm pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AbsNormModEqOneOfPrincipalRayClass.lean#L10-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AbsNormModEqOneOfPrincipalRayClass.lean#L10-L58

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_65.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeNormOfKummer
import Definitions.hex_cc.hex_dc.Def_Development_AbelianVarietyTheory_Counterexamples_AdelicSplittingExamples_LocalConditionsOfGlobal
import Definitions.hex_68.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsNormModEqOneOfPrincipalRayClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RayNorm

theorem GlobalTheory.Mem.RayNorm.int_norm_pos (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] {x : 𝓞 K} (hx : x ≠ 0) :
    0 < Algebra.norm ℤ x := by sorry
