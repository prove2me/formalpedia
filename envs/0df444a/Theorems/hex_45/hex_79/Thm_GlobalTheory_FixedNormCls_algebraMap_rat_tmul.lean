-- Prove2me | Theorems.hex_45.hex_79.Thm_GlobalTheory_FixedNormCls_algebraMap_rat_tmul
-- name    : GlobalTheory.FixedNormCls.algebraMap_rat_tmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:47:20.58648+00:00
-- url     : https://prove2.me/theorems/45793b9e-a452-573c-98aa-1ad822d80ff8
-- title:
--   Fixed Norm Cls: algebra Map rat tmul
-- statement:
--   The Fixed Norm Cls construction uses the algebra Map rat tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormOutsideFiniteSet.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormOutsideFiniteSet.lean#L16-L20

import Mathlib
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_b2.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedUnitsFinitelyManyNorms
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_34.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormOutsideFiniteSet
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.FixedNormCls

theorem GlobalTheory.FixedNormCls.algebraMap_rat_tmul {K L : Type} [Field K] [Algebra ℚ K] [Field L] [Algebra ℚ L] (q : ℚ) :
    algebraMap K (K ⊗[ℚ] L) (algebraMap ℚ K q) = (1 : K) ⊗ₜ[ℚ] algebraMap ℚ L q := by sorry
