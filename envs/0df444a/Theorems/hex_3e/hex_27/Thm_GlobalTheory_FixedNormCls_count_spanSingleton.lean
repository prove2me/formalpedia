-- Prove2me | Theorems.hex_3e.hex_27.Thm_GlobalTheory_FixedNormCls_count_spanSingleton
-- name    : GlobalTheory.FixedNormCls.count_spanSingleton
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:47:15.169587+00:00
-- url     : https://prove2.me/theorems/3e27b844-c33b-53af-8a64-6c9b61b528a9
-- title:
--   Fixed Norm Cls: count span Singleton
-- statement:
--   The Fixed Norm Cls construction uses the count span Singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormOutsideFiniteSet.lean#L183-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormOutsideFiniteSet.lean#L183-L199

import Mathlib
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_b2.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedUnitsFinitelyManyNorms
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_34.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormOutsideFiniteSet
import Theorems.hex_cb.hex_b7.Thm_ReciprocityTheory_Neutral_Bridge_HCFR_count_spanSingleton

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

theorem GlobalTheory.FixedNormCls.count_spanSingleton {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (v : HeightOneSpectrum R) {a : K} (ha : a ≠ 0) :
    FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ a) = -WithZero.log (v.valuation K a) := by sorry
