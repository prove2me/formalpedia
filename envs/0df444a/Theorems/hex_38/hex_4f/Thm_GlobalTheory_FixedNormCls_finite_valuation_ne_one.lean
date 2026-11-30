-- Prove2me | Theorems.hex_38.hex_4f.Thm_GlobalTheory_FixedNormCls_finite_valuation_ne_one
-- name    : GlobalTheory.FixedNormCls.finite_valuation_ne_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:47:16.982604+00:00
-- url     : https://prove2.me/theorems/384f4ce4-ed9a-594a-a837-c0bfcc64e982
-- title:
--   Fixed Norm Cls: finite valuation ne one
-- statement:
--   The Fixed Norm Cls construction uses the finite valuation ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormOutsideFiniteSet.lean#L251-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormOutsideFiniteSet.lean#L251-L256

import Mathlib
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_b2.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedUnitsFinitelyManyNorms
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_34.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormOutsideFiniteSet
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

theorem GlobalTheory.FixedNormCls.finite_valuation_ne_one (L : Type) [Field L] [NumberField L] {x : L} (hx : x ≠ 0) :
    {w : HeightOneSpectrum (𝓞 L) | w.valuation L x ≠ 1}.Finite := by sorry
