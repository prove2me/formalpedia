-- Prove2me | Theorems.hex_2f.hex_b5.Thm_GlobalTheory_FixedNormCls_ord_eq_zero_iff
-- name    : GlobalTheory.FixedNormCls.ord_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:47:06.398818+00:00
-- url     : https://prove2.me/theorems/2fb5cdd8-38e0-59eb-9c9e-47c25d2e46b5
-- title:
--   Fixed Norm Cls: ord eq zero iff
-- statement:
--   The Fixed Norm Cls construction uses the ord eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormOutsideFiniteSet.lean#L101-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormOutsideFiniteSet.lean#L101-L109

import Mathlib
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_b2.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedUnitsFinitelyManyNorms
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_34.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormOutsideFiniteSet
import Theorems.hex_1f.hex_d8.Thm_GlobalTheory_SmGL_ord_eq_zero_iff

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

theorem GlobalTheory.FixedNormCls.ord_eq_zero_iff {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) {x : L} (hx : x ≠ 0) :
    ord w x = 0 ↔ w.valuation L x = 1 := by sorry
