-- Prove2me | Theorems.hex_41.hex_b2.Thm_GlobalTheory_FixedNormCls_isOpen_valued_lt_one
-- name    : GlobalTheory.FixedNormCls.isOpen_valued_lt_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:47:04.566123+00:00
-- url     : https://prove2.me/theorems/41b287d4-0da8-5259-90b9-0639869a5dd5
-- title:
--   Fixed Norm Cls: is Open valued lt one
-- statement:
--   The Fixed Norm Cls construction uses the is Open valued lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormOutsideFiniteSet.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormOutsideFiniteSet.lean#L26-L27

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

theorem GlobalTheory.FixedNormCls.isOpen_valued_lt_one (v : HeightOneSpectrum ℤ) : IsOpen {x : v.adicCompletion ℚ | Valued.v x < 1} := by sorry
