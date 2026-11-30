-- Prove2me | Theorems.hex_3f.hex_12.Thm_GlobalTheory_WeightCount_charpoly_lmul_includeRight
-- name    : GlobalTheory.WeightCount.charpoly_lmul_includeRight
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:03:18.683776+00:00
-- url     : https://prove2.me/theorems/3f1247bf-f919-48e9-9238-b2213e69e216
-- title:
--   Weight Count: charpoly lmul include Right
-- statement:
--   The Weight Count construction uses the charpoly lmul include Right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankJointWeightSpaceEqOfCharpoly.lean#L158-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankJointWeightSpaceEqOfCharpoly.lean#L158-L170

import Mathlib
import Definitions.hex_21.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparatingElementRingHomModuleFiniteIntStatement
import Definitions.hex_d7.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankJointWeightSpaceEqOfCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.WeightCount
open Module

theorem GlobalTheory.WeightCount.charpoly_lmul_includeRight (k C : Type) [Field k] [CommRing C] [Module.Free ℤ C]
    [Module.Finite ℤ C] (c : C) :
    LinearMap.charpoly (Algebra.lmul k (k ⊗[ℤ] C)
      ((Algebra.TensorProduct.includeRight : C →ₐ[ℤ] k ⊗[ℤ] C) c)) =
      (LinearMap.charpoly (LinearMap.mulLeft ℤ c)).map (Int.castRingHom k) := by sorry
