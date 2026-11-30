-- Prove2me | Theorems.hex_32.hex_f6.Thm_GroundTheory_Automorphic_Parabolic_mulSingle_scalar_apply
-- name    : GroundTheory.Automorphic.Parabolic.mulSingle_scalar_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:15:04.66024+00:00
-- url     : https://prove2.me/theorems/32f61eac-29fa-5b4a-8adb-74e80fc36c04
-- title:
--   Parabolic: mul Single scalar apply
-- statement:
--   The Parabolic construction uses the mul Single scalar apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLeviBlock.lean#L124-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLeviBlock.lean#L124-L135

import Mathlib
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_2f.hex_e1.Def_GroundTheory_AutomorphicForms_CuspidalSplitting
import Definitions.hex_8f.hex_72.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {δ : Fin n → ℕ}

theorem GroundTheory.Automorphic.Parabolic.mulSingle_scalar_apply {a : Set.range δ} {z : GL (Fin (blockSize δ a)) F} {s : F}
    (hz : ((z : GL (Fin (blockSize δ a)) F) : Matrix (Fin (blockSize δ a)) (Fin (blockSize δ a)) F) =
      Matrix.scalar (Fin (blockSize δ a)) s) (b : Set.range δ) (k l : Fin (blockSize δ b)) :
    ((Pi.mulSingle (M := fun b : Set.range δ => GL (Fin (blockSize δ b)) F) a z b :
      GL (Fin (blockSize δ b)) F) : Matrix (Fin (blockSize δ b)) (Fin (blockSize δ b)) F) k l =
      if k = l then (if b = a then s else 1) else 0 := by sorry
