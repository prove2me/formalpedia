-- Prove2me | Theorems.hex_1f.hex_a5.Thm_GroundTheory_Automorphic_Parabolic_coe_parabolicIndMap_apply
-- name    : GroundTheory.Automorphic.Parabolic.coe_parabolicIndMap_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:28:21.28425+00:00
-- url     : https://prove2.me/theorems/1fa5f634-addb-57bf-86c7-237d95eea70a
-- title:
--   Parabolic: coe parabolic Ind Map apply
-- statement:
--   The Parabolic construction uses the coe parabolic Ind Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthSeries.lean#L153-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthSeries.lean#L153-L156

import Mathlib
import Definitions.hex_dc.hex_d3.Def_GroundTheory_AutomorphicForms_FiniteLengthJacquet
import Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces
import Definitions.hex_6c.hex_ff.Def_GroundTheory_AutomorphicForms_FiniteLengthSeries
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
open GroundTheory GroundTheory.Automorphic
open Function Parabolic
universe u
open GroundTheory.Automorphic.Parabolic
open Iwasawa
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β : Fin n → ℕ} {W W' W'' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup W''] [Module ℂ W''] {σ : Representation ℂ (levi F n β) W}
  {σ' : Representation ℂ (levi F n β) W'} {σ'' : Representation ℂ (levi F n β) W''}

theorem GroundTheory.Automorphic.Parabolic.coe_parabolicIndMap_apply (f : Representation.IntertwiningMap σ σ')
    (φ : parabolicIndSpace F n β σ) (x : GL (Fin n) F) :
    ((parabolicIndMap f φ : parabolicIndSpace F n β σ') : GL (Fin n) F → W') x =
      f ((φ : GL (Fin n) F → W) x) := by sorry
