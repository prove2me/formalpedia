-- Prove2me | Theorems.hex_0f.hex_63.Thm_GroundTheory_Automorphic_Parabolic_exact_parabolicIndMap
-- name    : GroundTheory.Automorphic.Parabolic.exact_parabolicIndMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:23:43.511378+00:00
-- url     : https://prove2.me/theorems/0f63f37b-78a3-5c0e-98ac-9b13a99672c5
-- title:
--   Parabolic: exact parabolic Ind Map
-- statement:
--   The Parabolic construction uses the exact parabolic Ind Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthSeries.lean#L173-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthSeries.lean#L173-L183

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

theorem GroundTheory.Automorphic.Parabolic.exact_parabolicIndMap (f : Representation.IntertwiningMap σ σ')
    (g : Representation.IntertwiningMap σ' σ'') (hf : Injective f) (hfg : Exact f g) :
    Exact (parabolicIndMap f) (parabolicIndMap g) := by sorry
