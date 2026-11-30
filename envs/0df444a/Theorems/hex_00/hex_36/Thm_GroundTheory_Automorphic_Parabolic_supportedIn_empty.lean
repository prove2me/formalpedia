-- Prove2me | Theorems.hex_00.hex_36.Thm_GroundTheory_Automorphic_Parabolic_supportedIn_empty
-- name    : GroundTheory.Automorphic.Parabolic.supportedIn_empty
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T11:23:43.254798+00:00
-- url     : https://prove2.me/theorems/00366fcf-a63c-41bf-a153-3f9469115625
-- title:
--   Parabolic: supported In empty
-- statement:
--   The Parabolic construction uses the supported In empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaFiltration.lean#L207-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaFiltration.lean#L207-L213

import Mathlib
import Definitions.hex_06.hex_3c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCells
import Definitions.hex_b8.hex_72.Def_GroundTheory_AutomorphicForms_InductionParabolic
import Definitions.hex_6d.hex_71.Def_GroundTheory_AutomorphicForms_GeometricLemmaFiltration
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
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa Topology Set DoubleCoset
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β : Fin n → ℕ} (γ : Fin n → ℕ)
  {W : Type*} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (levi F n β) W)
variable {σ}

theorem GroundTheory.Automorphic.Parabolic.supportedIn_empty : supportedIn σ (∅ : Set (GL (Fin n) F)) = ⊥ := by sorry
