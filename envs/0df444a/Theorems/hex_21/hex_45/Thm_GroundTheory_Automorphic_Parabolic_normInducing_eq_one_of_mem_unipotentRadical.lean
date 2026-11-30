-- Prove2me | Theorems.hex_21.hex_45.Thm_GroundTheory_Automorphic_Parabolic_normInducing_eq_one_of_mem_unipotentRadical
-- name    : GroundTheory.Automorphic.Parabolic.normInducing_eq_one_of_mem_unipotentRadical
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:26:03.289548+00:00
-- url     : https://prove2.me/theorems/2145f857-cc0c-4e3c-aa6a-eec956c4719c
-- title:
--   Parabolic: norm Inducing eq one of mem unipotent Radical
-- statement:
--   The Parabolic construction uses the norm Inducing eq one of mem unipotent Radical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L49-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L49-L68

import Mathlib
import Definitions.hex_8f.hex_72.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviBlock
import Definitions.hex_7e.hex_3a.Def_GroundTheory_AutomorphicForms_FiniteLengthLevi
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
variable {β δ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  (σ : Representation ℂ (levi F n β) W) {w : Equiv.Perm (Fin n)}

theorem GroundTheory.Automorphic.Parabolic.normInducing_eq_one_of_mem_unipotentRadical (b : cellLeviSub F β δ w)
    (hb : ((b : levi F n δ) : GL (Fin n) F) ∈ unipotentRadical F n (β ∘ w)) :
    normInducing σ δ w b = 1 := by sorry
