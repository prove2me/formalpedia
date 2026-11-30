-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.unipotentRadical_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:27:43.755535+00:00
-- url     : https://prove2.me/submissions/d9f94bf9-ae9c-4107-bbad-495b1c035d7d

import Mathlib
import Definitions.hex_47.hex_e2.Def_GroundTheory_AutomorphicForms_FiniteLengthSubquotient
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_dc.hex_d3.Def_GroundTheory_AutomorphicForms_FiniteLengthJacquet
import Theorems.hex_08.hex_da.Thm_GroundTheory_Automorphic_Parabolic_eq_iff_eq_of_lt_iff
import Theorems.hex_dc.hex_31.Thm_GroundTheory_Automorphic_Parabolic_blockUpper_congr
import Theorems.hex_09.hex_78.Thm_GroundTheory_Automorphic_Parabolic_mem_unipotentRadical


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
open Function
open GroundTheory.Automorphic.Parabolic
open Function Matrix Iwasawa
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {α α' : Type*} [LinearOrder α] [LinearOrder α'] {β : Fin n → α} {γ : Fin n → α'}
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (h : ∀ i j, β i < β j ↔ γ i < γ j) :
    unipotentRadical F n β = unipotentRadical F n γ := by
  ext g
  rw [mem_unipotentRadical, mem_unipotentRadical, blockUpper_congr h]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun j =>
    imp_congr_left (eq_iff_eq_of_lt_iff h i j)
end GroundTheory.Automorphic.Parabolic
