-- Prove2me | Theorems.hex_15.hex_ad.Thm_GroundTheory_Automorphic_Parabolic_diag_ne_zero_of_mem_iwahori
-- name    : GroundTheory.Automorphic.Parabolic.diag_ne_zero_of_mem_iwahori
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T11:19:30.410921+00:00
-- url     : https://prove2.me/theorems/15ad1e74-03cf-4f8b-8154-ace432d0ebb2
-- title:
--   Parabolic: diag ne zero of mem iwahori
-- statement:
--   The Parabolic construction uses the diag ne zero of mem iwahori property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/IwahoriFactorization.lean#L235-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/IwahoriFactorization.lean#L235-L239

import Mathlib
import Definitions.hex_b8.hex_72.Def_GroundTheory_AutomorphicForms_InductionParabolic
import Definitions.hex_14.hex_6f.Def_GroundTheory_AutomorphicForms_AffineBruhat
import Definitions.hex_f3.hex_b1.Def_GroundTheory_AutomorphicForms_IwahoriFactorization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Filter Set
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
local notation "ϖ" => ((GLnLocal.uniformizer F : 𝒪[F]) : F)

theorem GroundTheory.Automorphic.Parabolic.diag_ne_zero_of_mem_iwahori {h : GL (Fin n) F} (hh : h ∈ iwahori F n) (a : Fin n) :
    h a a ≠ 0 := by sorry
