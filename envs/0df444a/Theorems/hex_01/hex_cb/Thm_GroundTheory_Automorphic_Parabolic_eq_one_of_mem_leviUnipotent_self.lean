-- Prove2me | Theorems.hex_01.hex_cb.Thm_GroundTheory_Automorphic_Parabolic_eq_one_of_mem_leviUnipotent_self
-- name    : GroundTheory.Automorphic.Parabolic.eq_one_of_mem_leviUnipotent_self
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:14:49.785778+00:00
-- url     : https://prove2.me/theorems/01cb96f5-2954-572c-9f8c-89639f721476
-- title:
--   Parabolic: eq one of mem levi Unipotent self
-- statement:
--   The Parabolic construction uses the eq one of mem levi Unipotent self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLeviJacquet.lean#L238-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLeviJacquet.lean#L238-L246

import Mathlib
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_f9.hex_82.Def_GroundTheory_AutomorphicForms_LeviStagesInduction
import Definitions.hex_77.hex_de.Def_GroundTheory_AutomorphicForms_LeviStagesExact
import Definitions.hex_74.hex_6b.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviJacquet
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
open Matrix Iwasawa GLnLocal Topology MeasureTheory Measure
universe u
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β : Fin n → ℕ}
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GroundTheory.Automorphic.Parabolic.eq_one_of_mem_leviUnipotent_self (u : leviUnipotent F n β β) :
    ((u : levi F n β) : GL (Fin n) F) = 1 := by sorry
