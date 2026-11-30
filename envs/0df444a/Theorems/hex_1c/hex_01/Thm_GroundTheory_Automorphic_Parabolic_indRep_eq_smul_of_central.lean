-- Prove2me | Theorems.hex_1c.hex_01.Thm_GroundTheory_Automorphic_Parabolic_indRep_eq_smul_of_central
-- name    : GroundTheory.Automorphic.Parabolic.indRep_eq_smul_of_central
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:24:02.245627+00:00
-- url     : https://prove2.me/theorems/1c01a78c-f8e3-5187-b7d0-9a6ea498453c
-- title:
--   Parabolic: ind Rep eq smul of central
-- statement:
--   The Parabolic construction uses the ind Rep eq smul of central property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L337-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L337-L345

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

theorem GroundTheory.Automorphic.Parabolic.indRep_eq_smul_of_central {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Subgroup G} {W' : Type*} [AddCommGroup W'] [Module ℂ W'] {ρ : Representation ℂ H W'}
    {z : G} (hz : ∀ x, x * z = z * x) (hzH : z ∈ H) {c : ℂ} (hc : ∀ v, ρ ⟨z, hzH⟩ v = c • v)
    (f : indSpace H ρ) : indRep H ρ z f = c • f := by sorry
