-- Prove2me | Theorems.hex_1a.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_fixedVectors_comp
-- name    : GroundTheory.Automorphic.Parabolic.fixedVectors_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:24:00.781246+00:00
-- url     : https://prove2.me/theorems/1a8a6a5a-3e3e-5ca9-8b67-9984b5eee7ed
-- title:
--   Parabolic: fixed Vectors comp
-- statement:
--   The Parabolic construction uses the fixed Vectors comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesProduct.lean#L26-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesProduct.lean#L26-L35

import Mathlib
import Definitions.hex_67.hex_a9.Def_GroundTheory_AutomorphicForms_LeviCartan
import Definitions.hex_f9.hex_82.Def_GroundTheory_AutomorphicForms_LeviStagesInduction
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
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
variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H] (e : G ≃ₜ* H)
  {V : Type*} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ H V)

theorem GroundTheory.Automorphic.Parabolic.fixedVectors_comp (K : Subgroup G) :
    fixedVectors (σ.comp e.toMulEquiv.toMonoidHom) K =
      fixedVectors σ (K.map e.toMulEquiv.toMonoidHom) := by sorry
