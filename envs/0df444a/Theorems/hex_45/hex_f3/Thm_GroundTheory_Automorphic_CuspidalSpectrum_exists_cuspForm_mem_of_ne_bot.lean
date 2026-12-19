-- Prove2me | Theorems.hex_45.hex_f3.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_cuspForm_mem_of_ne_bot
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.exists_cuspForm_mem_of_ne_bot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T01:43:02.159948+00:00
-- url     : https://prove2.me/theorems/45f35bba-45ea-5287-9374-462d4b8bdefb
-- title:
--   Cuspidal Spectrum: exists cusp Form mem of ne bot
-- statement:
--   The Cuspidal Spectrum construction uses the exists cusp Form mem of ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents.lean#L60-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents.lean#L60-L68

import Mathlib
import Definitions.hex_bb.hex_bc.Def_GroundTheory_AutomorphicForms_L2LocalComponents_LocalComponents
import Definitions.hex_4a.hex_b2.Def_GroundTheory_AutomorphicForms_L2LocalComponents_NonEmpty
import Definitions.hex_27.hex_ad.Def_GroundTheory_AutomorphicForms_L2LocalComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.CuspidalSpectrum.exists_cuspForm_mem_of_ne_bot {W : Submodule ℂ (CuspL2 μ)} (hWc : IsClosed (W : Set (CuspL2 μ)))
    (hW : (cuspRepT μ).IsInvariant W) (hW0 : W ≠ ⊥) :
    ∃ φ ∈ centralCuspForms K n, φ ≠ 0 ∧ cuspVecL μ φ ∈ W := by sorry
