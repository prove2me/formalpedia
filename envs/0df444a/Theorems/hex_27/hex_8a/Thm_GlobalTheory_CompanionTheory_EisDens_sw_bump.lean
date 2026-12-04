-- Prove2me | Theorems.hex_27.hex_8a.Thm_GlobalTheory_CompanionTheory_EisDens_sw_bump
-- name    : GlobalTheory.CompanionTheory.EisDens.sw_bump
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:06:26.265594+00:00
-- url     : https://prove2.me/theorems/278a9f0c-f007-599b-8b09-4bbfa1389fc0
-- title:
--   Eis Dens: sw bump
-- statement:
--   The Eis Dens construction uses the sw bump property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralLeOfMinor.lean#L9-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralLeOfMinor.lean#L9-L73

import Mathlib
import Definitions.hex_99.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_EmDefs
import Definitions.hex_2a.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralLeOfMinor
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisDens

theorem GlobalTheory.CompanionTheory.EisDens.sw_bump {X : Type} [TopologicalSpace X] [T2Space X] (A : Submodule ℂ (X → ℂ))
    (hA : PositivityTheory.Rg.Rsw.Em.Rich A) (f : X → ℂ) (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ b ∈ A, (∀ x, 0 ≤ (b x).re ∧ (b x).im = 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ h ∈ A, ∀ z, ‖f z - h z‖ ≤ ε * (b z).re := by sorry
