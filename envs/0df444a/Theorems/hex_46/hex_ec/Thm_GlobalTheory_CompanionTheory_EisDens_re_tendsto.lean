-- Prove2me | Theorems.hex_46.hex_ec.Thm_GlobalTheory_CompanionTheory_EisDens_re_tendsto
-- name    : GlobalTheory.CompanionTheory.EisDens.re_tendsto
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:07:00.373559+00:00
-- url     : https://prove2.me/theorems/46ec6b8e-591e-5f4b-925f-24da1e4bf2ec
-- title:
--   Eis Dens: re tendsto
-- statement:
--   The Eis Dens construction uses the re tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralLeOfMinor.lean#L315-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralLeOfMinor.lean#L315-L320

import Mathlib
import Definitions.hex_99.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_EmDefs
import Definitions.hex_2a.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralLeOfMinor
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem GlobalTheory.CompanionTheory.EisDens.re_tendsto {X : Type} [MeasurableSpace X] (m : ℕ → Measure X) (ν : Measure X) (f : X → ℝ)
    (hf : ∀ j, Integrable f (m j)) (hfν : Integrable f ν)
    (h : Tendsto (fun j => ∫ z, ((f z : ℝ) : ℂ) ∂m j) atTop (𝓝 (∫ z, ((f z : ℝ) : ℂ) ∂ν))) :
    Tendsto (fun j => ∫ z, f z ∂m j) atTop (𝓝 (∫ z, f z ∂ν)) := by sorry
