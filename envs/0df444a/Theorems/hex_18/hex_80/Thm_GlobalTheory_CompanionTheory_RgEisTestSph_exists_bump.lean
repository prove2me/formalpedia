-- Prove2me | Theorems.hex_18.hex_80.Thm_GlobalTheory_CompanionTheory_RgEisTestSph_exists_bump
-- name    : GlobalTheory.CompanionTheory.RgEisTestSph.exists_bump
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:02:22.704144+00:00
-- url     : https://prove2.me/theorems/1880e100-ad88-57da-8564-8663b8f2aac1
-- title:
--   Rg Eis Test Sph: exists bump
-- statement:
--   The Rg Eis Test Sph construction uses the exists bump property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalTestFunctionExists.lean#L82-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalTestFunctionExists.lean#L82-L93

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_ef.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalTestFunctionExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology NumberField.mixedEmbedding
open scoped NumberField.AdeleRing SchwartzMap ContDiff Classical nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisTestSph
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix PositivityTheory.RgEis
variable {k : Type} [Field k] [NumberField k]

theorem GlobalTheory.CompanionTheory.RgEisTestSph.exists_bump {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (q : E → ℝ) (hq : ContDiff ℝ (∞) q) (hb : ∀ c, Bornology.IsBounded {x | q x ≤ c}) (c : ℝ) :
    ∃ f : 𝓢(E, ℂ), ∀ x, f x = (Real.smoothTransition (c - q x) : ℂ) := by sorry
