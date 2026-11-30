-- Prove2me | Theorems.hex_13.hex_e2.Thm_GlobalTheory_CompanionTheory_RgEisTestSph_zeta_ne
-- name    : GlobalTheory.CompanionTheory.RgEisTestSph.zeta_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:02:25.413685+00:00
-- url     : https://prove2.me/theorems/13e2bd26-fba3-5eb3-ac17-a448fd4222f4
-- title:
--   Rg Eis Test Sph: zeta ne
-- statement:
--   The Rg Eis Test Sph construction uses the zeta ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalTestFunctionExists.lean#L230-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalTestFunctionExists.lean#L230-L284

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

theorem GlobalTheory.CompanionTheory.RgEisTestSph.zeta_ne (c : ℝ) (hc : (Fintype.card (InfinitePlace k) : ℝ) + 1 ≤ c)
    (φ : 𝓢(mixedSpace k, ℂ)) (hφ : ∀ u, φ u = (Real.smoothTransition (c - q₀ u) : ℂ))
    {x : ℝ} (hx : 1 < x) :
    globalZeta (fun t : 𝔸[k] => (Hr c t : ℂ)) 1 x ≠ 0 := by sorry
