-- Prove2me | Theorems.hex_39.hex_ec.Thm_GlobalTheory_CompanionTheory_RgEisTestSph_tensor_line
-- name    : GlobalTheory.CompanionTheory.RgEisTestSph.tensor_line
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:06:42.687959+00:00
-- url     : https://prove2.me/theorems/39ec84b9-b1de-4271-a8ec-ae87f1bd5422
-- title:
--   Rg Eis Test Sph: tensor line
-- statement:
--   The Rg Eis Test Sph construction uses the tensor line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalTestFunctionExists.lean#L201-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalTestFunctionExists.lean#L201-L228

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

theorem GlobalTheory.CompanionTheory.RgEisTestSph.tensor_line {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℝ) (φ : 𝓢(ι → mixedSpace k, ℂ))
    (hφ : ∀ u, φ u = (Real.smoothTransition (c - qI u) : ℂ)) (i₀ : ι) (κ : (adStd k).kGL ι)
    (t : 𝔸[k]) :
    schwartzBruhatTensorPi φ
        (finiteTensor fun _ => cosetIndicator (1 : (FractionalIdeal (𝓞 k)⁰ k)ˣ) 0)
        (t • (((κ.1⁻¹ : GL ι 𝔸[k]) : Matrix ι ι 𝔸[k]) *ᵥ Pi.single i₀ 1)) = (Hr c t : ℂ) := by sorry
