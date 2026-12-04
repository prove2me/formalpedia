-- Prove2me | Theorems.hex_2c.hex_84.Thm_GlobalTheory_CompanionTheory_GunrJt_integral_of_factor
-- name    : GlobalTheory.CompanionTheory.GunrJt.integral_of_factor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:27:22.245752+00:00
-- url     : https://prove2.me/theorems/2c84770e-5347-5c1d-9ba7-574be8d8b2f9
-- title:
--   Gunr Jt: integral of factor
-- statement:
--   The Gunr Jt construction uses the integral of factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelJointReduction.lean#L14-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelJointReduction.lean#L14-L100

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_a3.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeriesEqDens
import Definitions.hex_3c.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeVolumeUnramifiedStatement
import Definitions.hex_93.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelCharactersUnramifiedStatement
import Definitions.hex_66.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelJointReduction
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GunrJt
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gunr Filter
open scoped TensorProduct

theorem GlobalTheory.CompanionTheory.GunrJt.integral_of_factor {V P Q : Type} [AddCommGroup V] [MeasurableSpace V] [MeasurableAdd V] (μ : Measure V)
    [μ.IsAddLeftInvariant] [AddCommGroup P] [AddCommGroup Q] [Fintype Q] (ι : P →+ V) (hι : Function.Injective ι)
    (r : P →+ Q) (hr : Function.Surjective r) (hH : MeasurableSet (ι '' {x | r x = 0}))
    (hvol : μ (Set.range ι) = 1) (f : V → ℂ) (g : Q → ℂ) (hf : ∀ x, f (ι x) = g (r x))
    (hf0 : ∀ y, y ∉ Set.range ι → f y = 0) :
    ∫ y, f y ∂μ = ((Fintype.card Q : ℂ))⁻¹ * ∑ c, g c := by sorry
