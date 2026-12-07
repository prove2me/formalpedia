-- Prove2me | Theorems.hex_20.hex_08.Thm_GlobalTheory_CompanionTheory_MHInt_lintegral_indicator_modulus_rpow_lt_top
-- name    : GlobalTheory.CompanionTheory.MHInt.lintegral_indicator_modulus_rpow_lt_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:15:15.718297+00:00
-- url     : https://prove2.me/theorems/20084642-486f-5ec9-b355-2cf1f392c518
-- title:
--   MHInt: lintegral indicator modulus rpow lt top
-- statement:
--   The MHInt construction uses the lintegral indicator modulus rpow lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralBoundedModulusPowerFinite.lean#L11-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralBoundedModulusPowerFinite.lean#L11-L64

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_c2.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralBoundedModulusPowerFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GJTwo
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MHInt

theorem GlobalTheory.CompanionTheory.MHInt.lintegral_indicator_modulus_rpow_lt_top :
    ForS fun F _ _ _ _ _ _ _ => ∀ B e : ℝ, 0 < e →
      ∫⁻ a : Fˣ, Set.indicator {a : Fˣ | (modulus (a : F) : ℝ) ≤ B}
        (fun a => ENNReal.ofReal ((modulus (a : F) : ℝ) ^ e)) a ∂multHaar F < ⊤ := by sorry
