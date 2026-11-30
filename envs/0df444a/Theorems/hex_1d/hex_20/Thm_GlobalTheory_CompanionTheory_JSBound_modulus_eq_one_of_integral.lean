-- Prove2me | Theorems.hex_1d.hex_20.Thm_GlobalTheory_CompanionTheory_JSBound_modulus_eq_one_of_integral
-- name    : GlobalTheory.CompanionTheory.JSBound.modulus_eq_one_of_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:51:36.255885+00:00
-- url     : https://prove2.me/theorems/1d204938-8542-5397-8c49-baf5048e9d2f
-- title:
--   JSBound: modulus eq one of integral
-- statement:
--   The JSBound construction uses the modulus eq one of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusEqOneOfIntegral.lean#L22-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusEqOneOfIntegral.lean#L22-L43

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_29.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusEqOneOfIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSBound
open PositivityTheory.JacquetShalikaLocal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.JSBound.modulus_eq_one_of_integral {a : F} (ha : a ≠ 0) (h₁ : a ∈ 𝒪[F]) (h₂ : a⁻¹ ∈ 𝒪[F]) :
    Measures.modulus a = 1 := by sorry
