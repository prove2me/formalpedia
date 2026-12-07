-- Prove2me | Theorems.hex_3a.hex_bb.Thm_GlobalTheory_CompanionTheory_NewformLiftCuspidality_setIntegral_comp
-- name    : GlobalTheory.CompanionTheory.NewformLiftCuspidality.setIntegral_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:13:48.579806+00:00
-- url     : https://prove2.me/theorems/3abb99f8-5532-5621-a03a-158197e9fa36
-- title:
--   Newform Lift Cuspidality: set Integral comp
-- statement:
--   The Newform Lift Cuspidality construction uses the set Integral comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspidality.lean#L81-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspidality.lean#L81-L94

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_ed.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftCuspidality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftCuspidality
open Ad3 Ad3.R

theorem GlobalTheory.CompanionTheory.NewformLiftCuspidality.setIntegral_comp (T : 𝔸[ℚ] ≃ₜ 𝔸[ℚ]) (σ : ℚ ≃ ℚ)
    (hT : ∀ (q : ℚ) x, T (algebraMap ℚ 𝔸[ℚ] q + x) = algebraMap ℚ 𝔸[ℚ] (σ q) + T x)
    (hm : MeasurePreserving T (adeleMeasure ℚ) (adeleMeasure ℚ)) (h : 𝔸[ℚ] → ℂ)
    (hh : ∀ (q : ℚ) x, h (algebraMap ℚ 𝔸[ℚ] q + x) = h x) :
    ∫ x in fundamentalSet ℚ, h (T x) ∂adeleMeasure ℚ = ∫ x in fundamentalSet ℚ, h x ∂adeleMeasure ℚ := by sorry
