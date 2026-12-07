-- Prove2me | Theorems.hex_40.hex_cf.Thm_GlobalTheory_CompanionTheory_RSZeta_differentiable_Zp
-- name    : GlobalTheory.CompanionTheory.RSZeta.differentiable_Zp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:10.739319+00:00
-- url     : https://prove2.me/theorems/40cf921f-a8be-5ab9-af70-60965a67e9fd
-- title:
--   RSZeta: differentiable Zp
-- statement:
--   The RSZeta construction uses the differentiable Zp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiablePartialZetaIntegral.lean#L67-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiablePartialZetaIntegral.lean#L67-L96

import Mathlib
import Definitions.hex_83.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleCpowDetInverseTwist
import Definitions.hex_da.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiablePartialZetaIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSZeta

theorem GlobalTheory.CompanionTheory.RSZeta.differentiable_Zp (μ : Measure G2) (𝓕 : Set G2) (mK : Measure KA) (𝓓 : Set Jd) (H : G2 → ℂ)
    (Φ : (Fin 2 → 𝔸[ℚ]) → ℂ) (c : HeckeCharacter ℚ) (h3 : Ad3.R.G3) (h0 : Set0 μ 𝓕 mK 𝓓) (hH : Aut H)
    (hΦ : Φ ∈ Adele2.schwartzBruhat2 ℚ) : Differentiable ℂ (GlobalTheory.CompanionTheory.RSZeta.Zp μ 𝓕 H c Φ) := by sorry
