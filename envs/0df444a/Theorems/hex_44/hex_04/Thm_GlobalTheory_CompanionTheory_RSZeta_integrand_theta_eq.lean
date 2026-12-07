-- Prove2me | Theorems.hex_44.hex_04.Thm_GlobalTheory_CompanionTheory_RSZeta_integrand_theta_eq
-- name    : GlobalTheory.CompanionTheory.RSZeta.integrand_theta_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:21:12.294337+00:00
-- url     : https://prove2.me/theorems/4404e0af-0816-5c68-ae51-77d90b1e12fb
-- title:
--   RSZeta: integrand theta eq
-- statement:
--   The RSZeta construction uses the integrand theta eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalZetaIntegralFunctionalEquation.lean#L27-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalZetaIntegralFunctionalEquation.lean#L27-L38

import Mathlib
import Definitions.hex_83.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleCpowDetInverseTwist
import Definitions.hex_50.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalZetaIntegralFunctionalEquation
import Theorems.hex_0d.hex_96.Thm_GlobalTheory_CompanionTheory_RSZeta_Aut_inv2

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

theorem GlobalTheory.CompanionTheory.RSZeta.integrand_theta_eq {H : G2 → ℂ} {Φ Φ' : (Fin 2 → 𝔸[ℚ]) → ℂ} (c : HeckeCharacter ℚ) (s : ℂ) (g : G2)
    (hth : th Φ g + Φ 0 = (((Dt g)⁻¹ : ℝ) : ℂ) * (th Φ' (inv2 g) + Φ' 0)) :
    H g * cdet c g * ((Dt g : ℝ) : ℂ) ^ s * th Φ g =
      H g * cdet c g * ((Dt g : ℝ) : ℂ) ^ (s - 1) * th Φ' (inv2 g)
        + Φ' 0 * (H g * cdet c g * ((Dt g : ℝ) : ℂ) ^ (s - 1))
        - Φ 0 * (H g * cdet c g * ((Dt g : ℝ) : ℂ) ^ s) := by sorry
