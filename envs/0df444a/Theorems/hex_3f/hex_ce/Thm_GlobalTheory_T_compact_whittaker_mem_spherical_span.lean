-- Prove2me | Theorems.hex_3f.hex_ce.Thm_GlobalTheory_T_compact_whittaker_mem_spherical_span
-- name    : GlobalTheory.T.compact_whittaker_mem_spherical_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:18:44.370828+00:00
-- url     : https://prove2.me/theorems/3fce461f-fd52-5b28-b8cb-f78ef47f758f
-- title:
--   T: compact whittaker mem spherical span
-- statement:
--   The T construction uses the compact whittaker mem spherical span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactWhittakerMemSphericalSpanStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactWhittakerMemSphericalSpanStatement.lean#L13-L14

import Mathlib
import Definitions.hex_fc.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactWhittakerMemSphericalSpan
import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_73.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactWhittakerMemSphericalSpanStatement
import Theorems.hex_89.hex_6b.Thm_GlobalTheory_CompanionTheory_DualHol_TemperedBoundGL2_span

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
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.compact_whittaker_mem_spherical_span : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (χ : AddChar F Circle), IsStd χ → ∀ c₁ c₂ : Fˣ →* ℂˣ, IsUnit1 c₁ → IsUnit1 c₂ → IsUnramifiedChar c₁ → IsUnramifiedChar c₂ → ∀ Φ : F × F → ℂ, IsLocallyConstant Φ → HasCompactSupport Φ → GL2LocalData.WcS χ c₁ c₂ Φ ∈ Submodule.span ℂ {f : GL (Fin 2) F → ℂ | ∃ h : GL (Fin 2) F, f = fun g => Spherical.sphericalWhittaker (Circle.coeHom.compAddChar χ) ![c₁ (unifUnit F), c₂ (unifUnit F)] (g * h)} := by sorry
