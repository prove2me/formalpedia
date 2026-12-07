-- Prove2me | Theorems.hex_03.hex_97.Thm_GlobalTheory_CompanionTheory_GamEquiv_gam_equiv
-- name    : GlobalTheory.CompanionTheory.GamEquiv.gam_equiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:09:16.090481+00:00
-- url     : https://prove2.me/theorems/03979c82-1e13-5aa7-9c3f-3c413c694e90
-- title:
--   Gam Equiv: gam equiv
-- statement:
--   The Gam Equiv construction uses the gam equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GammaFactorTransportRingEquiv.lean#L246-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GammaFactorTransportRingEquiv.lean#L246-L250

import Mathlib
import Definitions.hex_12.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_LocalFunctionalEquationFinite
import Definitions.hex_65.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GammaFactorTransportRingEquiv
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel Topology NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GamEquiv
variable {F F' : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']

theorem GlobalTheory.CompanionTheory.GamEquiv.gam_equiv : ∀ (F F' : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F'] [MeasurableSpace F'] [BorelSpace F'] (φ : F ≃+* F'), Continuous φ → Continuous φ.symm → ∀ ψ : AddChar F' Circle, Continuous ψ → ψ ≠ 1 → ∀ μ : F'ˣ →* ℂˣ, IsUnit1 μ → ∀ s : ℂ, gam (ψ.compAddMonoidHom (φ : F →+ F')) (μ.comp (Units.map (φ : F →* F'))) s = gam ψ μ s := by sorry
