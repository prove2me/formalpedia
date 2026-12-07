-- Prove2me | Theorems.hex_37.hex_b5.Thm_GlobalTheory_CompanionTheory_LFCoords_modulus_unif_zpow_inv
-- name    : GlobalTheory.CompanionTheory.LFCoords.modulus_unif_zpow_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:25.564355+00:00
-- url     : https://prove2.me/theorems/37b59fb3-d620-5c5a-bf64-49085540f119
-- title:
--   LFCoords: modulus unif zpow inv
-- statement:
--   The LFCoords construction uses the modulus unif zpow inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaCoordinatesBoundedRegion.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaCoordinatesBoundedRegion.lean#L83-L85

import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_98.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaCoordinatesBoundedRegion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFCoords
open Ad3
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.LFCoords.modulus_unif_zpow_inv (m : ℤ) :
    (modulus (((unifUnit F ^ m)⁻¹ : Fˣ) : F) : ℝ) = (residueCard F : ℝ) ^ m := by sorry
