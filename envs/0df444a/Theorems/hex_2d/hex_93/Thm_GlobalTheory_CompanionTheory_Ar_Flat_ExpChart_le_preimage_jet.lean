-- Prove2me | Theorems.hex_2d.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_le_preimage_jet
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.le_preimage_jet
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:39:16.250622+00:00
-- url     : https://prove2.me/theorems/2d935f28-51c9-4c92-986e-85532f695d57
-- title:
--   Exp Chart: le preimage jet
-- statement:
--   The Exp Chart construction uses the le preimage jet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationVanishingConstants.lean#L129-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationVanishingConstants.lean#L129-L148

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_cf.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationVanishingConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
open GlobalTheory.HolHom
variable {g : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.le_preimage_jet {X : Scheme.{0}} {ξ : Sp (J1 g) ⟶ X} {x : Sp ℂ ⟶ X}
    (h : spMap (Chart.jetAug ℂ (Fin g) 1 : J1 g →+* ℂ) ≫ ξ = x) {U : X.Opens} (hx : ⊤ ≤ x ⁻¹ᵁ U) : ⊤ ≤ ξ ⁻¹ᵁ U := by sorry
