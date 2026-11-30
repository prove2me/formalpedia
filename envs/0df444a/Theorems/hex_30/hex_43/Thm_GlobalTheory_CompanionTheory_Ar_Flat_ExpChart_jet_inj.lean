-- Prove2me | Theorems.hex_30.hex_43.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_jet_inj
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.jet_inj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:43:18.818799+00:00
-- url     : https://prove2.me/theorems/30434f4c-fd36-422c-a477-2d729540073b
-- title:
--   Exp Chart: jet inj
-- statement:
--   The Exp Chart construction uses the jet inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationVanishingConstants.lean#L159-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationVanishingConstants.lean#L159-L170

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
variable {X : Scheme.{0}} {x : Sp ℂ ⟶ X} {V : X.Opens} {ξ : Sp (J1 g) ⟶ X}

theorem GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.jet_inj (h : spMap (Chart.jetAug ℂ (Fin g) 1 : J1 g →+* ℂ) ≫ ξ = x) (hV : IsAffineOpen V) (hx : ⊤ ≤ x ⁻¹ᵁ V)
    {c c' : Fin g → ℂ}
    (e : ∀ f : Γ(X, V), ∑ a, c a * TrivSqZeroExt.snd (valR (spMap (dl (Pi.single a 1)) ≫ ξ) V f) =
      ∑ a, c' a * TrivSqZeroExt.snd (valR (spMap (dl (Pi.single a 1)) ≫ ξ) V f)) :
    spMap (dl c) ≫ ξ = spMap (dl c') ≫ ξ := by sorry
