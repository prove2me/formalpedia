-- Prove2me | Theorems.hex_34.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_exists_dual_pt
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.exists_dual_pt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:39:14.537867+00:00
-- url     : https://prove2.me/theorems/3448b566-16f8-4131-86ba-9996b655f8ae
-- title:
--   Exp Chart: exists dual pt
-- statement:
--   The Exp Chart construction uses the exists dual pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationVanishingConstants.lean#L172-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationVanishingConstants.lean#L172-L195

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

theorem GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.exists_dual_pt (hV : IsAffineOpen V) (hx : ⊤ ≤ x ⁻¹ᵁ V) (D : Γ(X, V) →+ ℂ) (h1 : D 1 = 0)
    (hD : ∀ f f', D (f * f') = valAt' x V f * D f' + valAt' x V f' * D f) :
    ∃ y : Sp (DualNumber ℂ) ⟶ X, ⊤ ≤ y ⁻¹ᵁ V ∧ spMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ≫ y = x ∧
      ∀ f, valR y V f = TrivSqZeroExt.inl (valAt' x V f) + TrivSqZeroExt.inr (D f) := by sorry
