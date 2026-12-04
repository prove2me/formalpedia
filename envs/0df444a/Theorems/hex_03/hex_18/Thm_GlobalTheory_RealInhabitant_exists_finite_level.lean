-- Prove2me | Theorems.hex_03.hex_18.Thm_GlobalTheory_RealInhabitant_exists_finite_level
-- name    : GlobalTheory.RealInhabitant.exists_finite_level
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:02:01.352482+00:00
-- url     : https://prove2.me/theorems/03185292-dd11-58cf-8fda-d42ad321f17c
-- title:
--   Real Inhabitant: exists finite level
-- statement:
--   The Real Inhabitant construction uses the exists finite level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsRealDimOneIsFractionRing.lean#L42-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsRealDimOneIsFractionRing.lean#L42-L104

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_56.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HypSEisensteinCurve
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemOfPolarisedLevel
import Definitions.hex_39.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelHasConstantThetaPt
import Definitions.hex_54.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelStructureOfWeilPairing
import Definitions.hex_f0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTorsionGeneratorsRational
import Definitions.hex_de.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRealDimOneIsFractionRing
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.RealInhabitant
open TorsionGenerators NumberField

theorem GlobalTheory.RealInhabitant.exists_finite_level (hL : Laws) {R₀ Q : Type} [CommRing R₀] [Field Q] [IsAlgClosed Q] (t : R₀ →+* Q)
    (P₀ : PolAV (Sp R₀)) {M : ℕ} (hM : (M : Q) ≠ 0) {ζ : Qˣ} (hζ : IsPrimitiveRoot ζ M) :
    ∃ s : Set Q, s.Finite ∧ ∀ (B : Type) [CommRing B] [IsNoetherianRing B] (io : B →+* Q) (j : R₀ →+* B) (z : Bˣ),
      Function.Injective io → io.comp j = t → (∀ y ∈ s, y ∈ io.range) → Units.map io.toMonoidHom z = ζ →
      IsUnit (M : B) → ∀ (P : PolAV (Sp B)) (φ : P.A.left ⟶ P₀.A.left), IsPolFibre j P₀ P φ →
      Nonempty (Out.Level P M (unitOn z)) := by sorry
