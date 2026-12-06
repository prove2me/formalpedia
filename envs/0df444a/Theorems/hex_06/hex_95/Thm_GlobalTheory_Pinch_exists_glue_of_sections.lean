-- Prove2me | Theorems.hex_06.hex_95.Thm_GlobalTheory_Pinch_exists_glue_of_sections
-- name    : GlobalTheory.Pinch.exists_glue_of_sections
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:52:16.689908+00:00
-- url     : https://prove2.me/theorems/06958441-c16f-556f-b7f9-de3f365f6b52
-- title:
--   Pinch: exists glue of sections
-- statement:
--   The Pinch construction uses the exists glue of sections property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrivSqZeroExtPinchExistsExtendBasicOpen.lean#L41-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrivSqZeroExtPinchExistsExtendBasicOpen.lean#L41-L61

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_35.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HopfLaurent
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactZeroSec
import Definitions.hex_cc.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapFstSurjective
import Definitions.hex_b1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationPreservesRingPullbackSquareStatement
import Definitions.hex_5f.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivSqZeroExtPinchExistsExtendBasicOpen
import Theorems.hex_a7.hex_ba.Thm_GlobalTheory_Segre_IsWideProduct_resLE
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh GlobalTheory.AbTan
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Pinch
open TopologicalSpace

theorem GlobalTheory.Pinch.exists_glue_of_sections {T P Q X : Scheme.{0}} (i : P ⟶ T) (j : Q ⟶ T)
    (V : T.Opens) (hV : IsAffineOpen V) (hVP : IsAffineOpen (i ⁻¹ᵁ V)) (hVQ : IsAffineOpen (j ⁻¹ᵁ V))
    (U : X.affineOpens) (x : P ⟶ X) (z : Q ⟶ X) (hx : i ⁻¹ᵁ V ≤ x ⁻¹ᵁ U.1) (hz : j ⁻¹ᵁ V ≤ z ⁻¹ᵁ U.1)
    (hinj : ∀ t₁ t₂ : Γ(T, V), i.appLE V (i ⁻¹ᵁ V) le_rfl t₁ = i.appLE V (i ⁻¹ᵁ V) le_rfl t₂ →
      j.appLE V (j ⁻¹ᵁ V) le_rfl t₁ = j.appLE V (j ⁻¹ᵁ V) le_rfl t₂ → t₁ = t₂)
    (hex : ∀ u : Γ(X, U.1), ∃ t : Γ(T, V), i.appLE V (i ⁻¹ᵁ V) le_rfl t = x.appLE U.1 _ hx u ∧
      j.appLE V (j ⁻¹ᵁ V) le_rfl t = z.appLE U.1 _ hz u) :
    ∃ g : V.toScheme ⟶ X, i.resLE _ _ le_rfl ≫ g = (i ⁻¹ᵁ V).ι ≫ x ∧
      j.resLE _ _ le_rfl ≫ g = (j ⁻¹ᵁ V).ι ≫ z := by sorry
