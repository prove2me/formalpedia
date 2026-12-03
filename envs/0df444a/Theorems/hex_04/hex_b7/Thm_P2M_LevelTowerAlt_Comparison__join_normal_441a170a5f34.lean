-- Prove2me | Theorems.hex_04.hex_b7.Thm_P2M_LevelTowerAlt_Comparison__join_normal_441a170a5f34
-- name    : P2M_LevelTowerAlt_Comparison__join_normal_441a170a5f34
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T01:30:27.974179+00:00
-- url     : https://prove2.me/theorems/04b7a0d4-e54f-51c8-bce3-c163996bf763
-- title:
--   P2 M Level Tower Alt Comparison  join normal 441a170a5f34: P2 M Level Tower Alt Comparison  join normal 441a170a5f34
-- statement:
--   The P2 M Level Tower Alt Comparison  join normal 441a170a5f34 construction uses the P2 M Level Tower Alt Comparison  join normal 441a170a5f34 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/JoinNormal.lean#L10-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/JoinNormal.lean#L10-L69

import Definitions.hex_02.hex_85.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_JNormal
import Definitions.hex_f2.hex_83.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_JoinNormal
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_e2.hex_e7.Thm_P2M_UpperTheory_Reformulated_B_ExistsValuationSubLeOne_exists_valuation_sub_le_one__2c694883c8a0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (blockFnField)
open PositivityTheory.UnitarySelfGeneration.JN
open LevelTowerAlt LevelTowerAlt.Comparison₂

theorem P2M_LevelTowerAlt_Comparison__join_normal_441a170a5f34 {K₁ : Type} [Fintype K₁] {ι₁ : K₁ → Type} [∀ k, Fintype (ι₁ k)] {K₂ : Type} [Fintype K₂]
    {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)] {Ω₁ Ω₂ Ω : Type} [Field Ω₁] [Field Ω₂] [Field Ω] [CharZero Ω] (i₁ : Ω₁ →+* Ω)
    (i₂ : Ω₂ →+* Ω) (y₁ : (Σ k, ι₁ k) → Ω₁) (y₂ : (Σ k, ι₂ k) → Ω₂) (d : ℕ) {X₁ X₂ : Scheme.{0}}
    (ξ₁ : Spec (CommRingCat.of Ω₁) ⟶ X₁) (ξ₂ : Spec (CommRingCat.of Ω₂) ⟶ X₂) (ha₁ : IsArithVar (mCoordIdeal y₁) d)
    (hb₁ : Birational y₁) (hf₁ : FiniteDimensional i₁.fieldRange Ω) (hg₁ : ∀ q : X₁, genPt ξ₁ ⤳ q)
    (hg₂ : ∀ q : X₂, genPt ξ₂ ⤳ q) (ht₁ : CoordTie ℤ ξ₁ fun c' : (k : K₁) → ι₁ k => ∏ k, y₁ ⟨k, c' k⟩)
    (ht₂ : CoordTie ℤ ξ₂ fun c' : (k : K₂) → ι₂ k => ∏ k, y₂ ⟨k, c' k⟩) :
    ∃ (K : Type) (_ : Fintype K) (J : K → Type) (_ : ∀ k, Fintype (J k)) (κ₁ : K₁ → K) (v₁ : (Σ k, ι₁ k) → Σ k, J k)
      (κ₂ : K₂ → K) (v₂ : (Σ k, ι₂ k) → Σ k, J k) (y : (Σ k, J k) → Ω) (Z : Scheme.{0})
      (ξ : Spec (CommRingCat.of Ω) ⟶ Z) (h₁ : Z ⟶ X₁) (h₂ : Z ⟶ X₂), IsBlockMap κ₁ v₁ ∧ IsBlockMap κ₂ v₂ ∧
      (∀ p, y (v₁ p) = i₁ (y₁ p)) ∧ (∀ p, y (v₂ p) = i₂ (y₂ p)) ∧ mCoordIdeal (y ∘ v₁) = mCoordIdeal y₁ ∧
      mCoordIdeal (y ∘ v₂) = mCoordIdeal y₂ ∧ IsArithVar (mCoordIdeal y) d ∧ Birational y ∧ (∀ q : Z, genPt ξ ⤳ q) ∧
      CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) ∧ IsNormalScheme Z ∧ GlobalTheory.CompanionTheory.Ar.Dominates ξ ξ₁ h₁ i₁ ∧
      GlobalTheory.CompanionTheory.Ar.Dominates ξ ξ₂ h₂ i₂ ∧ IntermediateField.relfinrank (blockFnField (y ∘ v₁)) (blockFnField y) ≠ 0 := by sorry

alias «LevelTowerAlt».«Comparison₂».«join_normal» := P2M_LevelTowerAlt_Comparison__join_normal_441a170a5f34
