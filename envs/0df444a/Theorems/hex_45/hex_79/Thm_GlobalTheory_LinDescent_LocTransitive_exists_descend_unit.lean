-- Prove2me | Theorems.hex_45.hex_79.Thm_GlobalTheory_LinDescent_LocTransitive_exists_descend_unit
-- name    : GlobalTheory.LinDescent.LocTransitive.exists_descend_unit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:32:46.043074+00:00
-- url     : https://prove2.me/theorems/4579e5d4-2a42-565c-a777-6773151112fb
-- title:
--   Loc Transitive: exists descend unit
-- statement:
--   The Loc Transitive construction uses the exists descend unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsDescentSymmetricLinearisedBundle.lean#L155-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsDescentSymmetricLinearisedBundle.lean#L155-L179

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_65.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDescentOfIsReduced
import Definitions.hex_5c.hex_56.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsDescentSymmetricLinearisedBundle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LinDescent
open AlgebraicGeometry CategoryTheory Limits
open TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {X Y : Scheme.{0}} {L : LB X} {C : Type} {t : C → (X ⟶ X)} {π : X ⟶ Y}

theorem GlobalTheory.LinDescent.LocTransitive.exists_descend_unit [Flat π] [Surjective π] [QuasiCompact π]
    (h : LocTransitive t π) (V : Y.Opens) {κ : Type} (O : κ → X.Opens)
    (hO : ∀ k, O k ≤ π ⁻¹ᵁ V) (hc : ∀ x ∈ π ⁻¹ᵁ V, ∃ k, x ∈ O k) (a : ∀ k, Γ(X, O k)ˣ)
    (ha : ∀ k l x, x ∈ O k → x ∈ O l → gm (𝟙 X) x (O k) (a k) = gm (𝟙 X) x (O l) (a l))
    (hi : ∀ c (Z : Scheme.{0}) (r : Z ⟶ X) (z : Z), r z ∈ π ⁻¹ᵁ V →
      ∃ k l, r z ∈ O k ∧ (r ≫ t c) z ∈ O l ∧ gm (r ≫ t c) z (O l) (a l) = gm r z (O k) (a k)) :
    ∃ g : Γ(Y, V)ˣ, ∀ (Z : Scheme.{0}) (r : Z ⟶ X) (z : Z) k, r z ∈ O k →
      gm (r ≫ π) z V g = gm r z (O k) (a k) := by sorry
