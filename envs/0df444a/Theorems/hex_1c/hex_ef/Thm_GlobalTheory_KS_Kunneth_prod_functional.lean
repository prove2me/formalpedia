-- Prove2me | Theorems.hex_1c.hex_ef.Thm_GlobalTheory_KS_Kunneth_prod_functional
-- name    : GlobalTheory.KS.Kunneth.prod_functional
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T17:45:50.847645+00:00
-- url     : https://prove2.me/theorems/1cefa819-d3dc-4914-973f-1a63d33fdde1
-- title:
--   Kunneth: prod functional
-- statement:
--   The Kunneth construction uses the prod functional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/KunnethSymmProductAffineCovers.lean#L118-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/KunnethSymmProductAffineCovers.lean#L118-L142

import Mathlib
import Definitions.hex_53.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsInvDer
import Definitions.hex_30.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDualFamilyModSubspace
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_8c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_KunnethSymmProductAffineCovers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS
open GlobalTheory GlobalTheory.KS GlobalTheory.KS.Kunneth

theorem GlobalTheory.KS.Kunneth.prod_functional {K : Type} [Field K] {Y Z : Scheme.{0}} {q : Y ⟶ Sp K} {p₁ p₂ : Z ⟶ Y}
    (H : IsPullback p₁ p₂ q q) {O O' : Y.Opens} (hO : IsAffineOpen O) (hO' : IsAffineOpen O') :
    (∀ (α : Γ(Y, O) →+ K) (β : Γ(Y, O') →+ K), (∀ c a, α (constFn q O c * a) = c * α a) →
      (∀ c b, β (constFn q O' c * b) = c * β b) →
      ∃ F : Γ(Z, p₁ ⁻¹ᵁ O ⊓ p₂ ⁻¹ᵁ O') →+ K, ∀ a b,
        F (pbT p₁ a (p₁ ⁻¹ᵁ O ⊓ p₂ ⁻¹ᵁ O') * pbT p₂ b (p₁ ⁻¹ᵁ O ⊓ p₂ ⁻¹ᵁ O')) = α a * β b) ∧
    ∀ G : Γ(Z, p₁ ⁻¹ᵁ O ⊓ p₂ ⁻¹ᵁ O') →+ K,
      (∀ (a : Γ(Y, O)) (b : Γ(Y, O')), G (pbT p₁ a (p₁ ⁻¹ᵁ O ⊓ p₂ ⁻¹ᵁ O') * pbT p₂ b (p₁ ⁻¹ᵁ O ⊓ p₂ ⁻¹ᵁ O')) = 0) →
      ∀ w, G w = 0 := by sorry
