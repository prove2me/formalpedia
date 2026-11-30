-- Prove2me | Theorems.hex_06.hex_3a.Thm_GlobalTheory_AmpleSpan_exists_hom_spec
-- name    : GlobalTheory.AmpleSpan.exists_hom_spec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:34:05.561918+00:00
-- url     : https://prove2.me/theorems/063a12b8-3099-5a5d-bbc1-3d944ecf6823
-- title:
--   Ample Span: exists hom spec
-- statement:
--   The Ample Span construction uses the exists hom spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PolarizedAbelianEmbeddingBySections.lean#L139-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PolarizedAbelianEmbeddingBySections.lean#L139-L160

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleSpan
open ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
variable {X X' Y Y' Z : Scheme.{0}}

theorem GlobalTheory.AmpleSpan.exists_hom_spec (f : X ⟶ Y) [IsAffine Y] (D : X.Opens) (P : CommRingCat.{0})
    (C : Γ(Y, ⊤) ⟶ P) (ψ : P ⟶ Γ(X, D)) (h : C ≫ ψ = f.appLE ⊤ D le_top) :
    ∃ q : D.toScheme ⟶ Spec P, D.ι ≫ f = q ≫ Spec.map C ≫ Y.isoSpec.inv ∧
      ∀ z a, gs q z ⊤ ((Scheme.ΓSpecIso P).inv.hom a) = gs D.ι z D (ψ.hom a) := by sorry
