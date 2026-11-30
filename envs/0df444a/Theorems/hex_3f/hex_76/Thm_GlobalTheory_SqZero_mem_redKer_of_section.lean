-- Prove2me | Theorems.hex_3f.hex_76.Thm_GlobalTheory_SqZero_mem_redKer_of_section
-- name    : GlobalTheory.SqZero.mem_redKer_of_section
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T09:02:01.992343+00:00
-- url     : https://prove2.me/theorems/3f76313b-45bb-4521-9fbc-05d03a22b2e1
-- title:
--   Sq Zero: mem red Ker of section
-- statement:
--   The Sq Zero construction uses the mem red Ker of section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ExistsChartOfMemRedKer.lean#L139-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ExistsChartOfMemRedKer.lean#L139-L145

import Mathlib
import Definitions.hex_d9.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_SpanEqTopOfForallMaximal
import Definitions.hex_e8.hex_09.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsChartOfMemRedKer
import Theorems.hex_d2.hex_e9.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Chart_comp_one__39cc6a6ed057
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff
import Theorems.hex_6e.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isTan_iff
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id
import Theorems.hex_d3.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_left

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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap spMap_left spMap_comp spMap_id comp_one' IsTan fstD scaleD prodPts
  isTan_iff isLieComb_iff)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp epsR IsTangent IsLieComb IsLieBasis)
open TrivSqZeroExt (inl inr)
open GlobalTheory GlobalTheory.SqZero
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R]
variable (G : Over (Spec (CommRingCat.of R))) [GrpObj G]
  {A A' A₀ : Type} [CommRing A] [Algebra R A] [CommRing A'] [Algebra R A']
  [CommRing A₀] [Algebra R A₀]
variable {G}

theorem GlobalTheory.SqZero.mem_redKer_of_section (q : A →ₐ[R] A₀) (s : A₀ →ₐ[R] A) (hs : ∀ a, q (s a) = a)
    {y : sp A ⟶ G} (hy : spMap q ≫ y = 1) : y ∈ redKer G (RingHom.ker q) := by sorry
