-- Prove2me | Theorems.hex_3e.hex_ed.Thm_P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_MixEnd_hom_ext___4847ce9f9930
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_MixEnd_hom_ext___4847ce9f9930
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:47:35.176135+00:00
-- url     : https://prove2.me/theorems/3eed6ac5-0ba3-4fed-8c1b-c8a7501af151
-- title:
--   P2 M Reciprocity Theory Chart Restriction G Pullback Sections Mix End hom ext   4847ce9f9930: P2 M Reciprocity Theory Chart Restriction G Pullback Sections Mix End hom ext   4847ce9f9930
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G Pullback Sections Mix End hom ext   4847ce9f9930 construction uses the P2 M Reciprocity Theory Chart Restriction G Pullback Sections Mix End hom ext   4847ce9f9930 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/MixEnd.lean#L76-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/MixEnd.lean#L76-L77

import Definitions.hex_01.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_RigPMaps
import Definitions.hex_3d.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IsMixedOver
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_e6.hex_cc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_MixEnd
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.MixEnd
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open ReciprocityTheory.ChartRestriction.G.PullbackSections
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {S S' : Scheme.{0}}
  {t' : SAB H S'} {t : SAB H S} {f : S' ⟶ S} (m : SABMap t' t f)
  {T : Over S'} {T₀ : Over S} (τ : T.left ⟶ T₀.left) (hτ : τ ≫ T₀.hom = T.hom ≫ f)

theorem P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_MixEnd_hom_ext___4847ce9f9930 {Y : Scheme.{0}} {a b : Y ⟶ (T₀ ⊗ t.G).left} (h1 : a ≫ (fst T₀ t.G).left = b ≫ (fst T₀ t.G).left)
    (h2 : a ≫ (snd T₀ t.G).left = b ≫ (snd T₀ t.G).left) : a = b := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«PullbackSections».«MixEnd».«hom_ext₀'» := P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_MixEnd_hom_ext___4847ce9f9930
