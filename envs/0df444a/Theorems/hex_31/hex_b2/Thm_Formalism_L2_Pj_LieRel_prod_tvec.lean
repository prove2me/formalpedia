-- Prove2me | Theorems.hex_31.hex_b2.Thm_Formalism_L2_Pj_LieRel_prod_tvec
-- name    : Formalism.L2.Pj.LieRel.prod_tvec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T15:50:44.610423+00:00
-- url     : https://prove2.me/theorems/31b2e180-64e8-4d48-8b6c-0df42a856507
-- title:
--   Lie Rel: prod tvec
-- statement:
--   The Lie Rel construction uses the prod tvec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LieRel.lean#L77-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LieRel.lean#L77-L87

import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_4a.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankPf
import Definitions.hex_1c.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_LieRel
import Theorems.hex_a5.hex_54.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Chart_list_prod_tan__79ee0da3542e
import Theorems.hex_6d.hex_55.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Chart_one_left__f4b8b6e904c4
import Theorems.hex_77.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_Chart_eig_iff
import Theorems.hex_09.hex_2f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_rel_eq_iff
import Theorems.hex_2f.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_Chart_rel_exists_v
import Theorems.hex_dd.hex_2c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_rel_exists_w
import Theorems.hex_9f.hex_a9.Thm_ReciprocityTheory_ChartRestriction_G_Chart_rel_pre
import Theorems.hex_8c.hex_88.Thm_ReciprocityTheory_ChartRestriction_G_Chart_rel_prod
import Theorems.hex_f6.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tan_iff
import Theorems.hex_81.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tcoord_scale
import Theorems.hex_66.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tcoord_spec
import Theorems.hex_2b.hex_52.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tvec_eig_iff
import Theorems.hex_13.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tvec_inj
import Theorems.hex_3c.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tvec_tmap
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.LieRel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Chart (tvec tcoord tmap IsUnivChart tvec_tmap tcoord_spec tvec_inj list_prod_tan' tcoord_scale
  tcoord_tvec isTan_tvec isTan_scale tvec_eig_iff scaleD fB Rel liftT viaT rel_exists_w rel_exists_v rel_eq_iff
  rel_prod rel_pre tan_iff eig_iff one_left' sp JetR)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {V : Type} [CommRing V] {G : Over (Sp V)} [GrpObj G] {n : ℕ}
  {xc : ∀ m : ℕ, sp (R₀ := V) (JetR V (Fin n) m) ⟶ G} (hx : IsUnivChart G n xc)
include hx

theorem Formalism.L2.Pj.LieRel.prod_tvec {m : ℕ} (r : Fin m → V) (b : Fin m → Fin n → V) :
    (List.ofFn fun i => ReciprocityTheory.ChartRestriction.G.Chart.spMap (scaleD (r i)) ≫ tvec (x := xc) (b i)).prod =
      tvec (x := xc) (∑ i, r i • b i) := by sorry
