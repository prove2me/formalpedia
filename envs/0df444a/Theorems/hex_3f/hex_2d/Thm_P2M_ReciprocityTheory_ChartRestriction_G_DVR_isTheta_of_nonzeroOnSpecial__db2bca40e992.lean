-- Prove2me | Theorems.hex_3f.hex_2d.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_isTheta_of_nonzeroOnSpecial__db2bca40e992
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_DVR_isTheta_of_nonzeroOnSpecial__db2bca40e992
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:24:43.667082+00:00
-- url     : https://prove2.me/theorems/3f2dfad3-31f2-5cb5-a9a5-bf072be3e918
-- title:
--   P2 M Reciprocity Theory Chart Restriction G DVR is Theta of nonzero On Special  db2bca40e992: P2 M Reciprocity Theory Chart Restriction G DVR is Theta of nonzero On Special  db2bca40e992
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G DVR is Theta of nonzero On Special  db2bca40e992 construction uses the P2 M Reciprocity Theory Chart Restriction G DVR is Theta of nonzero On Special  db2bca40e992 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/ThetaGenPf.lean#L21-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/ThetaGenPf.lean#L21-L70

import Definitions.hex_e1.hex_f9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGenIff
import Definitions.hex_09.hex_3b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGenPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option linter.overlappingInstances false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out IsLocalRing TG
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R}
  {D : DegData R I} {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]

theorem P2M_ReciprocityTheory_ChartRestriction_G_DVR_isTheta_of_nonzeroOnSpecial__db2bca40e992 (hLaws : Laws) (hL4 : Laws4) (hR : CLND R)
    [IsDiscreteValuationRing R] (hI : I = maximalIdeal R) (U : Unif I D A G) (s : H0 U.LG.L 1)
    (hs : NonzeroOnSpecial U s) : IsTheta U s := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«DVR».«isTheta_of_nonzeroOnSpecial'» := P2M_ReciprocityTheory_ChartRestriction_G_DVR_isTheta_of_nonzeroOnSpecial__db2bca40e992
