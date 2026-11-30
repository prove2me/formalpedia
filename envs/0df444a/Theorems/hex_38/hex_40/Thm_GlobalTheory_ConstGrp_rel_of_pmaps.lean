-- Prove2me | Theorems.hex_38.hex_40.Thm_GlobalTheory_ConstGrp_rel_of_pmaps
-- name    : GlobalTheory.ConstGrp.rel_of_pmaps
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:33:13.86612+00:00
-- url     : https://prove2.me/theorems/3840f731-7a52-43dc-8eb3-1b393ac5fc7b
-- title:
--   Const Grp: rel of pmaps
-- statement:
--   The Const Grp construction uses the rel of pmaps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PmapsOfGenRelR.lean#L180-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PmapsOfGenRelR.lean#L180-L189

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubicalSymmetryTransport
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PmapsOfGenRelR
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.ConstGrp
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {R R₀ : Type} [CommRing R] [IsDomain R] [CommRing R₀] [IsDomain R₀] {D : DegPre R} {D₀ : DegPre R₀}
  {f : Sp R ⟶ Sp R₀} {φ : D.P.A.left ⟶ D₀.P.A.left} (gp : IsGrpPullback D.P.A D₀.P.A f φ)
  (w : LB.Iso D.P.L (D₀.P.L.pull φ)) (e : D₀.X → D.X) {T : Over (Sp R)} {F : Type} [Field F]
  [Algebra (FractionRing R₀) F] (ρ : Over.mk (T.hom ≫ f) ⟶ TF (R := R₀) F)
variable {gp w e ρ}

theorem GlobalTheory.ConstGrp.rel_of_pmaps {g : GtPt D T} {g₀ : GtPtF D₀ F}
    (hc : ∀ x k, DegPre.gtφT D T g.b (e x) k ≫ φ = ρ.left ≫ DegPre.gtφ D₀ F g₀.b x k)
    (H : ∀ x, PMaps w _ _ DegPre.gtε (g.s (e x)) (LB.pullGen _ _ _ (g₀.s x) ρ.left) (𝟙 _)) : Rel gp w e ρ g g₀ := by sorry
