-- Prove2me | solution 1 for GlobalTheory.ThetaCompare.secBGenerates_of_expandsAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:41:36.877212+00:00
-- url     : https://prove2.me/submissions/c98567ad-f881-46fb-82d6-321ed07c929c

import Mathlib
import Definitions.hex_51.hex_2f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGen
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_be.hex_60.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSectionsClosedFibre
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGeneratorOfBasis
import Definitions.hex_49.hex_20.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionIntegralSectionIntegralNoetherianLocal
import Definitions.hex_35.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSmulMemSpanOfExpandsAt
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_38.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsPrincipalIdealRingOfIsLocalization
import Definitions.hex_13.hex_35.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianOfUniformisationOverDvr
import Definitions.hex_4c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitMulClauseOfGeneratesIffNonzero
import Theorems.hex_61.hex_10.Thm_GlobalTheory_ThetaCompare_existsUnique_of_isUnit
import Theorems.hex_68.hex_ca.Thm_GlobalTheory_ThetaCompare_secIsMul_iff
import Theorems.hex_ff.hex_e5.Thm_GlobalTheory_ThetaCompare_isUnit_sval
import Theorems.hex_ec.hex_e6.Thm_GlobalTheory_ThetaCompare_exists_nonzero_closed
import Theorems.hex_5e.hex_9e.Thm_GlobalTheory_ThetaCompare_Corr_secIsMul_iff
import Theorems.hex_1c.hex_92.Thm_GlobalTheory_ThetaCompare_secBGenerates_iff_smul
import Theorems.hex_69.hex_aa.Thm_GlobalTheory_ThetaCompare_exists_group_pt
import Theorems.hex_54.hex_f9.Thm_GlobalTheory_ConstFam_expandsAt_add
import Theorems.hex_e5.hex_6e.Thm_GlobalTheory_ConstFam_expandsAt_smul
import Theorems.hex_1f.hex_ad.Thm_GlobalTheory_GermDiv_cst_zero
import Theorems.hex_98.hex_eb.Thm_GlobalTheory_IndivisibleSection_sval_of_secIsMul
import Theorems.hex_d8.hex_fe.Thm_GlobalTheory_WeightDvd_dvd_on_group
import Theorems.hex_e9.hex_54.Thm_P2M_GlobalTheory_IndivisibleSection_cst_one__21ea7f0379b8
import Theorems.hex_1b.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_not_isUnit
import Theorems.hex_49.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_sub
import Theorems.hex_cd.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_isUnit_sval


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaCompare
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection GlobalTheory.IndefiniteRowSideFullHecke.ThetaSectionsClosedFibre
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G]
namespace GlobalTheory.ThetaCompare
theorem _root_.solution (hS : SecBaseChangeSt) [IsNoetherianRing R] (hI : I ≤ maximalIdeal R)
    (U : UnifPre I D A G) {ϑ : H0 U.LG.L 1} {f g : ∀ α, D.toPre.SecB 1 α} (hf : U.ExpandsAt 0 1 ϑ f)
    (hg : U.ExpandsAt 0 1 ϑ g) (hgen : SecBGenerates (D := D) 1 0 (f 0)) : SecBGenerates (D := D) 1 0 (g 0) := by
  obtain ⟨th, x, hx, hn⟩ := exists_nonzero_closed hS D.toPre
  obtain ⟨y, rfl⟩ := exists_group_pt hI U 0 x hx
  obtain ⟨J, hJ⟩ := exists_good' D.toPre.P.isLB y
  obtain ⟨c, hc, -⟩ := hgen th
  have hfu : IsUnit (sval (f 0) (pGl U 0) y J) := by
    have := isUnit_sval th _ y hn hJ
    rw [sval_of_secIsMul hc _ y hJ] at this
    exact isUnit_of_mul_isUnit_right this
  obtain ⟨a, ha, -⟩ := hgen (g 0)
  let g' : ∀ α, SecBMod D.toPre 1 α := g
  let f' : ∀ α, SecBMod D.toPre 1 α := f
  let θ : SecOver G.hom (LB.LinComb U.LG.L (K := Fin 1) (fun _ => 𝟙 G.left) (fun _ => ((1 : ℕ) : ℤ))) := ϑ
  have hE₀ := expandsAt_add U (σ := θ) (f := g') hg (expandsAt_smul U (-1 : R) (σ := θ) (f := f') hf)
  have h₁ := WeightDvd.dvd_on_group U 0 1 0 _ θ _ ((secIsMul_iff _ _ _ _).2
    (by rw [neg_one_smul, add_neg_cancel, zero_smul])) hE₀ 0 y J hJ
  have h₂ : (g' + (-1 : R) • f') 0 = (a - 1) • f' 0 := by
    rw [Pi.add_apply, Pi.smul_apply, sub_smul, sub_eq_add_neg, neg_smul, ← (secIsMul_iff _ _ (g' 0) (f' 0)).1 ha]
  rw [h₂, GermDiv.cst_zero, zero_dvd_iff, sval_of_secIsMul ((secIsMul_iff _ _ _ _).2 rfl) _ y hJ,
    hfu.mul_left_eq_zero, cst_sub, cst_one', sub_eq_zero] at h₁
  have hu : IsUnit a := by
    by_contra hn'
    exact cst_not_isUnit (pGl U 0 ≫ D.toPre.P.A.hom) y hx hn' (h₁ ▸ isUnit_one)
  exact (secBGenerates_iff_smul (g' 0)).2 (existsUnique_of_isUnit ((secBGenerates_iff_smul (f' 0)).1 hgen) hu
    ((secIsMul_iff _ _ (g' 0) (f' 0)).1 ha))
end GlobalTheory.ThetaCompare
