-- Prove2me | solution 1 for GlobalTheory.SelfUnif.exists_degData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:20:17.130038+00:00
-- url     : https://prove2.me/submissions/a991cdf9-2030-46c9-9fd1-93e54978e519

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_2c.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGt
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_5f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsDenomOfIsAffineOpen
import Definitions.hex_20.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecScalOfPointwise
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGeneratorOfBasis
import Definitions.hex_85.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CompatAlongOfSquare
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_eb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TripleProductPointCompProjection
import Definitions.hex_42.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SelfTorusExtensionCoordValuesEqOne
import Theorems.hex_ce.hex_c2.Thm_GlobalTheory_SelfUnif_exists_sym
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_72.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cub
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SelfUnif
namespace GlobalTheory.SelfUnif
theorem _root_.solution (hC : CubeSt) {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    (I : Ideal R) (P : PolAV (Spec (CommRingCat.of R))) :
    ∃ D : DegData R I, D.toPre.P = P ∧ Subsingleton D.toPre.X := by
  obtain ⟨rig, hrig⟩ := P.rigid
  obtain ⟨cub⟩ := (hC _ P ⟨P.L, rig, P.isLB, hrig⟩ rfl).1
  obtain ⟨sym, hsym, hsr⟩ := exists_sym P
  let D : DegPre R :=
    { P := P, rig := rig, rig_gen := hrig, cub := cub, sym := sym, sym_gen := hsym, sym_rig := hsr, X := PUnit
      c := fun _ => η[P.A]
      c_add := fun _ _ => by
        have : η[P.A] = (1 : 𝟙_ _ ⟶ P.A) := by simp [Hom.one_def]
        rw [this]; exact (_root_.mul_one _).symm
      psi := fun _ => LB.invGen P.L _ _ (LB.pullGen P.L _ _ rig (toUnit (TK R)).left)
      psi_gen := fun _ => DVR.invGen_isGen _ _ _ _ (DVR.pullGen_isGen _ _ _ _ hrig _) }
  have vp : ∀ (a : D.X) y J, val (D.psi a) (𝟙 _) y J = (val D.rigK (𝟙 _) y J)⁻¹ := fun a y J => val_inv _ _
  have vt : ∀ (a b : D.X) y J, Good P.L y J → val (D.tau a b) (𝟙 _) y J = 1 := fun a b y J hJ => by
    refine (val_mul hJ _ _ _).trans ?_
    rw [val_mul hJ, val_mul hJ, val_inv, val_inv, vp (a + b)]
    simp
  refine ⟨⟨D, fun χ => corr_of_val P.isLB fun y J hJ => ?_, fun a a' b => corr_of_val P.isLB fun y J hJ => ?_,
    fun χ h => (h rfl).elim, fun n => Set.toFinite _⟩, rfl, ⟨fun _ _ => rfl⟩⟩
  · have a := (val_pull hJ _ _ _).symm.trans ((val_corr hJ hsr (toUnit (TK R)).left).trans (val_one _))
    refine (val_mul hJ _ _ _).trans ((congrArg₂ (· * ·) rfl ((val_pull hJ _ _ _).trans ?_)).trans (_root_.mul_one _))
    rw [Category.id_comp]
    exact a
  · have c := val_cub cub (𝟙 (TK R)) hJ (toUnit _ ≫ η[P.A]) (toUnit _ ≫ η[P.A]) (toUnit _ ≫ η[P.A])
    rw [Category.id_comp] at c
    have c' := c.trans ((isCub_cubV cub hJ).face _ _)
    exact ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) (vt _ _ y J hJ) c')).trans
      ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) (vt _ _ y J hJ) (vt _ _ y J hJ))).symm
end GlobalTheory.SelfUnif
