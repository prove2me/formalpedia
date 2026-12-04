-- Prove2me | solution 1 for GlobalTheory.ExpansionValueZero.wv_rig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:59:53.618844+00:00
-- url     : https://prove2.me/submissions/aa6be6ee-110d-4289-9969-965080c45541

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Definitions.hex_79.hex_05.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionValueZero
import Theorems.hex_d9.hex_1a.Thm_GlobalTheory_ExpansionValueZero_eSec_fstG
import Theorems.hex_6d.hex_5b.Thm_GlobalTheory_ExpansionValueZero_eSec_pG
import Theorems.hex_13.hex_c8.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_rp__e27165827f88
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory
open GlobalTheory.ExpansionValueZero
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
namespace GlobalTheory.ExpansionValueZero
theorem _root_.solution (e : ℕ) (z : Sp (R ⧸ I ^ (e + 1))) {J J'} (hJ : Good D.toPre.P.L z J) (hJ' : Good U.LG.L z J') :
    wv U e (unitE I G e) z (J (unitE I G e ≫ pGl U e)) (J' (thick R I e ≫ eSec G)) *
      val (L := U.LG.L) U.LG.rig (thick R I e) z J' = val (L := D.toPre.P.L) D.toPre.rig (thick R I e) z J := by
  have hp : unitE I G e ≫ pGl U e = thick R I e ≫ eSec D.toPre.P.A := eSec_pG I (U.gt e)
  have hf : unitE I G e ≫ fGl I G e = thick R I e ≫ eSec G := eSec_fstG I e G
  rw [hp]
  have m₁ : z ∈ unitE I G e ⁻¹ᵁ
      ((D.toPre.P.L.pull (U.gt e).pG.left).U (fun _ => J (thick R I e ≫ eSec D.toPre.P.A)) ⊓
        (U.LG.L.pull (fstG I e G).left).U (fun _ => J' (thick R I e ≫ eSec G))) :=
    ⟨mem_pull.2 ((congrArg (fun q => q z ∈ D.toPre.P.L.U (J (thick R I e ≫ eSec D.toPre.P.A))) hp).mpr (hJ _)),
      mem_pull.2 ((congrArg (fun q => q z ∈ U.LG.L.U (J' (thick R I e ≫ eSec G))) hf).mpr (hJ' _))⟩
  have m₂ : z ∈ thick R I e ⁻¹ᵁ (U.LG.L.pull (eSec G)).U (fun _ => J' (thick R I e ≫ eSec G)) :=
    mem_pull.2 (hJ' (thick R I e ≫ eSec G))
  have m₃ : z ∈ thick R I e ⁻¹ᵁ (D.toPre.P.L.pull (eSec D.toPre.P.A)).U
      (fun _ => J (thick R I e ≫ eSec D.toPre.P.A)) := mem_pull.2 (hJ (thick R I e ≫ eSec D.toPre.P.A))
  have W := congrArg (gm (𝟙 _) z _) (U.w_rig e (fun _ => J (thick R I e ≫ eSec D.toPre.P.A),
    fun _ => J' (thick R I e ≫ eSec G)) (_ ⊓ _ ⊓ _) (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)
    inf_le_right)
  exact ((map_mul _ _ _).trans (congrArg₂ (· * ·) (gm_rp₁ _ z _ _ _ (by exact ⟨⟨m₁, m₂⟩, m₃⟩) _)
    (gm_rp₁ _ z _ _ _ (by exact ⟨⟨m₁, m₂⟩, m₃⟩) _))).symm.trans (W.trans (gm_rp₁ _ z _ _ _ (by exact ⟨⟨m₁, m₂⟩, m₃⟩) _))
end GlobalTheory.ExpansionValueZero
