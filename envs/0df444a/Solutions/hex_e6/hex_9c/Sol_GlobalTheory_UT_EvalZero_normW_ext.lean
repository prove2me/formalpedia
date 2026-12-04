-- Prove2me | solution 1 for GlobalTheory.UT.EvalZero.normW_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:46:50.843009+00:00
-- url     : https://prove2.me/submissions/30da74b3-3b7f-4801-96ac-8d6a8a427c00

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_82.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SumFCalculus
import Definitions.hex_79.hex_05.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionValueZero
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_a2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValueAtOrigin
import Theorems.hex_43.hex_b7.Thm_GlobalTheory_UT_EvalZero_gm_comp_map
import Theorems.hex_d3.hex_fe.Thm_GlobalTheory_UT_EvalZero_val_comp_map
import Theorems.hex_3f.hex_94.Thm_GlobalTheory_UT_EvalZero_eK_gen
import Theorems.hex_cd.hex_5d.Thm_GlobalTheory_UT_EvalZero_eK_fst
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.EvalZero
open GlobalTheory.UT.CoefBasic GlobalTheory.ExpansionValueZero GlobalTheory.BoxExpansion
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
variable (F : Type) [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.UT.EvalZero
theorem _root_.solution {w₀ : W0 U} {ρ : LB.Gen (A.L.pull (eSec A.A))} (h : NormW U w₀ ρ) (z : Sp F) {JA JG}
    (hA : Good A.L z JA) (hG : Good U.LG.L z JG) :
    (pw w₀ (jFK (R := R) F ≫ eSec ((Over.pullback (jK R)).obj G)) z (JA (jFK (R := R) F ≫ eSec A.A))
        (JG ((jFK (R := R) F ≫ jK R) ≫ eSec G))).val *
      (val (L := A.L) (φ := fun _ : PUnit => eSec A.A) (ε := fun _ => 1) ρ (jFK (R := R) F) z JA).val =
      (val (L := U.LG.L) (φ := fun _ : PUnit => eSec G) (ε := fun _ => 1) U.LG.rig (jFK (R := R) F ≫ jK R) z JG).val := by
  have hA' : Good A.L (jFK (R := R) F z) (fun ψ => JA (jFK (R := R) F ≫ ψ)) := fun ψ => hA (jFK (R := R) F ≫ ψ)
  have hG' : Good U.LG.L (jFK (R := R) F z) (fun ψ => JG (jFK (R := R) F ≫ ψ)) := fun ψ => hG (jFK (R := R) F ≫ ψ)
  have e := congrArg (fun u => ((jFK (R := R) F).stalkMap z).hom u.val) (h.2.2 _ _ _ hA' hG')
  have mA := (congrArg (fun q => q (jFK (R := R) F z) ∈ A.L.U (JA (jFK (R := R) F ≫ eSec A.A))) (eK_gen U)).mpr (hA' _)
  have mG := (congrArg (fun q => q (jFK (R := R) F z) ∈ U.LG.L.U (JG (jFK (R := R) F ≫ jK R ≫ eSec G)))
    (eK_fst (G := G))).mpr (hG' _)
  rw [Category.assoc]
  refine Eq.trans ?_ (e.trans (val_comp_map _ _ _ _ rfl z hG).symm)
  refine Eq.trans (congrArg₂ (· * ·) ?_ ?_) (map_mul _ _ _).symm
  · exact gm_comp_map _ _ z _ (by exact ⟨mem_pull.2 mG, mem_pull.2 mA⟩) _
  · exact val_comp_map _ _ _ _ (Category.comp_id _) z hA
end GlobalTheory.UT.EvalZero
