-- Prove2me | solution 1 for GlobalTheory.LN.Frames.exists_chartFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:59:17.285419+00:00
-- url     : https://prove2.me/submissions/24ff95e2-445b-45cc-a2bc-521e8e805a46

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_a7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsStandardSmoothOfRelativeDimensionAwayJacobian
import Definitions.hex_cc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoAppTopOfIsPullbackOfSurjective
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Theorems.hex_2c.hex_92.Thm_GlobalTheory_LN_Frames_mem_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.LN
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
open GlobalTheory.LN.Frames
variable {Z : Scheme.{0}} (G : Over Z) (A : LB Z) (N : ℕ)
namespace GlobalTheory.LN.Frames
theorem _root_.solution (hA : A.IsLB) (T : Over Z) (i : A.ι) (hT : ∀ t, T.hom t ∈ A.U i) :
    ∃ e, IsChartFrame G A N T i e := by
  have le : ∀ j : Fin 1 → PUnit → A.ι, LB.wchart (A.pull G.hom) (fun _ : Fin 1 => (snd T G).left) j ≤
      ((snd T G).left ≫ G.hom) ⁻¹ᵁ (A.U (j 0 PUnit.unit) ⊓ A.U i) := fun j y hy =>
    ⟨mem_pull (L := A) (F := G.hom) (x := (snd T G).left y) |>.1 (Set.mem_iInter.1 hy 0), mem_chart G A hT (𝟙 _) y⟩
  have v : ∀ (j : Fin 1 → PUnit → A.ι) (Y : Scheme.{0}) (r : Y ⟶ (T ⊗ G).left) (y : Y),
      r y ∈ LB.wchart (A.pull G.hom) (fun _ : Fin 1 => (snd T G).left) j →
      gs r y _ (res (le j) (pullU _ _ (A.g (j 0 PUnit.unit) i)) ^ N).val =
        (gm (r ≫ (snd T G).left ≫ G.hom) y _ (A.g (j 0 PUnit.unit) i) ^ N).val := fun j Y r y hy => by
    rw [gs_unit r y _ hy, map_pow, gm_res r y _ hy,
      gm_pull r ((snd T G).left ≫ G.hom) y (A.U (j 0 PUnit.unit) ⊓ A.U i) (le j hy)]
  refine ⟨⟨fun j => (res (le j) (pullU _ _ (A.g (j 0 PUnit.unit) i)) ^ N).val, fun j j' => fn_ext fun y hy => ?_⟩,
    fun Y r y J hJ => v _ Y r y (hJ.mem (fun _ : Fin 1 => (snd T G).left) r)⟩
  refine ((gs_res (𝟙 _) y _ hy _).trans (v j _ _ y hy.1)).trans (Eq.trans ?_ ((gs_mul (𝟙 _) y _ hy _ _).trans
    (congrArg₂ (· * ·) ((gs_unit (𝟙 _) y _ hy _).trans
      (congrArg Units.val (gm_linComb (A.pull G.hom) _ _ (𝟙 _) y j j' hy.1 hy.2)))
      ((gs_res (𝟙 _) y _ hy _).trans (v j' _ _ y hy.2)))).symm)
  have h1 := Set.mem_iInter.1 hy.1 (0 : Fin 1)
  have h2 := Set.mem_iInter.1 hy.2 (0 : Fin 1)
  rw [Fin.prod_univ_one, gm_pull_g A G.hom (𝟙 _ ≫ (snd T G).left) y (j 0) (j' 0) h1 h2, zpow_natCast, ← Units.val_mul,
    ← mul_pow, Category.assoc, gm_cocycle hA (𝟙 _ ≫ (snd T G).left ≫ G.hom) y (i := j 0 PUnit.unit) (j := j' 0 PUnit.unit)
      ((mem_pull (L := A) (F := G.hom) (x := (snd T G).left y)).1 h1)
      ((mem_pull (L := A) (F := G.hom) (x := (snd T G).left y)).1 h2) (mem_chart G A hT (𝟙 _) y)]
end GlobalTheory.LN.Frames
