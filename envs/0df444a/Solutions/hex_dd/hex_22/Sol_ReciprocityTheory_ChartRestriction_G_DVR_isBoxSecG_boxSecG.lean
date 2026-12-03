-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.isBoxSecG_boxSecG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:07:26.23279+00:00
-- url     : https://prove2.me/submissions/d0c70cdf-4142-4920-8727-5dd8a2c0dc1d

import Definitions.hex_ac.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExp
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Theorems.hex_50.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_unit_cancel
import Theorems.hex_a3.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linCombIso_isGen
import Theorems.hex_f8.hex_0b.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linCombIso_res
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_b2.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_rs_rs
import Theorems.hex_14.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_secOfIso_spec
import Theorems.hex_48.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tu_def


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ}
  {G G' : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
  {LG : LB G.left} {LG' : LB G'.left}
set_option maxHeartbeats 1000000
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution (pG : IsPowGrp G' G j) (w : LB.Iso LG' (boxLB LG pG.pr)) (hw : w.IsGen)
    (hLG : LG.IsLB) (hLG' : LG'.IsLB) (k : ℕ) (σ : Fin j → H0 LG k) :
    IsBoxSecG pG w k (boxSecG pG w hw hLG hLG' k σ) σ := by
  intro jN jL
  set V := (LB.div (boxLB LG pG.pr) LG').U (jN, jL) with hVdef
  have hVab : V ≤ LB.wchart LG' (fun _ : Fin 1 => 𝟙 G'.left) (fun _ => jL) ⊓
      LB.wchart (boxLB LG pG.pr) (fun _ : Fin 1 => 𝟙 G'.left) (fun _ => jN) :=
    fun _ hy => ⟨Set.mem_iInter.2 fun _ => hy.2, Set.mem_iInter.2 fun _ => hy.1⟩
  have hspec := congrArg (rs hVab) (secOfIso_spec (u := LB.linCombIso w (fun _ : Fin 1 => 𝟙 G'.left) (fun _ => (k : ℤ)))
    (boxSec LG (fun i => (pG.pr i).left) (k : ℤ) σ) (linCombIso_isGen w hw _ _)
    (linComb_isLB LG' hLG' _ _) (linComb_isLB _ (linComb_isLB LG hLG _ _) _ _) (fun _ => jL) (fun _ => jN))
  erw [rs_rs] at hspec
  have hspec2 := hspec.trans (isoCand_rs (LB.linCombIso w (fun _ : Fin 1 => 𝟙 G'.left) (fun _ => (k : ℤ)))
    (boxSec LG (fun i => (pG.pr i).left) (k : ℤ) σ) (fun _ => jL) (fun _ => jN) hVab)
  have hVd : V ≤ (LB.div (LB.LinComb (boxLB LG pG.pr) (fun _ : Fin 1 => 𝟙 G'.left) (fun _ => (k : ℤ)))
      (LB.LinComb LG' (fun _ : Fin 1 => 𝟙 G'.left) (fun _ => (k : ℤ)))).U ((fun _ => jN), (fun _ => jL)) :=
    fun _ hy => ⟨Set.mem_iInter.2 fun _ => hy.1, Set.mem_iInter.2 fun _ => hy.2⟩
  have hu : res hVd ((LB.linCombIso w (fun _ : Fin 1 => 𝟙 G'.left) (fun _ => (k : ℤ))).s ((fun _ => jN), (fun _ => jL))) =
      w.s (jN, jL) ^ k := by
    erw [linCombIso_res, Fin.prod_univ_one]
    show tu (LB.div (boxLB LG pG.pr) LG').U w.s V (𝟙 G'.left) (jN, jL) ^ (k : ℤ) = _
    rw [tu_def (U := (LB.div (boxLB LG pG.pr) LG').U) (u := w.s) (ψ := 𝟙 G'.left) (p := (jN, jL)) (V := V)
      (fun _ hy => hy), zpow_natCast]
    congr 1
    ext
    simp only [res, pullU, Units.coe_map, MonoidHom.coe_coe, Scheme.Hom.id_app]
    show (G'.left.presheaf.map (homOfLE _).op).hom ((w.s (jN, jL)).val) = (w.s (jN, jL)).val
    rw [show (homOfLE (le_refl V)).op = 𝟙 _ from Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
    rfl
  have key := unit_cancel _ _ _ _ hspec2 hu
  refine key.trans ?_
  simp only [boxSec, boxSecF]
  refine (map_prod ((G'.left.presheaf.map (homOfLE _).op).hom) _ _).trans (Finset.prod_congr rfl fun i _ => ?_)
  exact rs_rs _ _ _
end ReciprocityTheory.ChartRestriction.G.DVR
