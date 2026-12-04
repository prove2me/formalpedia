-- Prove2me | solution 1 for GlobalTheory.PowUnif.cub_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:29:03.218931+00:00
-- url     : https://prove2.me/submissions/b0feb956-8045-4a78-be3c-49c7e4f6558b

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_35.hex_63.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ChangeChart
import Definitions.hex_f8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RatioTrans
import Definitions.hex_eb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TripleProductPointCompProjection
import Definitions.hex_44.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CubBoxVal
import Theorems.hex_b7.hex_a7.Thm_GlobalTheory_PowUnif_tri_map
import Theorems.hex_88.hex_8c.Thm_GlobalTheory_PowUnif_psum_comp
import Theorems.hex_b4.hex_83.Thm_GlobalTheory_PowUnif_w_cub_val
import Theorems.hex_85.hex_11.Thm_GlobalTheory_PowUnif_cub_box_val
import Theorems.hex_5e.hex_ad.Thm_GlobalTheory_PowUnif_gm_box_pull
import Theorems.hex_65.hex_8e.Thm_GlobalTheory_PowUnif_rel_box
import Theorems.hex_d9.hex_37.Thm_P2M_GlobalTheory_WCub_tri_th__d2b9dc26ad83
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.PowUnif
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.BoxFamily GlobalTheory.UnifPullRig GlobalTheory.WCub
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {j : ℕ} {D D' : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G G' : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
namespace GlobalTheory.PowUnif
theorem _root_.solution (hG : GlobalFnsSt) (pD : IsPowDeg D'.toPre D.toPre j) (pG : IsPowGrp G' G j) (U : UnifPre I D A G)
    (e : ℕ) (g' : GtCoord I D'.toPre e G')
    (hq : ∀ i, g'.pG.left ≫ (pD.pw.pr i).left = rhoE I pG e i ≫ (U.gt e).pG.left)
    (w' : LB.Iso ((boxLB U.LG.L pG.pr).pull (fstG I e G').left) (D'.toPre.P.L.pull g'.pG.left))
    (Q : BoxSquare (T := (thickObj R I e G).left) (T' := (thickObj R I e G').left) pD.w (U.w e) w' (rhoE I pG e))
    (T : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))) (x : Fin 3 → (T ⟶ thickObj R I e G'))
    (jL : thK → Fin j → U.LG.L.ι) (jM : thK → D'.toPre.P.L.ι)
    (cM : LB.Coh D'.toPre.P.L (fun k => tri (thick R I e) g'.pG x ≫ thφ D'.toPre.P.A (x3 D'.toPre.P.A) k) jM)
    (y : T.left) (hB : tri (thick R I e) g'.pG x y ∈ LB.wchart D'.toPre.P.L (thφ D'.toPre.P.A (x3 D'.toPre.P.A)) jM)
    (hL : tri (thick R I e) (fstG I e G') x y ∈ LB.wchart (boxLB U.LG.L pG.pr) (thφ G' (x3 G')) jL) :
    gm (tri (thick R I e) g'.pG x) y (LB.wchart D'.toPre.P.L (thφ D'.toPre.P.A (x3 D'.toPre.P.A)) jM)
        (D'.toPre.cub.t.s jM) =
      (∏ k : thK, Geo.Tor.gw w' (psum (thickObj R I e G') x k.down).left y (jM k) (fun _ => jL k) ^ thε k) *
      gm (tri (thick R I e) (fstG I e G') x) y (LB.wchart (boxLB U.LG.L pG.pr) (thφ G' (x3 G')) jL)
        ((boxCub pG U.LG.L U.cubG.t).s jL) := by
  have := g'.q_hom
  have := (U.gt e).q_hom
  have hρ : ∀ i, rhoE I pG e i ≫ fGl I G e = fGl I G' e ≫ (pG.pr i).left := fun i => pullback.lift_fst _ _ _
  let ρ : Fin j → (thickObj R I e G' ⟶ thickObj R I e G) := fun i => (Over.pullback (thick R I e)).map (pG.pr i)
  have ps : ∀ i (k : thK), (psum (thickObj R I e G') x k.down).left ≫ rhoE I pG e i =
      (psum (thickObj R I e G) (fun a => x a ≫ ρ i) k.down).left := fun i k => by
    have := pG.hom i
    exact psum_comp x (ρ i) k.down
  have f₂ := tri_thφ (thick R I e) g'.pG x g'.q rfl
  have f₃ := fun i => tri_thφ (thick R I e) (fstG I e G) (fun a => x a ≫ ρ i) (𝟙 _) (Category.id_comp _).symm
  have f₄ := fun i => tri_thφ (thick R I e) (U.gt e).pG (fun a => x a ≫ ρ i) (U.gt e).q rfl
  have hψ : ∀ i a, thφ G' (x3 G') a ≫ (pG.pr i).left = (pG.pr i ⊗ₘ pG.pr i ⊗ₘ pG.pr i).left ≫ thφ G (x3 G) a :=
    fun i a => letI := pG.hom i; (CubeMap.ofHom (pG.pr i)).psum_comm a.down
  have t := fun i => (tri_map (thick R I e) (fstG I e G) (fstG I e G') x (ρ i) (pG.pr i) (hρ i).symm).2
  have key := rel_box (T := (thickObj R I e G).left) (T' := (thickObj R I e G').left) D.toPre.P.isLB D'.toPre.P.isLB
    U.LG.isLB (U.w_gen e) Q hρ hq (K := thK) (ε := thε) y (fun k => (psum (thickObj R I e G') x k.down).left)
    (φ := thφ G (x3 G)) (ψ := thφ D.toPre.P.A (x3 D.toPre.P.A)) (ψ' := thφ D'.toPre.P.A (x3 D'.toPre.P.A))
    U.cubG.isGen D.toPre.cub.t D'.toPre.cub.t (tri (thick R I e) g'.pG x)
    (fun i => tri (thick R I e) (U.gt e).pG (fun a => x a ≫ ρ i))
    (fun i => tri (thick R I e) (fstG I e G) (fun a => x a ≫ ρ i))
    (fun i k => (congrArg (· ≫ fGl I G e) (ps i k)).trans (f₃ i k).symm) (fun k => (f₂ k).symm)
    (fun i k => (congrArg (· ≫ pGl U e) (ps i k)).trans (f₄ i k).symm)
    (cub_box_val hG pD e (U.gt e).pG g'.pG x ρ hq y)
    (fun i J N hJ hN => (w_cub_val U e T (fun a => x a ≫ ρ i) y hJ hN).trans (congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun k _ => by rw [ps i k]) rfl))
    jL jM cM (Set.mem_iInter.1 hB) (fun k i => by
      have a : ((tri (thick R I e) (fstG I e G') x ≫ thφ G' (x3 G') k) ≫ (pG.pr i).left) y ∈ U.LG.L.U (jL k i) :=
        Set.mem_iInter.1 (Set.mem_iInter.1 hL k) i
      rw [Category.assoc, hψ, ← Category.assoc, t] at a
      exact a)
  refine key.trans (congrArg₂ (· * ·) rfl (Eq.trans (Finset.prod_congr rfl fun i _ => ?_)
    (gm_box_pull U.LG.L (fun i => (pG.pr i).left) _ hψ (fun _ => U.cubG.t) _ y jL hL).symm))
  rw [t]
end GlobalTheory.PowUnif
