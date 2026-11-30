-- Prove2me | solution 1 for GlobalTheory.Reg.ChartInhab.exists_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:46:16.573074+00:00
-- url     : https://prove2.me/submissions/0cf78c90-86d6-47f7-a6fe-179a0ada92f2

import Mathlib
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_32.hex_2f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankLie
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Theorems.hex_a2.hex_9e.Thm_GlobalTheory_Reg_ChartInhab_toGx_snd
import Theorems.hex_f2.hex_2c.Thm_GlobalTheory_Reg_ChartInhab_le_toGx
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_39.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_compat
import Theorems.hex_f2.hex_f2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_down


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.ChartInhab
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
variable {V : Type} [CommRing V] {x : Sp V ⟶ Xo.X} {G : SAB H (Sp V)} (m : SABMap G Xo.univ.t x)
variable {w : LB.Iso G.PP.L (Xo.univ.t.PP.L.pull m.φ)}
namespace GlobalTheory.Reg.ChartInhab
theorem _root_.solution (hw : PGen w) (s : LB.Sec (PPx x)) : ∃ τ, SecRel m w s τ := by
  let σ : ∀ j, Γ(G.G.left, m.φ ⁻¹ᵁ Xo.univ.t.PP.L.U j) := fun j =>
    ((toGx m).appLE _ _ (le_toGx m j)).hom (s.f (fun _ => j))
  have gP : ∀ (Z : Scheme.{0}) (r : Z ⟶ G.G.left) (z : Z) j, m.φ (r z) ∈ Xo.univ.t.PP.L.U j →
      gs r z _ (σ j) = gs (r ≫ toGx m) z _ (s.f (fun _ => j)) := fun Z r z j hz =>
    gs_appLE (toGx m) _ _ (le_toGx m j) r z hz _
  obtain ⟨τ, hτ⟩ := sec_down hw Xo.univ.t.PP.isLB G.PP.isLB σ fun y j j' h₁ h₂ => by
    have m₁ : (𝟙 _ ≫ toGx m) y ∈ (PPx x).U (fun _ => j) := le_toGx m j h₁
    have m₂ : (𝟙 _ ≫ toGx m) y ∈ (PPx x).U (fun _ => j') := le_toGx m j' h₂
    have gg : gm (𝟙 _ ≫ toGx m) y _ ((PPx x).g (fun _ => j) (fun _ => j')) =
        gm m.φ y (Xo.univ.t.PP.L.U j ⊓ Xo.univ.t.PP.L.U j') (Xo.univ.t.PP.L.g j j') :=
      (gm_linComb Xo.univ.t.PP.L (K := Fin 1) (fun _ => (snd (Over.mk x) Xo.univ.t.G).left) (fun _ => 1)
        (𝟙 _ ≫ toGx m) y _ _ m₁ m₂).trans
        (by rw [Fin.prod_univ_one, zpow_one, Category.assoc, toGx_snd, Category.id_comp])
    exact (gP _ (𝟙 _) y j h₁).trans ((gs_compat s (𝟙 _ ≫ toGx m) y m₁ m₂).trans
      (congrArg₂ (· * ·) (congrArg Units.val gg) (gP _ (𝟙 _) y j' h₂).symm))
  exact ⟨τ, fun Z r z j k h₁ h₂ => (gP Z r z j h₁).symm.trans (hτ Z r z j k h₁ h₂)⟩
end GlobalTheory.Reg.ChartInhab
