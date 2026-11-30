-- Prove2me | solution 1 for GlobalTheory.FrameAdjUp.corr_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:09:50.057276+00:00
-- url     : https://prove2.me/submissions/df8c884b-2238-41ee-a0c8-ed38697d7a20

import Mathlib
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_04.hex_74.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartPrimTrPfA
import Definitions.hex_16.hex_06.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartPf
import Definitions.hex_90.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExistsTruncatedIntegralChart
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_9b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameSymmetryIffPullback
import Definitions.hex_f9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameAdjointnessSeriesOfPullback
import Theorems.hex_10.hex_d6.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_val_scale
import Theorems.hex_fa.hex_5d.Thm_GlobalTheory_FrameSym_good_exists
import Theorems.hex_db.hex_d0.Thm_GlobalTheory_FrameSym_val_scale
import Theorems.hex_0b.hex_a7.Thm_GlobalTheory_FrameSym_val_tie
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open MvPolynomial (X)
noncomputable section
open GlobalTheory GlobalTheory.FrameAdjUp
variable {X X' Y P P' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {K K₁ W : Type} [Fintype K] [Fintype K₁]
  [Fintype W]
namespace GlobalTheory.FrameAdjUp
theorem _root_.solution (hL : L.IsLB) (hL' : L'.IsLB) (w : LB.Iso L' (L.pull F)) (φ' : K → (Y ⟶ X')) (ε : K → ℤ)
    (a : LB.Gen (LB.LinComb L' φ' ε)) (c : LB.Gen (LB.LinComb L (fun k => φ' k ≫ F) ε))
    (hm : LB.Gen.Maps (LB.linCombIso w φ' ε) a (flatGen L F φ' ε c))
    (φ : K₁ → (Y ⟶ X)) (ε₁ : K₁ → ℤ) (e : LB.Gen (LB.LinComb L φ ε₁)) (hc : LB.Gen.Corr L _ _ _ _ c e)
    (ψ' : W → (P' ⟶ X')) (ψ : W → (P ⟶ X)) (δ : W → ℤ) (v' : LB.Gen (LB.LinComb L' ψ' δ))
    (v : LB.Gen (LB.LinComb L ψ δ)) (l' : Y ⟶ P') (l : Y ⟶ P)
    (hv : ∀ (y : Y) J J', Good L y J → Good L' y J' → val v l y J =
      (∏ k, gw w (l' ≫ ψ' k) y (J ((l' ≫ ψ' k) ≫ F)) (J' (l' ≫ ψ' k)) ^ δ k) * val v' l' y J')
    (s₁ s₂ : Y ⟶ Y)
    (hs : FormEq (Sum.elim (fun k => l' ≫ ψ' k) (fun k => s₁ ≫ φ' k)) (Sum.elim δ ε) (fun k => s₂ ≫ φ' k) ε)
    (u : Γ(Y, ⊤)ˣ)
    (h : LB.Gen.Corr L' _ _ _ _ (LB.mulGen L' _ _ _ _ (LB.pullGen L' ψ' δ v' l') (LB.pullGen L' φ' ε a s₁))
      (FrameSym.scale _ _ u (LB.pullGen L' φ' ε a s₂))) :
    LB.Gen.Corr L _ _ _ _ (LB.mulGen L _ _ _ _ (LB.pullGen L ψ δ v l) (LB.pullGen L φ ε₁ e s₁))
      (FrameSym.scale _ _ u (LB.pullGen L φ ε₁ e s₂)) := by
  refine corr_of_val hL fun y J hJ => ?_
  obtain ⟨J', hJ'⟩ := FrameSym.good_exists hL' y
  have h' := val_corr hJ' h (𝟙 Y)
  rw [val_mul hJ', FrameSym.val_scale _ _ _ _ hJ', val_pull hJ', val_pull hJ', val_pull hJ'] at h'
  rw [val_mul hJ, FrameSym.val_scale _ _ _ _ hJ, val_pull hJ, val_pull hJ, val_pull hJ, ← val_corr hJ hc,
    ← val_corr hJ hc, FrameSym.val_tie w φ' ε a c hm _ y hJ hJ', FrameSym.val_tie w φ' ε a c hm _ y hJ hJ']
  simp only [Category.id_comp] at h' ⊢
  have p := hs _ (fun q => gw w q y (J (q ≫ F)) (J' q))
  rw [Fintype.prod_sum_type] at p
  simp only [Sum.elim_inl, Sum.elim_inr] at p
  rw [hv y J J' hJ hJ', _root_.mul_mul_mul_comm, p, h', _root_.mul_left_comm]
end GlobalTheory.FrameAdjUp
