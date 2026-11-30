-- Prove2me | solution 1 for GlobalTheory.AlphaPair.JetUniv.univ_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:47:11.158734+00:00
-- url     : https://prove2.me/submissions/ca6c5584-6bd0-4e8c-8ddc-c2b88eb08cec

import Mathlib
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_GermEvalOneStandardPointSelf
import Definitions.hex_ae.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_UniversalChartPointsOverFieldPoint
import Theorems.hex_8b.hex_06.Thm_GlobalTheory_AlphaPair_JetUniv_aug_X
import Theorems.hex_10.hex_9c.Thm_GlobalTheory_AlphaPair_JetUniv_ker_aug_pow
import Theorems.hex_d4.hex_ae.Thm_GlobalTheory_AlphaPair_JetUniv_one_at_iff
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_8d.hex_d2.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_jet_hom_ext
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_bf.hex_c4.Thm_GlobalTheory_ChartBaseChange_exists_pt_of_aug
import Theorems.hex_dd.hex_14.Thm_GlobalTheory_ChartBaseChange_fib_cond
import Theorems.hex_2f.hex_01.Thm_GlobalTheory_ChartBaseChange_fib_ker
import Theorems.hex_0f.hex_f0.Thm_GlobalTheory_ChartBaseChange_pt_eps_self
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_1c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pt_injective
import Theorems.hex_27.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_pt
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.AlphaPair GlobalTheory.AlphaPair.JetUniv
open GlobalTheory.ChartBaseChange (fib fibLift fibFst fibSnd fib_cond fib_ker exists_pt_of_aug pt_eps_self)
variable {V : Type} [CommRing V] {G : Over (Sp V)} [GrpObj G] {κ : Type}
namespace GlobalTheory.AlphaPair.JetUniv
theorem _root_.solution [IsLocalRing V] {x : GlobalTheory.PowGerm.JetPts G κ} (hx : GlobalTheory.PowGerm.IsUnivJ G κ x)
    {A Ω : Type} [CommRing A] [Algebra V A] [CommRing Ω] [Algebra V Ω] (q : A →ₐ[V] Ω) (hq : Function.Surjective q)
    {m : ℕ} (hJ : RingHom.ker q ^ (m + 1) = ⊥) (y : Chart.sp (R₀ := V) A ⟶ G) (hy : Chart.spMap q ≫ y = 1) :
    ∃! ψ : Jet V κ m →ₐ[V] A, (∀ i, q (ψ (Ideal.Quotient.mk _ (MvPolynomial.X i))) = 0) ∧
      y.left = spMap (ψ : Jet V κ m →+* A) ≫ (x m).left := by
  obtain ⟨C⟩ := Chart.exists_chart G
  obtain ⟨h, hh, hqh⟩ := exists_pt_of_aug C q hq hJ y hy
  obtain ⟨k, hk, hqk⟩ := exists_pt_of_aug C (jetAug : Jet V κ m →ₐ[V] V)
    (fun r => ⟨algebraMap _ _ r, AlgHom.commutes _ r⟩) (ker_aug_pow m) (toSp (x m)) ((one_at_iff _ _).1 (hx.2.1 m))
  have hk' : (x m).left = (Chart.pt C k).left := congrArg CommaMorphism.left hk
  have mv : ∀ {B : Type} [CommRing B] [Algebra V B] (v : Jet V κ m →ₐ[V] B),
      spMap (v : Jet V κ m →+* B) ≫ (x m).left = (Chart.pt C (v.comp k)).left := by
    intro B _ _ v
    rw [hk', ← Chart.spMap_pt]
    rfl
  let h₀ := fibLift q (Chart.eps C) h hqh
  obtain ⟨ψ₀, ⟨ha, hψ₀⟩, hu⟩ := hx.2.2 (fib q) (fibFst q) m (fib_ker q hJ) (ofSp (Chart.pt C h₀)) (by
    rw [one_at_iff]
    show Chart.spMap _ ≫ Chart.pt C h₀ = 1
    rw [Chart.spMap_pt]
    exact pt_eps_self C)
  have h0 : h₀ = ψ₀.comp k :=
    Chart.pt_injective C (Over.OverMorphism.ext ((congrArg CommaMorphism.left hψ₀).trans (mv ψ₀)))
  refine ⟨(fibSnd q).comp ψ₀, ⟨fun i => ?_, ?_⟩, ?_⟩
  · rw [AlgHom.comp_apply, fib_cond, ← AlgHom.comp_apply (fibFst q), ha, aug_X, map_zero]
  · rw [mv, AlgHom.comp_assoc, ← h0, hh]
    rfl
  · rintro v ⟨hv0, hv1⟩
    have hv : q.comp v = (Algebra.ofId V Ω).comp jetAug :=
      Formalism.MainNotions.ModuliIntegralCharts.H1.GermD.jet_hom_ext fun i => by
        rw [AlgHom.comp_apply, AlgHom.comp_apply, hv0, aug_X, map_zero]
    have hvk : h = v.comp k :=
      Chart.pt_injective C (Over.OverMorphism.ext ((congrArg CommaMorphism.left hh).symm.trans (hv1.trans (mv v))))
    have e := hu (fibLift q jetAug v hv) ⟨rfl, Over.OverMorphism.ext (by
      refine Eq.trans ?_ (mv _).symm
      show (Chart.pt C h₀).left = _
      congr 2
      refine AlgHom.ext fun s => Subtype.ext (Prod.ext ?_ ?_)
      · exact (AlgHom.congr_fun hqk s).symm
      · exact AlgHom.congr_fun hvk s)⟩
    rw [← e]
    rfl
end GlobalTheory.AlphaPair.JetUniv
