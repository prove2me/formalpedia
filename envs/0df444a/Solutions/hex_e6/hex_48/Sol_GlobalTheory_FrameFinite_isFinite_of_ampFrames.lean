-- Prove2me | solution 1 for GlobalTheory.FrameFinite.isFinite_of_ampFrames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:06:56.169549+00:00
-- url     : https://prove2.me/submissions/27249115-f482-4b4f-9576-32b968fa96d0

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_d7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsStableBasOfPullback
import Definitions.hex_ab.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LocallyQuasiFiniteOfTrivialOnFibres
import Definitions.hex_9e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteOfAmpleDeterminantFramesPullback
import Theorems.hex_95.hex_e2.Thm_GlobalTheory_FrameFinite_exists_gen_pull
import Theorems.hex_46.hex_9d.Thm_GlobalTheory_FrameFinite_exists_sec_fin
import Theorems.hex_a7.hex_42.Thm_GlobalTheory_AmpleFibre_locallyQuasiFinite_of_trivial_on_fibres
import Theorems.hex_b1.hex_0c.Thm_GlobalTheory_FrameBasis_basisAlong_iff
import Theorems.hex_8c.hex_f2.Thm_GlobalTheory_FrameBasis_basisAlong_of_ampFrames
import Theorems.hex_f2.hex_94.Thm_GlobalTheory_FrameBasis_exists_stableBas_local
import Theorems.hex_35.hex_c9.Thm_GlobalTheory_FrameBasis_stableBas_of_traits
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FrameFinite
open GlobalTheory.SecAff GlobalTheory.LN GlobalTheory.ThetaAct GlobalTheory.GeomPointSections GlobalTheory.FrameBasis
namespace GlobalTheory.FrameFinite
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Z Y : Scheme.{0}) [IsLocallyNoetherian Z] (z : Z ⟶ Sp ℤ) (t : SAB H Z) (t' : SAB H Y) (f : Z ⟶ Y) (_ : SABMap t t' f) (N : ℕ) (_ : GlobalTheory.LN.AmpFrames t.G t.PP.L N), 0 < N → Geo.Tor.IsNormalScheme Z → Flat z → IsProper t.G.hom → Out.RelAmple t.G t.PP.L → Out.KTriv t.G t.PP.L → IsProper f → IsFinite f := by
  intro h₁ h₂ E _ _ _ H Z Y _ z t t' f ν N A hN hZ hz hp hA hK hf
  have hL := t.PP.isLB
  have hb := basisAlong_of_ampFrames h₁ h₂ E H Z z t N A hN hZ hz hp hA hK
  have s₁ : ∀ i, StableBas fun _ : Fin 1 => SecM.ofSec t.G (A.th i) := fun i =>
    stableBas_of_traits hL _ (exists_stableBas_local h₂.secBaseChangeAny t hp hA hK 1 le_rfl) fun p =>
      ⟨(A.A.U i).toScheme.presheaf.stalk p, inferInstance, inferInstance, (A.A.U i).toScheme.fromSpecStalk p,
        Scheme.fromSpecStalk_closedPoint, (basisAlong_iff hL _ _ _).1 (hb i _ _).1⟩
  have s₂ : ∀ i, StableBas fun k => SecM.ofSec t.G (A.b i k) := fun i =>
    stableBas_of_traits hL _ (exists_stableBas_local h₂.secBaseChangeAny t hp hA hK N hN) fun p =>
      ⟨(A.A.U i).toScheme.presheaf.stalk p, inferInstance, inferInstance, (A.A.U i).toScheme.fromSpecStalk p,
        Scheme.fromSpecStalk_closedPoint, (basisAlong_iff hL _ _ _).1 (hb i _ _).2⟩
  obtain ⟨w, hw, -⟩ := ν.lin
  have : LocallyQuasiFinite f := by
    refine GlobalTheory.AmpleFibre.locallyQuasiFinite_of_trivial_on_fibres Z Y f A.A hf A.isLB (fun x => ?_) fun k _ _ y C _ i hi => ?_
    · obtain ⟨d, s, -, hs⟩ := A.ample x
      obtain ⟨s', e⟩ := exists_sec_fin A.isLB d s
      exact ⟨d, s', by rw [e]; exact hs⟩
    · have : JacobsonSpace C := LocallyOfFiniteType.jacobsonSpace (i ≫ pullback.snd f y)
      obtain ⟨c, -, hc⟩ := nonempty_inter_closedPoints (Z := (Set.univ : Set C)) Set.univ_nonempty
        isClosed_univ.isLocallyClosed
      replace hc : IsClosed {c} := hc
      obtain ⟨x, hx⟩ : ∃ x : Sp k ⟶ C, x ≫ i ≫ pullback.snd f y = 𝟙 _ :=
        ⟨pointOfClosedPoint _ c hc, pointOfClosedPoint_comp _ c hc⟩
      obtain ⟨i₀, hi₀⟩ := exists_chart A.isLB ((x ≫ i ≫ pullback.fst f y) (IsLocalRing.closedPoint k))
      have hr : Set.range (x ≫ i ≫ pullback.fst f y) ⊆ Set.range (A.A.U i₀).ι := by
        rintro _ ⟨u, rfl⟩
        obtain rfl : u = IsLocalRing.closedPoint k := Subsingleton.elim (α := PrimeSpectrum k) _ _
        exact ⟨⟨_, hi₀⟩, rfl⟩
      refine exists_gen_pull ν.cart.1 ((isGen_iff w).1 hw) hL t'.PP.isLB A s₁ s₂ _ i₀
        ((i ≫ pullback.snd f y) ≫ IsOpenImmersion.lift _ _ hr) ?_
      rw [Category.assoc, IsOpenImmersion.lift_fac_assoc]
      simp only [Category.assoc, pullback.condition, reassoc_of% hx]
  exact IsFinite.of_isProper_of_locallyQuasiFinite f
end GlobalTheory.FrameFinite
