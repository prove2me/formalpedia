-- Prove2me | solution 1 for GlobalTheory.existsUnique_thetaOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:02:28.824061+00:00
-- url     : https://prove2.me/submissions/f8bd51d5-73df-4d92-b52e-f3464b6469a4

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_9c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSecIsMul
import Definitions.hex_9d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueThetaOf
import Theorems.hex_09.hex_df.Thm_GlobalTheory_ThetaOfArc_exists_same_left
import Theorems.hex_c3.hex_cb.Thm_GlobalTheory_ThetaOfArc_exists_same_right
import Theorems.hex_88.hex_62.Thm_GlobalTheory_ThetaOfArc_Same_unique
import Theorems.hex_e8.hex_b2.Thm_GlobalTheory_ThetaOfArc_Same_mul_iff
import Theorems.hex_3d.hex_1a.Thm_GlobalTheory_ThetaOfArc_Same_mem_nonzeroLocus
import Theorems.hex_a3.hex_ed.Thm_GlobalTheory_ThetaOfArc_isPullTerm_mul
import Theorems.hex_e7.hex_84.Thm_GlobalTheory_ThetaOfArc_thetaOf_iff
import Theorems.hex_aa.hex_8d.Thm_GlobalTheory_ThetaOfArc_secIsMul_of_weight_zero
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_48.hex_11.Thm_GlobalTheory_ConstFam_IsFETranslate_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_17.hex_f6.Thm_GlobalTheory_IntegralExpansion_exists_secIsMul
import Theorems.hex_03.hex_91.Thm_GlobalTheory_SectionBaseChange_mem_nonzeroLocus
import Theorems.hex_bd.hex_27.Thm_GlobalTheory_ThetaUnit_IsPullTerm_mem_nonzeroLocus
import Theorems.hex_2d.hex_5a.Thm_GlobalTheory_ThetaUnit_IsPullTerm_unique
import Theorems.hex_59.hex_98.Thm_GlobalTheory_ThetaUnit_existsUnique_pullTerm
import Theorems.hex_3f.hex_f0.Thm_GlobalTheory_ThetaUnit_exists_mem_nonzeroLocus
import Theorems.hex_ff.hex_94.Thm_GlobalTheory_ThetaUnit_exists_theta_arc
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_97.hex_84.Thm_GlobalTheory_expandsAt_secIsMul
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory
open GlobalTheory.ThetaUnit GlobalTheory.ThetaOfArc IsLocalRing
namespace GlobalTheory
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] (b : O →+* A) (a : ArcIn Dw l β A b) (χ : Sp (PowerSeries A) ⟶ Y.X) (W : Wit Y a χ) (th : a.D₀.P.L.Sec), ThNZ th → (∃! θ : LB.Sec W.t.PP.L, ThetaOf W th θ) ∧ ∀ θ, ThetaOf W th θ → (∀ s : LB.Sec W.t.PP.L, ∃! r : PowerSeries A, ∀ i, s.f i = constFn W.t.G.hom _ r * θ.f i) ∧ (∃ g : W.t.G.left, W.t.G.hom g = IsLocalRing.closedPoint (PowerSeries A) ∧ g ∈ Out.nonzeroLocus θ) ∧ ∀ (r : A) (th' : a.D₀.P.L.Sec) (θ' : LB.Sec W.t.PP.L), ThMul r th th' → (ThetaOf W th' θ' ↔ ∀ i, θ'.f i = constFn W.t.G.hom _ (PowerSeries.C (R := A) r) * θ.f i) := by
  intro hL _ E _ _ _ H Dw l Xo c O _ β Y A _ _ _ _ b a χ W th hth
  have hI : Ideal.span {(PowerSeries.X : PowerSeries A)} ≤ maximalIdeal (PowerSeries A) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_maximalIdeal, mem_nonunits_iff,
      PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_X]
    exact not_isUnit_zero
  have hb : W.P.U.LG.L = W.t.PP.L := congrArg (fun q => q.L) W.P.bundle
  obtain ⟨⟨t, ht, htu⟩, hnz⟩ := existsUnique_pullTerm W th
  have ht₀ := hnz t ht hth (closedPoint _)
  obtain ⟨σ, fam, rfl, hE, hmem, huq, hgen, -⟩ := exists_theta_arc hL.globalFns hL.secBaseChange hI W t ht₀
  have key : ∀ θ, ThetaOf W th θ ↔ Same σ θ := fun θ => by
    rw [thetaOf_iff]
    refine ⟨fun ⟨σ₁, f₁, h₁, h₂, h₃⟩ => huq σ₁ f₁ (htu _ h₂) h₁ ▸ h₃, fun h => ⟨σ, fam, hE, ht, h⟩⟩
  refine ⟨?_, fun θ hθ => ⟨fun s => ?_, ?_, fun r th' θ' hm => ?_⟩⟩
  · obtain ⟨θ, hθ⟩ := exists_same_right hb σ
    exact ⟨θ, (key θ).2 hθ, fun θ' h => ((key θ').1 h).unique hb hθ⟩
  · obtain ⟨s', hs'⟩ := exists_same_left hb s
    simpa only [((key θ).1 hθ).mul_iff hb W.t.G.hom _ hs'] using hgen s'
  · obtain ⟨g, hg, hn⟩ := exists_mem_nonzeroLocus hI W.P.U.toUnifPre (hE 0) ht₀ hmem
    exact ⟨g, hg, ((key θ).1 hθ).mem_nonzeroLocus hb hn⟩
  · choose fam' hfam' using fun α =>
      IntegralExpansion.exists_secIsMul W.P.D.toPre.P.A.hom (PowerSeries.C (R := A) r) (fam α)
    have hp : IsPullTerm W.P.D.toPre W.φ W.w th' (fam' 0) :=
      isPullTerm_mul a.D₀.P.A.hom _ W.spec.1.1.w r hm ht (hfam' 0)
    rw [thetaOf_iff]
    refine ⟨fun ⟨σ₁, f₁, h₁, h₂, h₃⟩ => (((key θ).1 hθ).mul_iff hb W.t.G.hom _ h₃).1 ?_, fun h => ?_⟩
    · exact secIsMul_of_weight_zero W.P.U.toUnifPre σ σ₁ fam f₁ hE h₁ huq _
        (h₂.unique a.D₀.P.isLB hp ▸ hfam' 0)
    · obtain ⟨σ', hσ'⟩ := exists_same_left hb θ'
      exact ⟨σ', fam', fun n => expandsAt_secIsMul _ _ _ _ _ _ n 1 _ σ σ' fam fam'
        ((((key θ).1 hθ).mul_iff hb W.t.G.hom _ hσ').2 h) hfam' (hE n), hp, hσ'⟩
end GlobalTheory
