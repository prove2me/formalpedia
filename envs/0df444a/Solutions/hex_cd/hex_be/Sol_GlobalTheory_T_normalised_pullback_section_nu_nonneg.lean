-- Prove2me | solution 1 for GlobalTheory.T.normalised_pullback_section_nu_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:41:38.330315+00:00
-- url     : https://prove2.me/submissions/c39477b1-97b5-43bd-b199-2bc77fd334be

import Mathlib
import Definitions.hex_c6.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NormalisedPullbackSectionNuNonneg
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_b7.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NormalisedPullbackSectionNuNonnegStatement
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_dc.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_CubicalStructures_CubicalPullBaseChangeSt
import Theorems.hex_07.hex_a2.Thm_GlobalTheory_GenericCross_endK_fst
import Theorems.hex_2c.hex_bb.Thm_GlobalTheory_GenericCross_endK_snd
import Theorems.hex_9b.hex_c9.Thm_GlobalTheory_GenericCross_gs_scal
import Theorems.hex_3c.hex_9f.Thm_GlobalTheory_GenericCross_isUnit_cst
import Theorems.hex_c6.hex_92.Thm_GlobalTheory_GenericGenerated_exists_secK_isUnit
import Theorems.hex_7a.hex_8f.Thm_GlobalTheory_MixedCross_cross_pow
import Theorems.hex_4a.hex_e9.Thm_GlobalTheory_MixedCross_sec_eq_of_thick
import Theorems.hex_6e.hex_1a.Thm_GlobalTheory_NormPullExp_exists_transport
import Theorems.hex_c0.hex_ea.Thm_GlobalTheory_NormPullExp_final_alg
import Theorems.hex_8e.hex_33.Thm_GlobalTheory_NormPullExp_pgen_cast
import Theorems.hex_d8.hex_0e.Thm_GlobalTheory_NormPullExp_pmaps_cast
import Theorems.hex_87.hex_7e.Thm_GlobalTheory_NormPullExp_rig_val
import Theorems.hex_eb.hex_9c.Thm_GlobalTheory_NormPullExp_twist_val
import Theorems.hex_7a.hex_28.Thm_GlobalTheory_PullExpField_of_generic
import Theorems.hex_d3.hex_74.Thm_GlobalTheory_PullExpInt_main
import Theorems.hex_9f.hex_ca.Thm_GlobalTheory_PullExpansion_sval_eq_mul_of_id
import Theorems.hex_10.hex_da.Thm_GlobalTheory_PullExpansion_unitK_endK
import Theorems.hex_62.hex_52.Thm_GlobalTheory_PullExpansion_unitK_snd
import Theorems.hex_c3.hex_b0.Thm_GlobalTheory_PullIntegral_sval_of_secScal
import Theorems.hex_dd.hex_3b.Thm_GlobalTheory_PullLevelOne_eq_of_pow_four_five
import Theorems.hex_c4.hex_a4.Thm_GlobalTheory_PullLevelOne_exists_pull_pow
import Theorems.hex_3a.hex_c5.Thm_GlobalTheory_PullLin_exists_pull_linearMap
import Theorems.hex_01.hex_63.Thm_GlobalTheory_SectionRatio_ratio_glue
import Theorems.hex_b5.hex_a3.Thm_GlobalTheory_T_existsUnique_compatibleSection_expansion_integralFramedPoint
import Theorems.hex_4e.hex_b7.Thm_GlobalTheory_T_value_at_unitSection_genericFibre
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_f2.hex_06.Thm_GlobalTheory_twistBaseChange
import Theorems.hex_cb.hex_29.Thm_GlobalTheory_twisting_statements_of_laws
import Theorems.hex_4e.hex_65.Thm_GlobalTheory_unifPre_genericFibre_surjective_appTop_and_isIntegral
import Theorems.hex_95.hex_79.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_pullSecs_fe__2268c046654f
import Theorems.hex_f7.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_XB
import Theorems.hex_c2.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_pullAl
import Theorems.hex_7c.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_fstG_act
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_3c.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_pow
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
import Theorems.hex_79.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_ext_val
import Theorems.hex_6f.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_pullMulSec
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_13.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_sval_mulSec
import Theorems.hex_1a.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_sval_powSec
import Theorems.hex_ad.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_sval_pullSec
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi
variable {X Y Y' Z : Scheme.{0}}
variable (L : LB X)
variable {L} {K K' : Type} [Fintype K] [Fintype K']
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
namespace GlobalTheory.NormPullExp
section Norm
variable {S₁ S₂ S' Y : Scheme.{0}} {G₁ : Over S₁} {G₂ : Over S₂} {G' : Over S'} [GrpObj G₁] [IsCommMonObj G₁]
  [GrpObj G₂] [IsCommMonObj G₂] [GrpObj G'] [IsCommMonObj G']
theorem exists_norm (L₁ : RigLB G₁) (L₂ : RigLB G₂) (L' : RigLB G') {F₁ : G'.left ⟶ G₁.left} {F₂ : G'.left ⟶ G₂.left}
    {e₁ : (𝟙_ (Over S')).left ⟶ (𝟙_ (Over S₁)).left} {e₂ : (𝟙_ (Over S')).left ⟶ (𝟙_ (Over S₂)).left}
    {w₁ : LB.Iso L'.L (L₁.L.pull F₁)} {w₂ : LB.Iso L'.L (L₂.L.pull F₂)} (hw₁ : PGen w₁) (hw₂ : PGen w₂)
    (he₁ : eSec G' ≫ F₁ = e₁ ≫ eSec G₁) (he₂ : eSec G' ≫ F₂ = e₂ ≫ eSec G₂)
    (r₁ : PMaps w₁ (K := PUnit) (fun _ => eSec G') (fun _ => eSec G₁) (fun _ => 1) L'.rig L₁.rig e₁)
    (r₂ : PMaps w₂ (K := PUnit) (fun _ => eSec G') (fun _ => eSec G₂) (fun _ => 1) L'.rig L₂.rig e₂)
    (a' : G'.left ⟶ G'.left) (a₁ : G₁.left ⟶ G₁.left) (ha₁ : a' ≫ F₁ = F₁ ≫ a₁) (h0 : eSec G' ≫ a' = eSec G')
    (ψ : Y ⟶ G'.left) (g₀ g₁ : Y ⟶ G₂.left) (hg₀ : ψ ≫ F₂ = g₀) (hg₁ : (ψ ≫ a') ≫ F₂ = g₁)
    (o : (𝟙_ (Over S')).left ⟶ Y) (ho : o ≫ ψ = eSec G') (a b : ℤ)
    (α₀ : LB.Gen (LB.LinComb L₁.L (K := Fin 2) ![𝟙 G₁.left, a₁] ![a, -b])) (hα : α₀.IsGen)
    (hc : LB.Gen.Corr L₁.L _ _ _ _ (LB.pullGen L₁.L _ _ α₀ (eSec G₁))
      (LB.mulGen L₁.L _ _ _ _ (rigPow G₁ L₁.L L₁.rig a) (rigPow G₁ L₁.L L₁.rig (-b)))) :
    ∃ u : LB.Gen (LB.LinComb L₂.L (K := Fin 2) ![g₀, g₁] ![a, -b]), u.IsGen ∧
      (∀ (Z : Scheme.{0}) (r : Z ⟶ (𝟙_ (Over S')).left) (z : Z) (J₂), Good L₂.L z J₂ →
        val u (r ≫ o) z J₂ = val L₂.rig (r ≫ e₂) z J₂ ^ (a - b)) ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (J₁ J₂ J'), Good L₁.L z J₁ → Good L₂.L z J₂ → Good L'.L z J' →
        val u r z J₂ = val α₀ ((r ≫ ψ) ≫ F₁) z J₁ *
          (ratio w₁ w₂ (r ≫ ψ) z J₁ J₂ J' ^ a * ratio w₁ w₂ ((r ≫ ψ) ≫ a') z J₁ J₂ J' ^ (-b)) := by
  have e₁' : ∀ k, (![ψ, ψ ≫ a'] : Fin 2 → _) k ≫ F₁ = (ψ ≫ F₁) ≫ (![𝟙 G₁.left, a₁] : Fin 2 → _) k := fun k => by
    fin_cases k
    · exact (Category.comp_id _).symm
    · show (ψ ≫ a') ≫ F₁ = (ψ ≫ F₁) ≫ a₁
      rw [Category.assoc, Category.assoc, ha₁]
  have e₂' : ∀ k, (![ψ, ψ ≫ a'] : Fin 2 → _) k ≫ F₂ = (![g₀, g₁] : Fin 2 → _) k := fun k => by
    fin_cases k
    · exact hg₀
    · exact hg₁
  obtain ⟨u, hu, hv⟩ := exists_transport L₁.isLB L₂.isLB L'.isLB hw₁ hw₂ (K := Fin 2) ![ψ, ψ ≫ a'] e₁' e₂' ![a, -b]
    (LB.pullGen L₁.L _ _ α₀ (ψ ≫ F₁)) (pullGen_isGen _ _ _ _ hα _)
  have main : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (J₁ J₂ J'), Good L₁.L z J₁ → Good L₂.L z J₂ → Good L'.L z J' →
        val u r z J₂ = val α₀ ((r ≫ ψ) ≫ F₁) z J₁ *
          (ratio w₁ w₂ (r ≫ ψ) z J₁ J₂ J' ^ a * ratio w₁ w₂ ((r ≫ ψ) ≫ a') z J₁ J₂ J' ^ (-b)) := by
    intro Z r z J₁ J₂ J' hJ₁ hJ₂ hJ'
    have f₁ := fun k => (congrArg (r ≫ ·) (e₁' k).symm).trans (Category.assoc _ _ _).symm
    have f₂ := fun k => (congrArg (r ≫ ·) (e₂' k).symm).trans (Category.assoc _ _ _).symm
    have := hv Z r z (fun k => J₁ ((r ≫ (![ψ, ψ ≫ a'] : Fin 2 → _) k) ≫ F₁))
      (fun k => J₂ ((r ≫ (![ψ, ψ ≫ a'] : Fin 2 → _) k) ≫ F₂)) (fun k => J' (r ≫ (![ψ, ψ ≫ a'] : Fin 2 → _) k))
      (Set.mem_iInter.2 fun k => (congrArg (fun q => q z ∈ L₁.L.U (J₁ ((r ≫ (![ψ, ψ ≫ a'] : Fin 2 → _) k) ≫ F₁))) (f₁ k)).mpr (hJ₁ _))
      (Set.mem_iInter.2 fun k => (congrArg (fun q => q z ∈ L₂.L.U (J₂ ((r ≫ (![ψ, ψ ≫ a'] : Fin 2 → _) k) ≫ F₂))) (f₂ k)).mpr (hJ₂ _)) (hJ'.mem _ r)
    rw [← val_of u r z J₂ _ (fun k => congrArg J₂ (f₂ k)), ← val_of _ r z J₁ _ (fun k => congrArg J₁ (f₁ k)),
      val_pull hJ₁, Fin.prod_univ_two] at this
    rw [Category.assoc r ψ F₁, Category.assoc r ψ a']
    exact this
  refine ⟨u, hu, fun Z r z J₂ hJ₂ => ?_, main⟩
  choose J₁ hJ₁ using fun χ : Z ⟶ G₁.left => exists_chart L₁.isLB (χ z)
  choose J' hJ' using fun χ : Z ⟶ G'.left => exists_chart L'.isLB (χ z)
  have c := val_corr hJ₁ hc (r ≫ e₁)
  rw [val_pull hJ₁, val_mul hJ₁] at c
  have p : ∀ k : ℤ, val (rigPow G₁ L₁.L L₁.rig k) (r ≫ e₁) z J₁ = val L₁.rig (r ≫ e₁) z J₁ ^ k := fun k =>
    map_zpow _ _ _
  rw [main Z _ z J₁ J₂ J' hJ₁ hJ₂ hJ', Category.assoc r o ψ, ho, Category.assoc r _ a', h0, Category.assoc r _ F₁,
    he₁, ← Category.assoc, c, p, p, rig_val he₁ r₁ r z hJ₁ hJ', rig_val he₂ r₂ r z hJ₂ hJ', ratio, sub_eq_add_neg,
    zpow_add, _root_.mul_mul_mul_comm, ← mul_zpow, ← mul_zpow, mul_right_comm, mul_div_cancel]
end Norm
end GlobalTheory.NormPullExp
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.MixedCross
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem main : lemmaBSt.{0} → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (H : Geo.Tor.Host E) (t : Geo.Tor.SAB H (Spec (CommRingCat.of V))) (P : Geo.Tor.PELUnif (maximalIdeal V) t) (a : NumberField.RingOfIntegers E) (N : ℕ), (letI := H.starRing; a * star a = (N : NumberField.RingOfIntegers E)) → 0 < N → letI := H.starRing;  ∀ (X : LB.Gen (LB.LinComb P.D.toPre.P.L (K := Fin 2) ![𝟙 P.D.toPre.P.A.left, (P.oD.onB.act a).left] ![((1 * N : ℕ) : ℤ), -((1 : ℕ) : ℤ)])) (k₁ k₂ m₁ m₂ : ℕ), m₁ * k₁ = m₂ * k₂ → ∀ (σ₁ : H0 P.U.LG.L (k₁ * N)) (τ₁ : H0 P.U.LG.L k₁) (σ₂ : H0 P.U.LG.L (k₂ * N)) (τ₂ : H0 P.U.LG.L k₂), (∀ e : ℕ, (∀ (Z : Scheme.{0}) (r : Z ⟶ (thickObj V (maximalIdeal V) e t.G).left) (z : Z) (J), Geo.Tor.Good P.D.toPre.P.L z J → ∀ jL jL', (r ≫ fGl (maximalIdeal V) t.G e) z ∈ P.U.LG.L.U jL → ((r ≫ ((Over.pullback (thick V (maximalIdeal V) e)).map (t.act.act a)).left) ≫ fGl (maximalIdeal V) t.G e) z ∈ P.U.LG.L.U jL' → (wv P.U.toUnifPre e r z (J (r ≫ pGl P.U.toUnifPre e)) jL ^ (k₁ * N)).val * sv P.U.toUnifPre (k₁ * N) σ₁ (r ≫ fGl (maximalIdeal V) t.G e) z jL = (Geo.Tor.val X (r ≫ pGl P.U.toUnifPre e) z J ^ k₁).val * ((wv P.U.toUnifPre e (r ≫ ((Over.pullback (thick V (maximalIdeal V) e)).map (t.act.act a)).left) z (J ((r ≫ ((Over.pullback (thick V (maximalIdeal V) e)).map (t.act.act a)).left) ≫ pGl P.U.toUnifPre e)) jL' ^ k₁).val * sv P.U.toUnifPre k₁ τ₁ ((r ≫ ((Over.pullback (thick V (maximalIdeal V) e)).map (t.act.act a)).left) ≫ fGl (maximalIdeal V) t.G e) z jL'))) → (∀ e : ℕ, (∀ (Z : Scheme.{0}) (r : Z ⟶ (thickObj V (maximalIdeal V) e t.G).left) (z : Z) (J), Geo.Tor.Good P.D.toPre.P.L z J → ∀ jL jL', (r ≫ fGl (maximalIdeal V) t.G e) z ∈ P.U.LG.L.U jL → ((r ≫ ((Over.pullback (thick V (maximalIdeal V) e)).map (t.act.act a)).left) ≫ fGl (maximalIdeal V) t.G e) z ∈ P.U.LG.L.U jL' → (wv P.U.toUnifPre e r z (J (r ≫ pGl P.U.toUnifPre e)) jL ^ (k₂ * N)).val * sv P.U.toUnifPre (k₂ * N) σ₂ (r ≫ fGl (maximalIdeal V) t.G e) z jL = (Geo.Tor.val X (r ≫ pGl P.U.toUnifPre e) z J ^ k₂).val * ((wv P.U.toUnifPre e (r ≫ ((Over.pullback (thick V (maximalIdeal V) e)).map (t.act.act a)).left) z (J ((r ≫ ((Over.pullback (thick V (maximalIdeal V) e)).map (t.act.act a)).left) ≫ pGl P.U.toUnifPre e)) jL' ^ k₂).val * sv P.U.toUnifPre k₂ τ₂ ((r ≫ ((Over.pullback (thick V (maximalIdeal V) e)).map (t.act.act a)).left) ≫ fGl (maximalIdeal V) t.G e) z jL'))) → ∀ (Z : Scheme.{0}) (r : Z ⟶ t.G.left) (y : Z) (J), Geo.Tor.Good P.U.LG.L y J → Geo.Tor.sval σ₁ r y J ^ m₁ * Geo.Tor.sval τ₂ (r ≫ (t.act.act a).left) y J ^ m₂ = Geo.Tor.sval σ₂ r y J ^ m₂ * Geo.Tor.sval τ₁ (r ≫ (t.act.act a).left) y J ^ m₁ := by
  intro hB V _ _ _ E _ _ _ H t P a N haN hN X k₁ k₂ m₁ m₂ hm σ₁ τ₁ σ₂ τ₂ h₁ h₂
  classical
  have : Smooth t.G.hom := t.semi.smooth
  have : IsSeparated t.G.hom := t.semi.separated
  have : QuasiCompact t.G.hom := t.semi.quasiCompact
  have : GeometricallyConnected t.G.hom := t.semi.geomConnected
  have hL : P.U.LG.L.IsLB := P.U.LG.isLB
  have hD : P.D.toPre.P.L.IsLB := P.D.toPre.P.isLB
  have eA : ∀ (Z : Scheme.{0}) (r : Z ⟶ t.G.left) (y : Z) (J : (Z ⟶ t.G.left) → P.U.LG.L.ι), Good P.U.LG.L y J →
      sval (H1.SectionArithmetic.mulSec (H1.SectionArithmetic.powSec (fun _ : Fin m₁ => σ₁)) (H1.SectionArithmetic.pullSec (H1.SectionArithmetic.powSec (fun _ : Fin m₂ => τ₂)) (t.act.act a).left)) r y J = sval σ₁ r y J ^ m₁ * sval τ₂ (r ≫ (t.act.act a).left) y J ^ m₂ := by
    intro Z r y J hJ
    rw [H1.SectionArithmetic.sval_mulSec _ _ r y hJ, H1.SectionArithmetic.sval_pullSec _ _ r y hJ, H1.SectionArithmetic.sval_powSec _ r y hJ,
      H1.SectionArithmetic.sval_powSec _ _ y hJ]
    simp [Finset.prod_const]
  have eB : ∀ (Z : Scheme.{0}) (r : Z ⟶ t.G.left) (y : Z) (J : (Z ⟶ t.G.left) → P.U.LG.L.ι), Good P.U.LG.L y J →
      sval (H1.SectionArithmetic.mulSec (H1.SectionArithmetic.powSec (fun _ : Fin m₂ => σ₂)) (H1.SectionArithmetic.pullSec (H1.SectionArithmetic.powSec (fun _ : Fin m₁ => τ₁)) (t.act.act a).left)) r y J = sval σ₂ r y J ^ m₂ * sval τ₁ (r ≫ (t.act.act a).left) y J ^ m₁ := by
    intro Z r y J hJ
    rw [H1.SectionArithmetic.sval_mulSec _ _ r y hJ, H1.SectionArithmetic.sval_pullSec _ _ r y hJ, H1.SectionArithmetic.sval_powSec _ r y hJ,
      H1.SectionArithmetic.sval_powSec _ _ y hJ]
    simp [Finset.prod_const]
  obtain ⟨B', hB'⟩ : ∃ B' : type_of% (H1.SectionArithmetic.mulSec (H1.SectionArithmetic.powSec (fun _ : Fin m₁ => σ₁)) (H1.SectionArithmetic.pullSec (H1.SectionArithmetic.powSec (fun _ : Fin m₂ => τ₂)) (t.act.act a).left)),
      ∀ (Z : Scheme.{0}) (r : Z ⟶ t.G.left) (z : Z) (J : (Z ⟶ t.G.left) → P.U.LG.L.ι), Good P.U.LG.L z J →
        sval B' r z J = sval (H1.SectionArithmetic.mulSec (H1.SectionArithmetic.powSec (fun _ : Fin m₂ => σ₂)) (H1.SectionArithmetic.pullSec (H1.SectionArithmetic.powSec (fun _ : Fin m₁ => τ₁)) (t.act.act a).left)) r z J := by
    refine exists_sec hL ?_ _
    intro U _ h
    simp only [Fintype.prod_sum_type, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Sum.elim_inl, Sum.elim_inr, Category.comp_id]
    have hz : (m₁ : ℤ) * k₁ = m₂ * k₂ := by exact_mod_cast hm
    simp only [← zpow_natCast, ← zpow_mul]
    congr 2
    · push_cast
      linear_combination (-(N : ℤ)) * hz
    · push_cast
      linear_combination hz
  have hthick : ∀ (e : ℕ) (z : (thickObj V (maximalIdeal V) e t.G).left)
      (J : ((thickObj V (maximalIdeal V) e t.G).left ⟶ t.G.left) → P.U.LG.L.ι), Good P.U.LG.L z J →
      sval (H1.SectionArithmetic.mulSec (H1.SectionArithmetic.powSec (fun _ : Fin m₁ => σ₁)) (H1.SectionArithmetic.pullSec (H1.SectionArithmetic.powSec (fun _ : Fin m₂ => τ₂)) (t.act.act a).left)) (fGl (maximalIdeal V) t.G e) z J = sval B' (fGl (maximalIdeal V) t.G e) z J := by
    intro e z J hJ
    rw [hB' _ _ z J hJ, eA _ _ z J hJ, eB _ _ z J hJ]
    obtain ⟨JD, hJD, -⟩ := exists_good P.D.toPre.P.L hD z (K := Empty) Empty.elim Empty.elim
      (fun a => a.elim) (fun a => a.elim)
    have m1 : (𝟙 _ ≫ fGl (maximalIdeal V) t.G e) z ∈ P.U.LG.L.U (J (fGl (maximalIdeal V) t.G e ≫ 𝟙 t.G.left)) := by
      simpa using hJ (fGl (maximalIdeal V) t.G e ≫ 𝟙 t.G.left)
    have m2 : ((𝟙 _ ≫ ((Over.pullback (thick V (maximalIdeal V) e)).map (t.act.act a)).left) ≫
        fGl (maximalIdeal V) t.G e) z ∈
          P.U.LG.L.U (J ((fGl (maximalIdeal V) t.G e ≫ (t.act.act a).left) ≫ 𝟙 t.G.left)) := by
      have hz := hJ ((fGl (maximalIdeal V) t.G e ≫ (t.act.act a).left) ≫ 𝟙 t.G.left)
      have eq : (𝟙 _ ≫ ((Over.pullback (thick V (maximalIdeal V) e)).map (t.act.act a)).left) ≫
          fGl (maximalIdeal V) t.G e = (fGl (maximalIdeal V) t.G e ≫ (t.act.act a).left) ≫ 𝟙 t.G.left := by
        rw [Category.id_comp, Category.comp_id]
        exact fstG_act _ _ _
      rw [eq]
      exact hz
    have c := cross_pow _ _ _ hm _ _ _ _ (h₁ e _ (𝟙 _) z JD hJD _ _ m1 m2) (h₂ e _ (𝟙 _) z JD hJD _ _ m1 m2)
    unfold sv at c
    simp only [Category.id_comp, fGl, fstG_act] at c
    unfold sval
    simp only [fGl]
    exact c
  intro Z r y J hJ
  rw [← eA Z r y J hJ, ← eB Z r y J hJ, ← hB' Z r y J hJ]
  have hAB := sec_eq_of_thick hB t.G hL _ B' hthick
  unfold sval
  rw [hAB]
end GlobalTheory.MixedCross
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.GenericCross
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem main : Laws → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (H : Geo.Tor.Host E) (t : Geo.Tor.SAB H (Spec (CommRingCat.of V))) (P : Geo.Tor.PELUnif (maximalIdeal V) t) (a : NumberField.RingOfIntegers E) (N : ℕ), (letI := H.starRing; a * star a = (N : NumberField.RingOfIntegers E)) → 0 < N → letI := H.starRing;  ∀ (k₁ : ℕ) (s₁ : P.U.SecK k₁) (F₁ : Fam P.D.toPre (FractionRing V) k₁) (u₁ : P.U.SecK (k₁ * N)) (F₁' : Fam P.D.toPre (FractionRing V) (k₁ * N)), P.U.Expands k₁ s₁ F₁ → P.U.Expands (k₁ * N) u₁ F₁' → PullAl P.D (FractionRing V) P.oD a k₁ N F₁ F₁' → ∀ (k₂ : ℕ) (s₂ : P.U.SecK k₂) (F₂ : Fam P.D.toPre (FractionRing V) k₂) (u₂ : P.U.SecK (k₂ * N)) (F₂' : Fam P.D.toPre (FractionRing V) (k₂ * N)), P.U.Expands k₂ s₂ F₂ → P.U.Expands (k₂ * N) u₂ F₂' → PullAl P.D (FractionRing V) P.oD a k₂ N F₂ F₂' → ∀ m₁ m₂ : ℕ, m₁ * k₁ = m₂ * k₂ → ∀ (y : (pullback t.G.hom (jK V) : Scheme.{0})) (J), Geo.Tor.Good P.U.LG.L y J → Geo.Tor.sval u₁ (𝟙 _) y J ^ m₁ * Geo.Tor.sval s₂ (endK (t.act.act a)) y J ^ m₂ = Geo.Tor.sval u₂ (𝟙 _) y J ^ m₂ * Geo.Tor.sval s₁ (endK (t.act.act a)) y J ^ m₁ := by
  intro hL V _ _ _ E _ _ _ H t P a N hN hN0 k₁ s₁ F₁ u₁ F₁' he₁ he₁' hp₁ k₂ s₂ F₂ u₂ F₂' he₂ he₂' hp₂
    m₁ m₂ hm y J hJ
  let _ : StarRing (NumberField.RingOfIntegers E) := H.starRing
  obtain ⟨uΨ, huΨ, -⟩ := P.w0
  obtain ⟨X, hX, hXc⟩ := exists_XB (D := P.D) (hL := P.D.toPre.P.isLB) (oa := P.oD) (w0 := H.w0) (uΨ := uΨ)
    (huΨ := huΨ) (a := a) (N := N) (hN := hN) (hN1 := by omega) (k := 1)
  obtain ⟨c₁, σ₁, τ₁, hc₁, hτ₁, hσ₁, ht₁⟩ := GlobalTheory.PullExpInt.main hL.globalFns V E H t P a N hN hN0 X hX hXc
    k₁ s₁ F₁ u₁ F₁' he₁ he₁' hp₁
  obtain ⟨c₂, σ₂, τ₂, hc₂, hτ₂, hσ₂, ht₂⟩ := GlobalTheory.PullExpInt.main hL.globalFns V E H t P a N hN hN0 X hX hXc
    k₂ s₂ F₂ u₂ F₂' he₂ he₂' hp₂
  have hx := GlobalTheory.MixedCross.main hL.lemmaB V E H t P a N hN hN0 X k₁ k₂ m₁ m₂ hm σ₁ τ₁ σ₂ τ₂ ht₁ ht₂ _
    (pullback.fst t.G.hom (jK V)) y J hJ
  have e₁ := GlobalTheory.PullIntegral.sval_of_secScal hσ₁ (𝟙 _) y hJ
  have e₂ := GlobalTheory.PullIntegral.sval_of_secScal hσ₂ (𝟙 _) y hJ
  have f₁ := GlobalTheory.PullIntegral.sval_of_secScal hτ₁ (endK (t.act.act a)) y hJ
  have f₂ := GlobalTheory.PullIntegral.sval_of_secScal hτ₂ (endK (t.act.act a)) y hJ
  rw [gs_scal, Category.id_comp, Category.id_comp] at e₁ e₂
  rw [gs_scal, endK_fst, ← Category.assoc, endK_snd] at f₁ f₂
  rw [e₁, e₂, f₁, f₂] at hx
  have hu : IsUnit (cst (pullback.snd t.G.hom (jK V) ≫ jK V) y c₁ ^ m₁ *
      cst (pullback.snd t.G.hom (jK V) ≫ jK V) y c₂ ^ m₂) :=
    ((isUnit_cst _ y hc₁).pow m₁).mul ((isUnit_cst _ y hc₂).pow m₂)
  apply hu.mul_left_cancel
  linear_combination hx
end GlobalTheory.GenericCross
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
theorem _root_.GlobalTheory.T.mixed_cross_identity_genericFibre : Laws → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (H : Geo.Tor.Host E) (t : Geo.Tor.SAB H (Spec (CommRingCat.of V))) (P : Geo.Tor.PELUnif (maximalIdeal V) t) (a : NumberField.RingOfIntegers E) (N : ℕ), (letI := H.starRing; a * star a = (N : NumberField.RingOfIntegers E)) → 0 < N → letI := H.starRing;  ∀ (k₁ : ℕ) (s₁ : P.U.SecK k₁) (F₁ : Fam P.D.toPre (FractionRing V) k₁) (u₁ : P.U.SecK (k₁ * N)) (F₁' : Fam P.D.toPre (FractionRing V) (k₁ * N)), P.U.Expands k₁ s₁ F₁ → P.U.Expands (k₁ * N) u₁ F₁' → PullAl P.D (FractionRing V) P.oD a k₁ N F₁ F₁' → ∀ (k₂ : ℕ) (s₂ : P.U.SecK k₂) (F₂ : Fam P.D.toPre (FractionRing V) k₂) (u₂ : P.U.SecK (k₂ * N)) (F₂' : Fam P.D.toPre (FractionRing V) (k₂ * N)), P.U.Expands k₂ s₂ F₂ → P.U.Expands (k₂ * N) u₂ F₂' → PullAl P.D (FractionRing V) P.oD a k₂ N F₂ F₂' → ∀ m₁ m₂ : ℕ, m₁ * k₁ = m₂ * k₂ → ∀ (y : (pullback t.G.hom (jK V) : Scheme.{0})) (J), Geo.Tor.Good P.U.LG.L y J → Geo.Tor.sval u₁ (𝟙 _) y J ^ m₁ * Geo.Tor.sval s₂ (endK (t.act.act a)) y J ^ m₂ = Geo.Tor.sval u₂ (𝟙 _) y J ^ m₂ * Geo.Tor.sval s₁ (endK (t.act.act a)) y J ^ m₁ := by
  first | exact @GlobalTheory.GenericCross.main | exact GlobalTheory.GenericCross.main | (intros; apply GlobalTheory.GenericCross.main <;> assumption)
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.PullExpansion
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem expands_pull_of_four_le : Laws → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (H : Geo.Tor.Host E) (t : Geo.Tor.SAB H (Spec (CommRingCat.of V))) (P : Geo.Tor.PELUnif (maximalIdeal V) t) (a : NumberField.RingOfIntegers E) (N : ℕ), (letI := H.starRing; a * star a = (N : NumberField.RingOfIntegers E)) → 0 < N → letI := H.starRing;  ∀ k : ℕ, 4 ≤ k → ∀ (s : P.U.SecK k) (F : Fam P.D.toPre (FractionRing V) k), P.U.Expands k s F → ∀ s' : P.U.SecK (k * N), IsPullByEnd P.U (t.act.act a) k N s s' → ∃ F' : Fam P.D.toPre (FractionRing V) (k * N), P.U.Expands (k * N) s' F' ∧ PullAl P.D (FractionRing V) P.oD a k N F F' := by
  intro hLaws V _ _ _ E _ _ _ H t P a N hN hN0
  letI := H.starRing
  intro k hk s F hs s' hs'
  obtain ⟨uΨ, huΨ, -, -⟩ := P.w0
  have hM : P.D.toPre.P.L.IsLB := P.D.toPre.P.isLB
  have hL : P.U.LG.L.IsLB := P.U.LG.isLB
  have hk1 : 1 ≤ k := by omega
  have hkN : 1 ≤ k * N := Nat.mul_pos hk1 hN0
  choose Fx hFx hFu using (P.U.expand k hk1).1
  choose Fp hFp using fun F : Fam P.D.toPre (FractionRing V) k =>
    exists_pullAl P.D (FractionRing V) hM P.oD H.w0 uΨ huΨ a N hN hN0 k F
      (pullSecs_fe' P.D (FractionRing V) hLaws.globalFns hM P.oD H.w0 P.w0 uΨ huΨ a N hN hN0 k F)
  choose sp hsp _ using (P.U.expand (k * N) hkN).2
  obtain rfl : F = Fx s := hFu s F hs
  refine ⟨Fp (Fx s), ?_, hFp _⟩
  obtain ⟨u, hu, hn, hrel⟩ := hs'
  haveI : IsMonHom (t.act.act a) := t.act.hom a
  have hF : FormEq (fun _ : Fin 1 => gK (G := t.G)) (fun _ => ((k * N : ℕ) : ℤ))
      (Sum.elim (fun _ : Fin 1 => endK (t.act.act a) ≫ gK) ![gK, endK (t.act.act a) ≫ gK])
      (Sum.elim (fun _ : Fin 1 => (k : ℤ)) ![((k * N : ℕ) : ℤ), -(k : ℤ)]) := fun U _ g => by
    simp only [Fintype.prod_sum_type, Fin.prod_univ_two, Fin.prod_univ_one, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, zpow_neg]
    rw [mul_left_comm, mul_inv_cancel, _root_.mul_one]
  obtain ⟨c, hc⟩ := GlobalTheory.SectionRatio.ratio_glue _ _ P.U.LG.L hL _ _ _ _ _ (fun _ : Fin 1 => gK) _ _ _
    (endK (t.act.act a)) hF u hu (P.U.SecK k) (fun s₀ => sp (Fp (Fx s₀))) (fun s₀ => s₀)
    (fun y J hJ => GlobalTheory.GenericGenerated.exists_secK_isUnit hLaws.ample V _ P.D P.A t.G P.U.toUnifPre k hk _ _ y J hJ)
    (fun i i' y J hJ => by
      have e := GlobalTheory.T.mixed_cross_identity_genericFibre hLaws V E H t P a N hN hN0 k i _ _ _ (hFx i) (hsp _) (hFp _) k i' _ _ _ (hFx i') (hsp _)
        (hFp _) 1 1 rfl y J hJ
      simpa only [pow_one] using e)
  obtain ⟨c₀, rfl⟩ := (GlobalTheory.unifPre_genericFibre_surjective_appTop_and_isIntegral hLaws.globalFns V _ P.D P.A t.G
    P.U.toUnifPre).1 c
  have hF' := fun (U : Type) (i : CommGroup U) g => (@hF U i g).symm
  have hc₀ : c₀ = 1 := fn_ext (V := ⊤) fun y _ => by
    choose J hJ using fun χ : Spec (CommRingCat.of (FractionRing V)) ⟶ t.G.left => exists_chart hL (χ y)
    have hJ' : Good P.U.LG.L y J := hJ
    obtain ⟨s₀, hs₀⟩ := GlobalTheory.GenericGenerated.exists_secK_isUnit hLaws.ample V _ P.D P.A t.G P.U.toUnifPre k hk _
      unitK y J hJ'
    obtain ⟨b, hb⟩ := exists_sec hL hF' (pullMulSec s₀ (endK (t.act.act a)) u hu)
    have e₁ := sval_eq_mul_of_id hL (sp (Fp (Fx s₀))) b _ (fun y J hJ => by
      rw [hb _ _ y J hJ, sval_pullMulSec _ _ u hu _ y hJ, Category.id_comp]
      exact hc s₀ y J hJ) unitK y J hJ'
    rw [hb _ _ y J hJ', sval_pullMulSec _ _ u hu _ y hJ', unitK_endK] at e₁
    have e₂ := GlobalTheory.T.value_at_unitSection_genericFibre hLaws V E H t P a N hN hN0 k s₀ _ _ _ (hFx s₀) (hsp _) (hFp _) y J hJ'
    have e₃ : val u unitK y J = val (L := P.U.LG.L) P.U.LG.rig (jK V) y J ^ (k * (N - 1)) := by
      have e := val_corr hJ' hn (𝟙 _)
      rw [val_pull hJ', val_pull hJ', Category.id_comp, Category.id_comp, val_pow] at e
      exact e
    have e₄ : gs unitK y ⊤ ((pullback.snd t.G.hom (jK V)).appTop.hom c₀) = gs (𝟙 _) y ⊤ c₀ :=
      (gs_pull unitK (pullback.snd t.G.hom (jK V)) y ⊤ trivial c₀).trans (by rw [unitK_snd])
    rw [e₂, e₃, e₄] at e₁
    rw [gs_eq (𝟙 _) y ⊤ trivial 1, map_one, map_one]
    refine (hs₀.mul (Units.isUnit (val (L := P.U.LG.L) P.U.LG.rig (jK V) y J ^ (k * (N - 1))))).mul_right_cancel ?_
    rw [← e₁, _root_.one_mul, mul_comm]
  have hss : s' = sp (Fp (Fx s)) := SecOps.sec_ext (sec_ext_val hL fun y J hJ => by
    rw [(secRel_iff hL _ _ _ _ _ _ _ _ _ u).1 hrel _ (𝟙 _) y J hJ, Category.id_comp, hc s y J hJ, hc₀, map_one,
      gs_eq (𝟙 _) y ⊤ trivial 1, map_one, map_one, _root_.one_mul])
  rw [hss]
  exact hsp _
end GlobalTheory.PullExpansion
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
theorem _root_.GlobalTheory.T.expansion_commutes_pullback_cmEndo_four_le : Laws → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (H : Geo.Tor.Host E) (t : Geo.Tor.SAB H (Spec (CommRingCat.of V))) (P : Geo.Tor.PELUnif (maximalIdeal V) t) (a : NumberField.RingOfIntegers E) (N : ℕ), (letI := H.starRing; a * star a = (N : NumberField.RingOfIntegers E)) → 0 < N → letI := H.starRing;  ∀ k : ℕ, 4 ≤ k → ∀ (s : P.U.SecK k) (F : Fam P.D.toPre (FractionRing V) k), P.U.Expands k s F → ∀ s' : P.U.SecK (k * N), IsPullByEnd P.U (t.act.act a) k N s s' → ∃ F' : Fam P.D.toPre (FractionRing V) (k * N), P.U.Expands (k * N) s' F' ∧ PullAl P.D (FractionRing V) P.oD a k N F F' := by
  first | exact @GlobalTheory.PullExpansion.expands_pull_of_four_le | exact GlobalTheory.PullExpansion.expands_pull_of_four_le | (intros; apply GlobalTheory.PullExpansion.expands_pull_of_four_le <;> assumption)
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.PullLevelOne
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem expands_pull_level_one : Laws → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (H : Geo.Tor.Host E) (t : Geo.Tor.SAB H (Spec (CommRingCat.of V))) (P : Geo.Tor.PELUnif (maximalIdeal V) t) (a : NumberField.RingOfIntegers E) (N : ℕ), (letI := H.starRing; a * star a = (N : NumberField.RingOfIntegers E)) → 0 < N → letI := H.starRing;  ∀ (s : P.U.SecK 1) (F : Fam P.D.toPre (FractionRing V) 1), P.U.Expands 1 s F → ∀ s' : P.U.SecK (1 * N), IsPullByEnd P.U (t.act.act a) 1 N s s' → ∃ F' : Fam P.D.toPre (FractionRing V) (1 * N), P.U.Expands (1 * N) s' F' ∧ PullAl P.D (FractionRing V) P.oD a 1 N F F' := by
  intro hLaws V _ _ _ E _ _ _ H t P a N hN hN0
  let := H.starRing
  intro s F hs s' hs'
  obtain ⟨uΨ, huΨ, -, -⟩ := P.w0
  have hM : P.D.toPre.P.L.IsLB := P.D.toPre.P.isLB
  obtain ⟨F', hF'⟩ := exists_pullAl P.D (FractionRing V) hM P.oD H.w0 uΨ huΨ a N hN hN0 1 F
    (pullSecs_fe' P.D (FractionRing V) hLaws.globalFns hM P.oD H.w0 P.w0 uΨ huΨ a N hN hN0 1 F)
  obtain ⟨s'', hs'', -⟩ := (P.U.expand (1 * N) (by omega)).2 F'
  obtain ⟨c, hc, hpow⟩ := exists_pull_pow P.U _ N s s' hs'
  have hint := (GlobalTheory.unifPre_genericFibre_surjective_appTop_and_isIntegral hLaws.globalFns V _ _ _ _
    P.U.toUnifPre).2
  have e : s'' = s' := by
    refine SecOps.sec_ext (sec_ext_val P.U.LG.isLB fun y J hJ => ?_)
    have hm : ∀ m : ℕ, 4 ≤ m → sval s'' (𝟙 _) y J ^ m = sval s' (𝟙 _) y J ^ m := fun m hm => by
      obtain ⟨τ, hτ⟩ := GlobalTheory.GenericGenerated.exists_secK_isUnit hLaws.ample V _ _ _ _ P.U.toUnifPre m hm _
        (endK (t.act.act a)) y J hJ
      obtain ⟨τ', hτ', hv⟩ := hpow m τ
      obtain ⟨T, hT, -⟩ := (P.U.expand m (by omega)).1 τ
      obtain ⟨T', hT', hTT⟩ := GlobalTheory.T.expansion_commutes_pullback_cmEndo_four_le hLaws V E H t P a N hN hN0 m hm τ T hT τ' hτ'
      have g := GlobalTheory.T.mixed_cross_identity_genericFibre hLaws V E H t P a N hN hN0 1 s F s'' F' hs hs'' hF' m τ T τ' T' hT hT' hTT m 1
        (by ring) y J hJ
      rw [pow_one, pow_one, hv y J hJ] at g
      refine hτ.mul_right_cancel (g.trans ?_)
      rw [hc y J hJ]
      ring
    exact eq_of_pow_four_five (hm 4 le_rfl) (hm 5 (by norm_num))
  exact ⟨F', e ▸ hs'', hF'⟩
end GlobalTheory.PullLevelOne
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.expansion_pullback_sourceLevelOne : Laws → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (H : Geo.Tor.Host E) (t : Geo.Tor.SAB H (Spec (CommRingCat.of V))) (P : Geo.Tor.PELUnif (maximalIdeal V) t) (a : NumberField.RingOfIntegers E) (N : ℕ), (letI := H.starRing; a * star a = (N : NumberField.RingOfIntegers E)) → 0 < N → letI := H.starRing;  ∀ (s : P.U.SecK 1) (F : Fam P.D.toPre (FractionRing V) 1), P.U.Expands 1 s F → ∀ s' : P.U.SecK (1 * N), IsPullByEnd P.U (t.act.act a) 1 N s s' → ∃ F' : Fam P.D.toPre (FractionRing V) (1 * N), P.U.Expands (1 * N) s' F' ∧ PullAl P.D (FractionRing V) P.oD a 1 N F F' := by
  first | exact @GlobalTheory.PullLevelOne.expands_pull_level_one | exact GlobalTheory.PullLevelOne.expands_pull_level_one | (intros; apply GlobalTheory.PullLevelOne.expands_pull_level_one <;> assumption)
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.PullExpField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FieldBaseChange
theorem main : Laws → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (H : Geo.Tor.Host E) (t : Geo.Tor.SAB H (Spec (CommRingCat.of V))) (P : Geo.Tor.PELUnif (maximalIdeal V) t) (a : NumberField.RingOfIntegers E) (N : ℕ), (letI := H.starRing; a * star a = (N : NumberField.RingOfIntegers E)) → 0 < N → letI := H.starRing;  ∀ k : ℕ, (k = 1 ∨ 4 ≤ k) → ∀ (u : LB.Gen (LB.LinComb P.U.LG.L (K := Fin 2) ![gK, endK (t.act.act a) ≫ gK] ![((k * N : ℕ) : ℤ), -(k : ℤ)])), u.IsGen → LB.Gen.Corr P.U.LG.L _ _ _ _ (LB.pullGen P.U.LG.L _ _ u unitK) (LB.pullGen P.U.LG.L _ _ (GeneratorPullback.powGen P.U.LG.L _ _ P.U.LG.rig (k * (N - 1))) (jK V)) → ∀ (F : Type) [Field F] [Algebra (FractionRing V) F] (σ' : P.U.SecGF F k) (s : Fam P.D.toPre F k), P.U.ExpandsG F k σ' s → ∀ σ'' : P.U.SecGF F (k * N), (∀ (y : (UnifPre.GF (G := t.G) F).left) (J), Geo.Tor.Good P.U.LG.L y J → Geo.Tor.sval σ'' (𝟙 _) y J = Geo.Tor.sval σ' ((TFK (R := V) F) ◁ (Over.pullback (jK V)).map (t.act.act a)).left y J * (Geo.Tor.val u (snd (TFK (R := V) F) ((Over.pullback (jK V)).obj t.G)).left y J).val) → ∃ s'' : Fam P.D.toPre F (k * N), PullAl P.D F P.oD a k N s s'' ∧ P.U.ExpandsG F (k * N) σ'' s'' := by
  intro hL V _ _ _ E _ _ _ H t P a N hN hN0 k hk u hu hc F _ _ σ' s hs σ'' hσ
  letI := H.starRing
  refine of_generic hL P.U P.oD a (t.act.act a) k N (by omega) ?_ u hu hc F σ' s hs σ'' hσ
  rcases hk with rfl | hk
  · exact GlobalTheory.T.expansion_pullback_sourceLevelOne hL V E H t P a N hN hN0
  · exact GlobalTheory.T.expansion_commutes_pullback_cmEndo_four_le hL V E H t P a N hN hN0 k hk
end GlobalTheory.PullExpField
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
namespace GlobalTheory.NormPullExp
theorem main : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : letI := io.toAlgebra; FrPt Xo c T.Fr) (I : IntData Xo c T io y) (P : PELUnif (maximalIdeal T.V) I.G) (F : Type) [Field F] [Algebra T.Fr F] (xF : Sp F ⟶ Xo.X), xF = spMap (algebraMap T.Fr F) ≫ (letI := io.toAlgebra; y.x) → ∀ (α : 𝓞 E) (N k q : ℕ) (e : k * N = q), α * star α = (N : 𝓞 E) → 0 < N → (k = 1 ∨ 4 ≤ k) → ∀ (σ : P.U.toUnifPre.SecGF F k) (s : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L (k : ℤ) (ptO Xo xF))) (θ : Fam P.D.toPre F k) (σ₁ : P.U.toUnifPre.SecGF F q) (s₁ : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L (q : ℤ) (ptO Xo xF))) (θα : Fam P.D.toPre F (k * N)), SecTieF I P F xF k σ s → P.U.toUnifPre.ExpandsG F k σ θ → IsNormPull Xo.univ.t.G Xo.univ.t.PP (Xo.univ.t.act.act α) (q : ℤ) (k : ℤ) s s₁ → SecTieF I P F xF q σ₁ s₁ → PullAl P.D F P.oD α k N θ θα → P.U.toUnifPre.ExpandsG F q σ₁ (PowGerm.famCast (Dp := P.D.toPre) (F := F) e θα) := by
  intro E _ _ _ H Dw l Xo c T io y I P F _ _ xF hx α N k q e hN hN0 hk σ s θ σ₁ s₁ θα ht hθ hn ht₁ hP
  letI := H.starRing
  letI := io.toAlgebra
  subst e
  obtain ⟨α₀, β, hα₀, hc, hβ, htw⟩ := hn
  have hL : Laws := GlobalTheory.firstFiveLaws.1
  have c₁ := I.m1.cart.1
  have c₂ := I.m2.cart.1
  obtain ⟨ψ, ψ₁, ψ₂⟩ : ∃ ψ : pullback I.G.G.hom (jK T.V) ⟶ I.t'.G.left, ψ ≫ I.m2.φ = gK ∧
      ψ ≫ I.t'.G.hom = pullback.snd I.G.G.hom (jK T.V) :=
    ⟨c₂.lift _ _ pullback.condition, c₂.lift_fst _ _ _, c₂.lift_snd _ _ _⟩
  have h0 : eSec I.t'.G ≫ (I.t'.act.act α).left = eSec I.t'.G := by
    unfold eSec
    rw [← Over.comp_left, (I.t'.act.hom α).one_hom]
  have g₁ : endK (I.G.act.act α) ≫ gK = gK ≫ (I.G.act.act α).left := pullback.lift_fst _ _ _
  have hg₁ : (ψ ≫ (I.t'.act.act α).left) ≫ I.m2.φ = endK (I.G.act.act α) ≫ gK := by
    rw [g₁, ← ψ₁, Category.assoc, Category.assoc]
    exact congrArg (ψ ≫ ·) (I.m2.act α)
  have ho : unitK ≫ ψ = eSec I.t'.G := by
    refine c₂.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (unitK ≫ ·) ψ₁).trans ((pullback.lift_fst _ _ _).trans ?_))
      rw [I.m2.cm.e_comm, I.m2.base]
    · refine (Category.assoc _ _ _).trans ((congrArg (unitK ≫ ·) ψ₂).trans ((pullback.lift_snd _ _ _).trans ?_))
      exact (Over.w η[I.t'.G]).symm
  obtain ⟨u, hu, hu₀, hu₁⟩ := exists_norm Xo.univ.t.PP P.U.LG I.t'.PP ((isGen_iff _).1 I.rig1.1)
    (pgen_cast P.bundle ((isGen_iff _).1 I.rig2.1)) I.m1.cm.e_comm I.m2.cm.e_comm
    ((maps_iff I.w1 _ _ _ _ _ _ _ (rigPull_le _ _ I.m1.cm.e_comm _) (fun _ => rfl)).1 I.rig1.2)
    (pmaps_cast P.bundle ((maps_iff I.w2 _ _ _ _ _ _ _ (rigPull_le _ _ I.m2.cm.e_comm _) (fun _ => rfl)).1 I.rig2.2))
    (I.t'.act.act α).left (Xo.univ.t.act.act α).left (I.m1.act α) h0 ψ gK (endK (I.G.act.act α) ≫ gK) ψ₁ hg₁
    unitK ho ((k * N : ℕ) : ℤ) (k : ℤ) α₀ hα₀ hc
  obtain ⟨s'', hs₁, hs₂⟩ := GlobalTheory.PullExpField.main hL T.V E H I.G P α N hN hN0 k hk u hu
    (corr_of_val P.U.LG.isLB fun z J hJ => by
      rw [val_pull hJ, val_pull hJ, hu₀ _ _ z J hJ, I.m2.base]
      refine Eq.trans ?_ (map_pow _ _ _).symm
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0.ne'
      rw [← zpow_natCast, show ((k * n.succ : ℕ) : ℤ) - k = ((k * (n.succ - 1) : ℕ) : ℤ) by
        rw [Nat.succ_sub_one]; push_cast; ring]
      rfl) F σ θ hθ σ₁ (fun z J₂ hJ₂ => by
      choose J₁ hJ₁ using fun χ : (UnifPre.GF (G := I.G.G) F).left ⟶ _ => exists_chart Xo.univ.t.PP.isLB (χ z)
      choose J' hJ' using fun χ : (UnifPre.GF (G := I.G.G) F).left ⟶ _ => exists_chart I.t'.PP.isLB (χ z)
      have u₁ := hu₁ _ (snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left z J₁ J₂ J' hJ₁ hJ₂ hJ'
      have r₂ : ((snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left ≫ ψ) ≫ I.m2.φ =
          UnifPre.gFK (G := I.G.G) F := (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ψ₁)
      have r₃ : (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left ≫ spMap (algebraMap T.Fr F) =
          ((snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left ≫ ψ) ≫ I.t'.G.hom :=
        ((Over.w (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G))).trans
          (Over.w (snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G))).symm).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ψ₂)).symm
      have b₁ : ((TFK (R := T.V) F) ◁ (Over.pullback (jK T.V)).map (I.G.act.act α)).left ≫
          (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left =
          (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left := by
        rw [← Over.comp_left, whiskerLeft_fst]
      have b₂ : ((TFK (R := T.V) F) ◁ (Over.pullback (jK T.V)).map (I.G.act.act α)).left ≫ UnifPre.gFK (G := I.G.G) F =
          (((snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left ≫ ψ) ≫ (I.t'.act.act α).left) ≫
            I.m2.φ := by
        rw [UnifPre.gFK, ← Category.assoc, ← Over.comp_left, whiskerLeft_snd, Over.comp_left, Category.assoc,
          Category.assoc _ ψ, Category.assoc _ _ I.m2.φ]
        exact congrArg (_ ≫ ·) hg₁.symm
      generalize (snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left ≫ ψ = r at u₁ r₂ r₃ b₂
      obtain ⟨zU, z₁, z₂⟩ : ∃ zU : (UnifPre.GF (G := I.G.G) F).left ⟶ (ptO Xo xF ⊗ Xo.univ.t.G).left,
          zU ≫ (fst (ptO Xo xF) Xo.univ.t.G).left =
            (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left ∧
          zU ≫ (snd (ptO Xo xF) Xo.univ.t.G).left = r ≫ I.m1.φ :=
        ⟨pullback.lift (f := xF) (g := Xo.univ.t.G.hom) _ _ (by
          rw [hx, ← Category.assoc, r₃, Category.assoc, Category.assoc, c₁.w]), pullback.lift_fst _ _ _,
          pullback.lift_snd _ _ _⟩
      have z₃ : zU ≫ (fst (ptO Xo xF) Xo.univ.t.G).left ≫ spMap (algebraMap T.Fr F) = r ≫ I.t'.G.hom := by
        rw [← Category.assoc, z₁, r₃]
      have d₁ : (lift (fst (ptO Xo xF) Xo.univ.t.G) (snd (ptO Xo xF) Xo.univ.t.G ≫ Xo.univ.t.act.act α)).left ≫
          (fst (ptO Xo xF) Xo.univ.t.G).left = (fst (ptO Xo xF) Xo.univ.t.G).left := by
        rw [← Over.comp_left, lift_fst]
      have d₂ : (zU ≫ (lift (fst (ptO Xo xF) Xo.univ.t.G) (snd (ptO Xo xF) Xo.univ.t.G ≫ Xo.univ.t.act.act α)).left) ≫
          (snd (ptO Xo xF) Xo.univ.t.G).left = (r ≫ (I.t'.act.act α).left) ≫ I.m1.φ := by
        rw [Category.assoc, ← Over.comp_left, lift_snd, Over.comp_left, ← Category.assoc, z₂, Category.assoc,
          Category.assoc]
        exact congrArg (r ≫ ·) (I.m1.act α).symm
      have t₁ := ht₁.2 _ r (𝟙 _) zU ((Category.id_comp _).trans r₂.symm) z₂ ((Category.id_comp _).trans z₁.symm) z₃
        z J₁ J₂ (J' r) hJ₁ hJ₂ (hJ' r)
      have t₂ := ht.2 _ (r ≫ (I.t'.act.act α).left) _ _ b₂ d₂ (by rw [b₁, Category.assoc, d₁, z₁])
        (by rw [Category.assoc, ← Category.assoc _ (fst (ptO Xo xF) Xo.univ.t.G).left, d₁, z₃, Category.assoc, Over.w])
        z J₁ J₂ (J' _) hJ₁ hJ₂ (hJ' _)
      have t₃ := twist_val htw zU z hJ₁
      rw [val_corr hJ₁ hβ zU, val_pull hJ₁, z₂] at t₃
      exact final_alg _ _ _ _ _ _ _ _ _ _ _ _ t₁ t₂ t₃ u₁)
  obtain ⟨π, -, hπ⟩ := GlobalTheory.PullLin.exists_pull_linearMap hL T.V P.D F (𝓞 E) P.oD H.w0 P.w0 α N k hN0 (by omega) hN
  rw [(hπ _ _).1 hP, ← (hπ _ _).1 hs₁]
  exact hs₂
end GlobalTheory.NormPullExp
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.normalisedPullback_section_expands_family : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : letI := io.toAlgebra; FrPt Xo c T.Fr) (I : IntData Xo c T io y) (P : PELUnif (maximalIdeal T.V) I.G) (F : Type) [Field F] [Algebra T.Fr F] (xF : Sp F ⟶ Xo.X), xF = spMap (algebraMap T.Fr F) ≫ (letI := io.toAlgebra; y.x) → ∀ (α : 𝓞 E) (N k q : ℕ) (e : k * N = q), α * star α = (N : 𝓞 E) → 0 < N → (k = 1 ∨ 4 ≤ k) → ∀ (σ : P.U.toUnifPre.SecGF F k) (s : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L (k : ℤ) (ptO Xo xF))) (θ : Fam P.D.toPre F k) (σ₁ : P.U.toUnifPre.SecGF F q) (s₁ : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L (q : ℤ) (ptO Xo xF))) (θα : Fam P.D.toPre F (k * N)), SecTieF I P F xF k σ s → P.U.toUnifPre.ExpandsG F k σ θ → IsNormPull Xo.univ.t.G Xo.univ.t.PP (Xo.univ.t.act.act α) (q : ℤ) (k : ℤ) s s₁ → SecTieF I P F xF q σ₁ s₁ → PullAl P.D F P.oD α k N θ θα → P.U.toUnifPre.ExpandsG F q σ₁ (PowGerm.famCast (Dp := P.D.toPre) (F := F) e θα) := by
  first | exact @GlobalTheory.NormPullExp.main | exact GlobalTheory.NormPullExp.main | (intros; apply GlobalTheory.NormPullExp.main <;> assumption)
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm
namespace GlobalTheory.NuPull
theorem nuGe_zero_of_pulls : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (I : IntData Xo c T io y.1) (P : PELUnif (maximalIdeal T.V) I.G), P.TorsionIso → ∀ (ϖ : T.V), Irreducible ϖ → ∀ (Q : P.D.toPre.X → ℤ), IsQ P.D.toPre ϖ Q → ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra T.Fr F] [Algebra T.V F] [IsScalarTower T.V T.Fr F] (v : AddValuation F (WithTop ℚ)), ValOver ϖ F v → ∀ (xF : Sp F ⟶ Xo.X) (h : ptO Xo xF ⟶ ptO Xo (xOf y)), h.left = spMap (algebraMap T.Fr F) → ∀ (k N k' : ℕ) (a : 𝓞 E) (hh : SecN Xo xF k) (hh' : SecN Xo xF k'), (k = 1 ∨ 4 ≤ k) → 0 < N → a * H.bar a = (N : 𝓞 E) → k' = k * N → Pulls Xo a hh hh' → (∀ σ s, SecTieF I P F xF k σ hh → P.U.toUnifPre.ExpandsG F k σ s → NuGe P.D Q F v k s 0) → (∀ σ s, SecTieF I P F xF k' σ hh' → P.U.toUnifPre.ExpandsG F k' σ s → NuGe P.D Q F v k' s 0) := by
  intro E _ _ _ H Dw l Xo c T io y I P hT ϖ hϖ Q hQ F _ _ _ _ _ v hv xF h hl k N k' a hh hh' hk hN ha e hP h0 σ' s' ht' hs'
  letI := H.starRing
  subst e
  have hL : Laws := GlobalTheory.firstFiveLaws.1
  have hk₁ : 1 ≤ k := by omega
  have ha' : a * star a = (N : 𝓞 E) := ha
  have hex := GlobalTheory.T.existsUnique_compatibleSection_expansion_integralFramedPoint E H Dw l Xo c T io y I P hT ϖ hϖ Q hQ F v hv xF h hl
  obtain ⟨⟨σ, hσ, -⟩, hu⟩ := hex k hk₁ hh
  obtain ⟨s, hs, -⟩ := hu σ hσ
  obtain ⟨uΨ, huΨ, -, -⟩ := P.w0
  have hLB : P.D.toPre.P.L.IsLB := P.D.toPre.P.isLB
  obtain ⟨s'', hs''⟩ := exists_pullAl P.D F hLB P.oD H.w0 uΨ huΨ a N ha' hN k s
    (pullSecs_fe' P.D F hL.globalFns hLB P.oD H.w0 P.w0 uΨ huΨ a N ha' hN k s)
  have hE := GlobalTheory.T.normalisedPullback_section_expands_family E H Dw l Xo c T io y.1 I P F xF hσ.1 a N k (k * N) rfl ha' hN hk σ hh s σ' hh' s''
    hσ hs hP ht' hs''
  obtain rfl : s' = s'' := ((hex (k * N) (Nat.mul_pos hk₁ hN) hh').2 σ' ht').unique hs' hE
  exact (GlobalTheory.twisting_statements_of_laws hL GlobalTheory.twistBaseChange).2.2 T.V ϖ hϖ P.D Q hQ F v hv (𝓞 E) P.oD H.w0 P.w0
    a N hN ha' (by rw [_root_.mul_comm]; exact ha') k hk₁ s s' hs'' 0 (h0 σ s hσ hs)
end GlobalTheory.NuPull
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (I : IntData Xo c T io y.1) (P : PELUnif (maximalIdeal T.V) I.G), P.TorsionIso → ∀ (ϖ : T.V), Irreducible ϖ → ∀ (Q : P.D.toPre.X → ℤ), IsQ P.D.toPre ϖ Q → ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra T.Fr F] [Algebra T.V F] [IsScalarTower T.V T.Fr F] (v : AddValuation F (WithTop ℚ)), ValOver ϖ F v → ∀ (xF : Sp F ⟶ Xo.X) (h : ptO Xo xF ⟶ ptO Xo (xOf y)), h.left = spMap (algebraMap T.Fr F) → ∀ (k N k' : ℕ) (a : 𝓞 E) (hh : SecN Xo xF k) (hh' : SecN Xo xF k'), (k = 1 ∨ 4 ≤ k) → 0 < N → a * H.bar a = (N : 𝓞 E) → k' = k * N → Pulls Xo a hh hh' → (∀ σ s, SecTieF I P F xF k σ hh → P.U.toUnifPre.ExpandsG F k σ s → NuGe P.D Q F v k s 0) → (∀ σ s, SecTieF I P F xF k' σ hh' → P.U.toUnifPre.ExpandsG F k' σ s → NuGe P.D Q F v k' s 0) := by
  first | exact @GlobalTheory.NuPull.nuGe_zero_of_pulls | exact GlobalTheory.NuPull.nuGe_zero_of_pulls | (intros; apply GlobalTheory.NuPull.nuGe_zero_of_pulls <;> assumption)
