-- Prove2me | solution 1 for GlobalTheory.PolExtend.existsUnique_rel_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:32:30.756795+00:00
-- url     : https://prove2.me/submissions/10861ed6-c110-4914-a8bc-1e2e61047a56

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Definitions.hex_2c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickenings
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOpenNonzeroLocusOfUniversallyClosed
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_dd.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldIntegralClosurePadicInt
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolAVIsoExtendsOfIsIntegrallyClosed
import Theorems.hex_04.hex_2f.Thm_GlobalTheory_PolExtend_extAt_of_rel
import Theorems.hex_84.hex_bb.Thm_GlobalTheory_Algebraise_exists_down
import Theorems.hex_f2.hex_70.Thm_GlobalTheory_Algebraise_fin_one_const
import Theorems.hex_c0.hex_c9.Thm_GlobalTheory_Algebraise_mem_wc
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_72.hex_42.Thm_GlobalTheory_GenericExtend_coheight_apply_le_one
import Theorems.hex_10.hex_47.Thm_GlobalTheory_GenericExtend_exists_app_eq
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_GenericExtend_exists_specializes_mem_range
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_a8.hex_3d.Thm_GlobalTheory_SectionRingIso_mem_ch
import Theorems.hex_5a.hex_ab.Thm_GlobalTheory_isNormalScheme_of_smooth
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_3f.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_down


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
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.PolExtend
open GlobalTheory.Algebraise GlobalTheory.SectionRingIso GlobalTheory.GenericExtend TopologicalSpace
namespace GlobalTheory.PolExtend
theorem _root_.solution {S U P X : Scheme.{0}} [IsLocallyNoetherian S] [GlobalTheory.IsNormalScheme S] (j : U ⟶ S)
    [IsPreimmersion j] [Flat j] [IsDominant j] [QuasiCompact j] (p : P ⟶ S) [Smooth p] [GeometricallyIntegral p]
    {e : S ⟶ P} (he : e ≫ p = 𝟙 S) {L : LB X} {L' : LB P} (hL : L.IsLB) (hL' : L'.IsLB)
    {g : pullback p j ⟶ X} (v : LB.Iso (L'.pull (pullback.fst p j)) (L.pull g)) (hv : v.IsGen) {e₀ : S ⟶ X}
    {eU : U ⟶ pullback p j} (w : eU ≫ pullback.fst p j = j ≫ e) {j₀ : L.ι} {j₀' : L'.ι}
    (h₀ : ∀ s, e₀ s ∈ L.U j₀) (h₀' : ∀ s, e s ∈ L'.U j₀')
    (hn : ∀ (T : Scheme.{0}) (κ : T ⟶ U) (z : T), gw v (κ ≫ eU) z j₀ (fun _ => j₀') = 1)
    (hG : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (l : Sp V ⟶ S)
      (κ : Sp (FractionRing V) ⟶ U), κ ≫ j = jK V ≫ l → ∃ G : pullback p l ⟶ X,
        (∀ ψ : pullback (pullback.snd p l) (jK V) ⟶ pullback p j,
          ψ ≫ pullback.fst p j = pullback.fst _ _ ≫ pullback.fst p l → ψ ≫ g = pullback.fst _ _ ≫ G) ∧
        ∀ eV : Sp V ⟶ pullback p l, eV ≫ pullback.fst p l = l ≫ e → eV ≫ pullback.snd p l = 𝟙 _ →
          eV ≫ G = l ≫ e₀)
    {n : ℕ} (b : H0 L n) :
    ∃! a : H0 L' n, Rel (T := fun _ => pullback p j) (fun _ => g) (fun _ => pullback.fst p j) (fun _ => v) a b := by
  have := isNormalScheme_of_smooth p
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have := IsSchemeTheoreticallyDominant.of_isDominant j
  have hJ := (pullback.fst p j).app_injective
  let J := pullback.fst p j
  obtain ⟨s, hs⟩ := Algebraise.exists_down hL hL' g J v hv b
  have hle : ∀ a, J ⁻¹ᵁ L'.U a ≤ LB.wchart L' (fun _ : Fin 1 => J) (fun _ => a) := fun a x hx => mem_wc.2 hx
  choose σ hσ using fun a => exists_app_eq J hJ (L'.U a) (resG _ (hle a) (s.f fun _ => a)) fun y ha h1 hy => by
    refine extAt_of_rel j p he hL hL' v hv w h₀ h₀' hn hG b a _ (fun T r z i hi hi' => ?_) y
      (le_antisymm (coheight_apply_le_one p h1) (ENat.one_le_iff_ne_zero.2 fun h0 => hy ?_)) ha
    · exact (hs T r z i a hi hi').trans (congrArg _ (gs_res r z (hle a) hi' _).symm)
    · rw [Scheme.Pullback.range_fst]
      obtain ⟨ξ, hξ, hξy⟩ := exists_specializes_mem_range j (p y)
      exact (Flat.generalizingMap j).stableUnderGeneralization_range
        (show p y ⤳ ξ from Order.coheight_eq_zero.1 h0 hξy) hξ
  have inj : ∀ (W : P.Opens) (x x' : Γ(P, W)), (∀ q, J q ∈ W → gs (𝟙 _ ≫ J) q W x = gs (𝟙 _ ≫ J) q W x') → x = x' :=
    fun W x x' h => hJ W (fn_ext fun q hq =>
      (gs_pull (𝟙 _) J q W hq x).trans ((h q hq).trans (gs_pull (𝟙 _) J q W hq x').symm))
  have le : ∀ i : Fin 1 → L'.ι, ch L' i ≤ L'.U (i 0) := fun i y hy => mem_ch.1 hy
  have hv₀ : ∀ (T : Scheme.{0}) (r : T ⟶ pullback p j) (z : T) (i : Fin 1 → L'.ι), J (r z) ∈ L'.U (i 0) →
      gs (r ≫ J) z (ch L' i) (resG _ (le i) (σ (i 0))) =
        gs r z (LB.wchart L' (fun _ : Fin 1 => J) fun _ => i 0) (s.f fun _ => i 0) := fun T r z i hi => by
    refine (gs_res (r ≫ J) z (le i) (mem_ch.2 hi) _).trans ((gs_pull r J z _ hi _).symm.trans ?_)
    rw [hσ]
    exact gs_res r z (hle _) hi _
  let a : H0 L' n := ⟨fun i => resG _ (le i) (σ (i 0)), fun i i' => inj _ _ _ fun q hq => by
    have hi := mem_ch.1 hq.1
    have hi' := mem_ch.1 hq.2
    refine (gs_res (𝟙 _ ≫ J) q inf_le_left hq _).trans ((hv₀ _ (𝟙 _) q i hi).trans
      ((sec_trans s (𝟙 _) q (j := fun _ => i 0) (j' := fun _ => i' 0) (mem_wc.2 hi) (mem_wc.2 hi')).trans (Eq.trans ?_ (gs_mul (𝟙 _ ≫ J) q _ hq _ _).symm)))
    refine congrArg₂ (· * ·) ?_ ((gs_res (𝟙 _ ≫ J) q inf_le_right hq _).trans (hv₀ _ (𝟙 _) q i' hi')).symm
    refine Eq.trans ?_ ((gs_unit (𝟙 _ ≫ J) q _ hq _).trans
      (congrArg Units.val (gm_linComb L' _ _ (𝟙 _ ≫ J) q i i' hq.1 hq.2))).symm
    rw [trF, Fin.prod_univ_one, Fin.prod_univ_one, Category.comp_id]⟩
  have ha : Rel (T := fun _ => pullback p j) (fun _ => g) (fun _ => J) (fun _ => v) a b :=
    fun _ T r z i i' hi hi' => (hs T r z i i' hi hi').trans (congrArg _ (hv₀ T r z (fun _ => i') hi').symm)
  refine ⟨a, ha, fun a' ha' => ?_⟩
  have : a'.f = a.f := funext fun i => by
    obtain ⟨i', rfl⟩ : ∃ i', i = fun _ => i' := ⟨_, fin_one_const i⟩
    refine inj _ _ _ fun q hq => ?_
    obtain ⟨i, hi⟩ := exists_chart hL (g q)
    exact ((Units.isUnit _).pow n).mul_left_cancel
      ((ha' 0 _ (𝟙 _) q i i' hi (mem_ch.1 hq)).symm.trans (ha 0 _ (𝟙 _) q i i' hi (mem_ch.1 hq)))
  cases a'
  exact LB.Sec.mk.injEq _ _ _ _ ▸ this
end GlobalTheory.PolExtend
