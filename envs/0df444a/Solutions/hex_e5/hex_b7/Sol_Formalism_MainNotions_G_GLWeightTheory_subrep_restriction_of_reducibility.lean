-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.subrep_restriction_of_reducibility
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:46:25.659723+00:00
-- url     : https://prove2.me/submissions/c6499afa-e775-4f96-9ced-63f3ab88dff3

import Definitions.hex_ad.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightComponentsMemInvariant
import Definitions.hex_20.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HighestWeightDominantHolds
import Definitions.hex_e7.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExistsHighestWeightVectorFindim
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_53.hex_d3.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_weightSpace_iff_diagonal_rep
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
noncomputable section
open Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
private theorem restrictStableOperators_apply_coe {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V)
    (W : Submodule K V) (h : ∀ a b, ∀ x ∈ W, E a b x ∈ W) (a b : Fin n) (x : W) :
    ((restrictStableOperators E W h a b x : W) : V) = E a b x := rfl
private theorem mem_weightSp_restrict_iff {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V)
    (W : Submodule K V) (h : ∀ a b, ∀ x ∈ W, E a b x ∈ W) (mu : Fin n → ℤ) (x : W) :
    x ∈ weightSp (restrictStableOperators E W h) mu ↔ (x : V) ∈ weightSp E mu := by
  rw [mem_weightSpace_iff_diagonal_rep, mem_weightSpace_iff_diagonal_rep]
  refine forall_congr' fun a => ?_
  rw [Subtype.ext_iff]
  exact Iff.rfl
private theorem weight_components_mem_of_sum_mem {n : ℕ} {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (E : GLOps n K V) (p : Submodule K V) (hp : ∀ a, ∀ x ∈ p, E a a x ∈ p) :
    ∀ (k : ℕ) (f : (Fin n → ℤ) →₀ V), f.support.card ≤ k → (∀ mu, f mu ∈ weightSp E mu) →
      (f.sum fun _ v => v) ∈ p → ∀ mu, f mu ∈ p := by
  classical
  intro k
  induction k with
  | zero =>
    intro f hk _ _ mu
    have : f = 0 := Finsupp.card_support_eq_zero.1 (Nat.le_zero.1 hk)
    simp [this]
  | succ k ih =>
    intro f hk hw hs mu
    by_cases hmu : f mu = 0
    · rw [hmu]; exact p.zero_mem
    by_cases hone : f.support ⊆ {mu}
    · have hsum : (f.sum fun _ v => v) = f mu := by
        rw [Finsupp.sum, Finset.sum_subset hone (fun x _ hx => by simpa using hx), Finset.sum_singleton]
      rw [← hsum]; exact hs
    obtain ⟨nu, hnu, hne⟩ : ∃ nu ∈ f.support, nu ≠ mu := by
      by_contra hc
      push_neg at hc
      exact hone fun x hx => Finset.mem_singleton.2 (hc x hx)
    obtain ⟨a, ha⟩ : ∃ a, mu a ≠ nu a := by
      by_contra hc
      push_neg at hc
      exact hne (funext fun a => (hc a).symm)
    let g : (Fin n → ℤ) →₀ V := Finsupp.onFinset f.support
      (fun mu' => (((mu' a : ℤ) : K) - ((nu a : ℤ) : K)) • f mu')
      (fun mu' hh => by
        rw [Finsupp.mem_support_iff]
        intro h0; apply hh; rw [h0, smul_zero])
    have hg : ∀ mu', g mu' = (((mu' a : ℤ) : K) - ((nu a : ℤ) : K)) • f mu' := fun mu' => Finsupp.onFinset_apply
    have hgs : g.support ⊆ f.support.erase nu := by
      intro x hx
      rw [Finsupp.mem_support_iff, hg] at hx
      refine Finset.mem_erase.2 ⟨fun hxn => hx (by rw [hxn, sub_self, zero_smul]), ?_⟩
      rw [Finsupp.mem_support_iff]
      intro h0; apply hx; rw [h0, smul_zero]
    have hcard : g.support.card ≤ k := by
      have := Finset.card_le_card hgs
      rw [Finset.card_erase_of_mem hnu] at this
      omega
    have hgw : ∀ mu', g mu' ∈ weightSp E mu' := fun mu' => by
      rw [hg]; exact Submodule.smul_mem _ _ (hw mu')
    have hgsum : (g.sum fun _ v => v) =
        (E a a - ((nu a : ℤ) : K) • (1 : Module.End K V)) (f.sum fun _ v => v) := by
      rw [Finsupp.onFinset_sum _ (fun _ => rfl), Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun mu' _ => ?_
      have := (mem_weightSpace_iff_diagonal_rep E mu' (f mu')).1 (hw mu') a
      rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, this, sub_smul]
    have hgp : (g.sum fun _ v => v) ∈ p := by
      rw [hgsum, LinearMap.sub_apply]
      refine p.sub_mem (hp a _ hs) ?_
      rw [LinearMap.smul_apply, Module.End.one_apply]
      exact p.smul_mem _ hs
    have h1 := ih g hcard hgw hgp mu
    rw [hg] at h1
    have hc : (((mu a : ℤ) : K) - ((nu a : ℤ) : K)) ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast ha
    have := p.smul_mem (((mu a : ℤ) : K) - ((nu a : ℤ) : K))⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
private theorem iSup_weightSp_restrictStableOperators_eq_univ {n : ℕ} {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (E : GLOps n K V) (hE : IsGLRep E) (W : Submodule K V) (h : ∀ a b, ∀ x ∈ W, E a b x ∈ W) :
    (⨆ mu : Fin n → ℤ, weightSp (restrictStableOperators E W h) mu) = ⊤ := by
  classical
  rw [eq_top_iff]
  rintro x -
  have hx : (x : V) ∈ ⨆ mu : Fin n → ℤ, weightSp E mu := by rw [hE.2.2]; trivial
  obtain ⟨f, hf, hfx⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hx
  have hmem : ∀ mu, f mu ∈ W :=
    weight_components_mem_of_sum_mem E W (fun a => h a a) _ f le_rfl hf (by rw [hfx]; exact x.2)
  have hx' : x = ∑ mu ∈ f.support, (⟨f mu, hmem mu⟩ : W) := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_mk]
    rw [← hfx, Finsupp.sum]
  rw [hx']
  exact Submodule.sum_mem _ fun mu _ => Submodule.mem_iSup_of_mem mu ((mem_weightSp_restrict_iff E W h mu _).2 (hf mu))
private theorem restrictStableOperators_locallyFinite {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (E : GLOps n K V) (hE : IsGLRep E) (W : Submodule K V) (h : ∀ a b, ∀ x ∈ W, E a b x ∈ W) :
    ∀ x : W, ∃ U : Submodule K W, FiniteDimensional K U ∧ x ∈ U ∧
      ∀ a b, ∀ y ∈ U, restrictStableOperators E W h a b y ∈ U := by
  intro x
  obtain ⟨U, hU, hxU, hUs⟩ := hE.2.1 x
  haveI := hU
  refine ⟨U.comap W.subtype, ?_, hxU, fun a b y hy => hUs a b _ hy⟩
  let j : U.comap W.subtype →ₗ[K] U :=
    { toFun := fun y => ⟨((y : W) : V), y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective j (fun y z hyz => by
    apply Subtype.ext; apply Subtype.ext
    simpa [j] using congrArg Subtype.val hyz)
private theorem restrictStableOperators_commutator {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (E : GLOps n K V) (hE : IsGLRep E) (W : Submodule K V) (h : ∀ a b, ∀ x ∈ W, E a b x ∈ W) :
    ∀ a b c d, restrictStableOperators E W h a b * restrictStableOperators E W h c d - restrictStableOperators E W h c d * restrictStableOperators E W h a b =
      (if b = c then restrictStableOperators E W h a d else 0) - (if d = a then restrictStableOperators E W h c b else 0) := by
  intro a b c d
  ext x
  have := LinearMap.congr_fun (hE.1 a b c d) (x : V)
  split_ifs at this ⊢ <;> simpa [restrictStableOperators_apply_coe] using this
private theorem isGLRep_restrictStableOperators {n : ℕ} {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (E : GLOps n K V) (hE : IsGLRep E) (W : Submodule K V) (h : ∀ a b, ∀ x ∈ W, E a b x ∈ W) :
    IsGLRep (restrictStableOperators E W h) :=
  ⟨restrictStableOperators_commutator E hE W h, restrictStableOperators_locallyFinite E hE W h, iSup_weightSp_restrictStableOperators_eq_univ E hE W h⟩
private theorem exists_Umon_of_mem_Umon_restrict {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (E : GLOps n K V) (W : Submodule K V) (h : ∀ a b, ∀ x ∈ W, E a b x ∈ W)
    (u : Module.End K W) (hu : u ∈ Umon (restrictStableOperators E W h)) :
    ∃ u' ∈ Umon E, ∀ y : W, ((u y : W) : V) = u' y := by
  unfold Umon at hu
  induction hu using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hx
    exact ⟨E a b, Submonoid.subset_closure ⟨(a, b), rfl⟩, fun y => rfl⟩
  | one => exact ⟨1, (Umon E).one_mem, fun y => rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨x', hx', hx''⟩ := hx
    obtain ⟨y', hy', hy''⟩ := hy
    refine ⟨x' * y', (Umon E).mul_mem hx' hy', fun z => ?_⟩
    show ((x (y z) : W) : V) = x' (y' z)
    rw [hx'', hy'']
private theorem coe_mem_isoSub_of_mem_isoSub_restrict {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (E : GLOps n K V) (W : Submodule K V) (h : ∀ a b, ∀ x ∈ W, E a b x ∈ W)
    (mu : Fin n → ℤ) (x : W) (hx : x ∈ isoSub (restrictStableOperators E W h) mu) : (x : V) ∈ isoSub E mu := by
  unfold isoSub at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hy
    obtain ⟨u', hu', hu''⟩ := exists_Umon_of_mem_Umon_restrict E W h u hu
    apply Submodule.subset_span
    refine ⟨u', hu', (v : V), ⟨fun h0 => hv.1 (by ext; simpa using h0), (mem_weightSp_restrict_iff E W h mu v).1 hv.2.1,
      fun a b hab => ?_⟩, hu'' v⟩
    have := congrArg Subtype.val (hv.2.2 a b hab)
    simpa [restrictStableOperators_apply_coe] using this
  | zero => simp
  | add x y _ _ hx hy => rw [Submodule.coe_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [Submodule.coe_smul]; exact Submodule.smul_mem _ c hx
private theorem restrictStableOperators_pow_apply_coe {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (E : GLOps n K V) (W : Submodule K V) (h : ∀ a b, ∀ x ∈ W, E a b x ∈ W) (a b : Fin n) (k : ℕ) (x : W) :
    ((((restrictStableOperators E W h a b) ^ k) x : W) : V) = ((E a b) ^ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ih _
private theorem restrictStableOperators_list_prod_sub_apply_coe {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (E : GLOps n K V) (W : Submodule K V) (h : ∀ a b, ∀ x ∈ W, E a b x ∈ W) (a : Fin n) (l : List ℕ) (x : W) :
    ((((l.map fun j : ℕ => restrictStableOperators E W h a a - (j : K) • (1 : Module.End K W)).prod) x : W) : V) =
      ((l.map fun j : ℕ => E a a - (j : K) • (1 : Module.End K V)).prod) x := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    show ((((restrictStableOperators E W h a a - (j : K) • (1 : Module.End K W))
        (((l.map fun j : ℕ => restrictStableOperators E W h a a - (j : K) • (1 : Module.End K W)).prod) x)) : W) : V) =
      (E a a - (j : K) • (1 : Module.End K V)) (((l.map fun j : ℕ => E a a - (j : K) • (1 : Module.End K V)).prod) x)
    rw [← ih]
    simp [restrictStableOperators_apply_coe]
end Formalism.MainNotions.G.GLWeightTheory
end
end

set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (hCR : CompleteReducibilityIsotypic) : SubrepRestrictionRep := by
  intro K V _ _ _ _ n E hE W h
  have hrep := isGLRep_restrictStableOperators E hE W h
  have hcr : (⨆ mu : Fin n → ℤ, isoSub (restrictStableOperators E W h) mu) = ⊤ := hCR K W n (restrictStableOperators E W h) hrep
  have hstab : ∀ lam (e : Module.End K V), IsIsoProj E lam e → ∀ x ∈ W, e x ∈ W := by
    intro lam e he x hx
    have hx' : (⟨x, hx⟩ : W) ∈ ⨆ mu : Fin n → ℤ, isoSub (restrictStableOperators E W h) mu := by rw [hcr]; trivial
    have key : (⨆ mu : Fin n → ℤ, isoSub (restrictStableOperators E W h) mu) ≤ (W.comap e).comap W.subtype := by
      refine iSup_le fun mu y hy => ?_
      rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.subtype_apply]
      by_cases hm : mu = lam
      · subst hm
        rw [he.1 _ (coe_mem_isoSub_of_mem_isoSub_restrict E W h _ y hy)]
        exact y.2
      · rw [he.2 mu hm _ (coe_mem_isoSub_of_mem_isoSub_restrict E W h _ y hy)]
        exact W.zero_mem
    exact key hx'
  refine ⟨hrep, fun mu x => mem_weightSp_restrict_iff E W h mu x, ?_, ?_, ?_, ?_⟩
  · intro a b k x
    unfold divPowE
    rw [LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_smul, restrictStableOperators_pow_apply_coe]
  · intro a k x
    unfold binomE
    rw [LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_smul, restrictStableOperators_list_prod_sub_apply_coe]
  · intro lam e he
    refine ⟨e.restrict (hstab lam e he), ⟨fun x hx => ?_, fun mu hm x hx => ?_⟩, fun x => rfl⟩
    · apply Subtype.ext
      show e (x : V) = x
      exact he.1 _ (coe_mem_isoSub_of_mem_isoSub_restrict E W h _ x hx)
    · apply Subtype.ext
      show e (x : V) = 0
      exact he.2 mu hm _ (coe_mem_isoSub_of_mem_isoSub_restrict E W h _ x hx)
  · intro lam e he hno x hx
    have hx' : (⟨x, hx⟩ : W) ∈ ⨆ mu : Fin n → ℤ, isoSub (restrictStableOperators E W h) mu := by rw [hcr]; trivial
    have key : (⨆ mu : Fin n → ℤ, isoSub (restrictStableOperators E W h) mu) ≤ (LinearMap.ker e).comap W.subtype := by
      refine iSup_le fun mu y hy => ?_
      rw [Submodule.mem_comap, LinearMap.mem_ker, Submodule.subtype_apply]
      by_cases hm : mu = lam
      · subst hm
        have hbot : isoSub (restrictStableOperators E W h) mu = ⊥ := by
          unfold isoSub
          rw [Submodule.span_eq_bot]
          rintro _ ⟨u, _, v, hv, rfl⟩
          exact absurd ⟨v, hv⟩ hno
        rw [hbot, Submodule.mem_bot] at hy
        rw [hy]
        simp
      · exact he.2 mu hm _ (coe_mem_isoSub_of_mem_isoSub_restrict E W h _ y hy)
    exact key hx'
end Formalism.MainNotions.G.GLWeightTheory
