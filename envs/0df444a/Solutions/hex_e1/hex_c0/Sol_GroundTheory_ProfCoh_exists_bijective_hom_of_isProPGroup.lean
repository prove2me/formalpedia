-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_bijective_hom_of_isProPGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:38:46.575838+00:00
-- url     : https://prove2.me/submissions/360c010b-a5a6-4414-b743-2b91e6bef92e

import Mathlib
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_d8.hex_ef.Def_GroundTheory_ProfiniteCohomology_OfNatRelIndexSupAntitone
import Definitions.hex_b0.hex_50.Def_GroundTheory_ProfiniteCohomology_IsProPGroupSubgroupIffIsPGroupMap
import Definitions.hex_99.hex_9b.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_NotDvdSuperIndexBotOfIsProPGroup
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_9e.hex_0b.Thm_GroundTheory_ProfCoh_Supernatural_exp_ofNat
import Theorems.hex_21.hex_5c.Thm_GroundTheory_ProfCoh_Supernatural_ofNat_one
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_8e.hex_6d.Thm_GroundTheory_ProfCoh_exists_finite_stable_submodule
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_f1.hex_10.Thm_GroundTheory_ProfCoh_isDiscreteRep_iff_forall_exists_openNormalSubgroup
import Theorems.hex_5f.hex_7c.Thm_GroundTheory_ProfCoh_isProPGroup_iff
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_3f.hex_e1.Thm_P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
import Theorems.hex_f0.hex_95.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.indSES_obj_g
attribute [local simp] GroundTheory.ProfCoh.Supernatural.exp_ofNat
attribute [local simp] GroundTheory.ProfCoh.Supernatural.ofNat_one
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
attribute [local instance 2000] Rep.hV2
omit [TotallyDisconnectedSpace G]
namespace GroundTheory.ProfCoh
theorem _root_.solution {p : ℕ} (hp : p.Prime) (hG : IsProPGroup p G)
    (A : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep A] (hsimple : IsSimpleOrder (Subrepresentation A.ρ))
    (hA : ∀ a : A, p • a = 0) :
    ∃ f : Rep.trivial (ULift.{u} ℤ) G (ULift.{u} (ZMod p)) ⟶ A, Function.Bijective f.hom := by
  have hpf : Fact p.Prime := ⟨hp⟩

  have hnt : Nontrivial A := by
    by_contra hc
    rw [not_nontrivial_iff_subsingleton] at hc
    exact hsimple.toNontrivial.exists_pair_ne.elim fun W₁ ⟨W₂, hW⟩ => hW
      (Subrepresentation.ext (by
        ext a
        rw [Subsingleton.elim a 0]
        exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩))

  have htop : ∀ W : Submodule (ULift.{u} ℤ) A, (∀ g, W ≤ W.comap (A.ρ g)) →
      ∀ w ∈ W, w ≠ 0 → ∀ a : A, a ∈ W := by
    intro W hW w hw hw0 a
    let W' : Subrepresentation A.ρ := ⟨W, fun g v hv => hW g hv⟩
    rcases hsimple.eq_bot_or_eq_top W' with h | h
    · exfalso
      have : w ∈ W'.toSubmodule := hw
      rw [h] at this
      exact hw0 ((Submodule.mem_bot _).1 this)
    · have : a ∈ (⊤ : Subrepresentation A.ρ).toSubmodule := Submodule.mem_top
      rw [← h] at this
      exact this

  obtain ⟨a₀, ha₀⟩ := exists_ne (0 : A)
  have hfin : Finite A := by
    obtain ⟨W, hW, hWfin, haW⟩ := exists_finite_stable_submodule A hp.pos
      (fun a => ⟨1, by rw [pow_one]; exact hA a⟩) a₀
    have hall := htop W hW a₀ haW ha₀
    exact Finite.of_injective (fun x : A => (⟨x, hall x⟩ : W)) fun x y h => congrArg Subtype.val h

  have hdisc := (isDiscreteRep_iff_forall_exists_openNormalSubgroup A).1 inferInstance
  choose U hU using hdisc
  obtain ⟨V, hV⟩ := OpenNormalSubgroup.exists_le_of_finite U
  have hVfix : ∀ g ∈ (V : Subgroup G), ∀ a : A, A.ρ g a = a := by
    intro g hg a
    have := (Representation.mem_invariants _ _).1 (hU a) ⟨g, hV a hg⟩
    exact this

  let H := (Representation.asGroupHom A.ρ).range
  have hH : IsPGroup p H := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨k, hk⟩ := isProPGroup_iff.1 hG V g
    refine ⟨k, Subtype.ext (Units.ext (LinearMap.ext fun a => ?_))⟩
    simp only [SubmonoidClass.coe_pow, Subgroup.coe_one, Units.val_one, Module.End.one_apply]
    rw [← map_pow, Representation.asGroupHom_apply, hVfix _ hk]

  have hcard : p ∣ Nat.card A := by
    have hPA : IsPGroup p (Multiplicative A) := fun x =>
      ⟨1, by rw [pow_one]; exact hA (Multiplicative.toAdd x)⟩
    have : Nontrivial (Multiplicative A) := hnt
    obtain ⟨m, hm, hcm⟩ := hPA.nontrivial_iff_card.1 this
    rw [show Nat.card A = Nat.card (Multiplicative A) from rfl, hcm]
    exact dvd_pow_self p hm.ne'
  have h0 : (0 : A) ∈ MulAction.fixedPoints H A := fun h => by
    show (h : (A →ₗ[ULift.{u} ℤ] A)ˣ) • (0 : A) = 0
    exact smul_zero _
  obtain ⟨b, hb, hb0⟩ := hH.exists_fixed_point_of_prime_dvd_card_of_fixed_point A hcard h0
  have hbfix : ∀ g : G, A.ρ g b = b := fun g => hb ⟨_, g, rfl⟩

  have htriv : ∀ (g : G) (a : A), A.ρ g a = a := by
    intro g a
    have hinv := htop A.ρ.invariants (fun g v hv h => by
      rw [hv g]
      exact hv h) b ((Representation.mem_invariants _ _).2 hbfix) hb0.symm a
    exact (Representation.mem_invariants _ _).1 hinv g

  have hspan : ∀ a : A, a ∈ AddSubgroup.zmultiples b := by
    intro a
    let W : Submodule (ULift.{u} ℤ) A :=
      { AddSubgroup.zmultiples b with
        smul_mem' := fun r x hx => by
          rw [show r = ((r.down : ℤ) : ULift.{u} ℤ) by ext; simp, Int.cast_smul_eq_zsmul]
          exact zsmul_mem (show x ∈ AddSubgroup.zmultiples b from hx) r.down }
    exact htop W (fun g x hx => by
      rw [Submodule.mem_comap, htriv]
      exact hx) b (AddSubgroup.mem_zmultiples b) hb0.symm a
  have horder : addOrderOf b = p := addOrderOf_eq_prime (hA b) hb0.symm
  have hcardA : Nat.card A = p := by
    rw [← horder, ← Nat.card_zmultiples]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv hspan).symm
  let e : ZMod p ≃+ A := zmodAddEquivOfGenerator hspan hcardA
  let F : ULift.{u} (ZMod p) →ₗ[ULift.{u} ℤ] A :=
    { toFun := fun x => e x.down
      map_add' := fun x y => map_add e x.down y.down
      map_smul' := fun r x => by
        obtain ⟨r⟩ := r
        obtain ⟨x⟩ := x
        rw [RingHom.id_apply]
        conv_rhs => rw [show (⟨r⟩ : ULift.{u} ℤ) = ((r : ℤ) : ULift.{u} ℤ) by ext; simp,
          Int.cast_smul_eq_zsmul]
        rw [← map_zsmul]
        rfl }
  refine ⟨Rep.ofHom ⟨F, fun g => LinearMap.ext fun x => (htriv g (F x)).symm⟩, ?_⟩
  exact ⟨fun x y hxy => ULift.ext _ _ (e.injective hxy),
    fun a => ⟨⟨e.symm a⟩, e.apply_symm_apply a⟩⟩
end GroundTheory.ProfCoh
