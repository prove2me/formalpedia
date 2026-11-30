-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_proof_aaa8d41dae4a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:45:34.498243+00:00
-- url     : https://prove2.me/submissions/e678de3b-6020-44f6-a3d0-a799e5e7f9cc

import Mathlib
import Definitions.hex_a3.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSeparatedSmallCount
import Definitions.hex_fb.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionLatticeFinite
import Definitions.hex_a8.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalRep
import Definitions.hex_6e.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPacking
import Definitions.hex_c2.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSeparatedSmallCount
import Theorems.hex_59.hex_24.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_sectionValue_add_8a0856f783ca
import Theorems.hex_7b.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_norm_sectionValue_le_of_isSmallH_00bef1143903
import Theorems.hex_76.hex_df.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_isBoundedH_of_sectionValue_00560f6d51ea
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_2a.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_proof_3326d405f9e2
import Theorems.hex_b1.hex_48.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Packing_proof_7ec495e0512a
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped ENNReal
noncomputable section
open SeparatedSmallCount
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace SeparatedSmallCount
theorem _root_.solution (hfin : SectionLatticeFinite.Statement) : SeparatedSmallCount.Statement := by
  classical
  intro K _ ι _ Ω _ y D A τ b hV _hB hb hsep
  have hy : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0 := by
    intro k
    obtain ⟨i, hi⟩ := hV.2.1.2.2 k
    refine ⟨i, fun h0 => hi ?_⟩
    show (X ⟨k, i⟩ : MRing ι) ∈ RingHom.ker (mConeMap y)
    rw [RingHom.mem_ker]
    simp [mConeMap, h0]
  have hLfin : Module.Finite ℤ (chartLat y A.a τ) :=
    Module.Finite.iff_addGroup_fg.2 ((AddGroup.fg_iff_addSubgroup_fg _).2 (hfin K ι Ω y A.a τ hy))
  have hl3 : 0 ≤ b + Real.log 3 := add_nonneg hb (Real.log_nonneg (by norm_num))
  by_cases hS : {s : chartLat y A.a τ | IsSmallH (mCoordIdeal y) y A τ (s : Ω)}.Finite
  swap
  · have : Infinite {s : chartLat y A.a τ // IsSmallH (mCoordIdeal y) y A τ (s : Ω)} :=
      Set.infinite_coe_iff.2 hS
    unfold smallSectionCount
    rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hl3
  have hpos : ∀ z : mcPts (mCoordIdeal y), 0 < A.h z := fun z => A.pos _ z.2.1

  let ψ : chartLat y A.a τ →+ (mcPts (mCoordIdeal y) → ℂ) :=
    AddMonoidHom.mk' (fun s z => sectionValue y A.a τ (s : Ω) z / ((A.h z : ℂ) ^ τ)) (by
      intro s t
      funext z
      simp only [AddSubgroup.coe_add, Pi.add_apply]
      rw [sectionValue_add s.2 t.2 z.2, add_div])
  have hψ : ∀ s z, ‖ψ s z‖ = ‖sectionValue y A.a τ (s : Ω) z‖ / A.h z ^ τ := fun s z => by
    simp [ψ, norm_pow, abs_of_pos (hpos z)]
  have hsmallψ : ∀ s : chartLat y A.a τ, IsSmallH (mCoordIdeal y) y A τ (s : Ω) → ∀ z, ‖ψ s z‖ ≤ 1 := by
    intro s hs z
    rw [hψ, div_le_one (pow_pos (hpos z) τ)]
    exact norm_sectionValue_le_of_isSmallH s.2 z.2 hs

  let W : AddSubgroup (chartLat y A.a τ) :=
    { carrier := {s | Memℓp (ψ s) ∞}
      zero_mem' := by
        show Memℓp (ψ 0) ∞
        rw [map_zero]
        exact zero_memℓp
      add_mem' := fun {s t} hs ht => by
        show Memℓp (ψ (s + t)) ∞
        rw [map_add]
        exact Memℓp.add hs ht
      neg_mem' := fun {s} hs => by
        show Memℓp (ψ (-s)) ∞
        rw [map_neg]
        exact Memℓp.neg hs }
  have hmemW : ∀ s : chartLat y A.a τ, IsSmallH (mCoordIdeal y) y A τ (s : Ω) → s ∈ W := fun s hs =>
    memℓp_infty_iff.2 ⟨1, by rintro _ ⟨z, rfl⟩; exact hsmallψ s hs z⟩
  let φ : W →+ lp (fun _ : mcPts (mCoordIdeal y) => ℂ) ∞ :=
    AddMonoidHom.mk' (fun w => ⟨ψ w, w.2⟩) (fun v w => lp.ext (by
      show ψ ((v + w : W) : chartLat y A.a τ) = ψ v + ψ w
      rw [AddSubgroup.coe_add, map_add]))
  let F : chartLat y A.a τ → lp (fun _ : mcPts (mCoordIdeal y) => ℂ) ∞ := fun s =>
    if h : s ∈ W then φ ⟨s, h⟩ else 0
  have hF : ∀ s (h : s ∈ W), F s = φ ⟨s, h⟩ := fun s h => dif_pos h
  have hFz : ∀ s (h : s ∈ W) z, F s z = ψ s z := fun s h z => by rw [hF s h]; rfl
  have hnormF : ∀ s : chartLat y A.a τ, IsSmallH (mCoordIdeal y) y A τ (s : Ω) → ‖F s‖ ≤ 1 := by
    intro s hs
    refine lp.norm_le_of_forall_le zero_le_one fun z => ?_
    rw [hFz s (hmemW s hs)]
    exact hsmallψ s hs z
  have hdist : ∀ s t : chartLat y A.a τ, IsSmallH (mCoordIdeal y) y A τ (s : Ω) →
      IsSmallH (mCoordIdeal y) y A τ (t : Ω) → s ≠ t → Real.exp (-b) ≤ ‖F s - F t‖ := by
    intro s t hs ht hst
    by_contra hlt
    rw [not_le] at hlt
    refine hsep ((s - t : chartLat y A.a τ) : Ω) (s - t).2
      (fun h0 => hst (sub_eq_zero.1 (Subtype.ext h0))) _ hlt
      (isBoundedH_of_sectionValue (s - t).2 fun z hz => ?_)
    have h1 : ‖ψ (s - t) ⟨z, hz⟩‖ ≤ ‖F s - F t‖ := by
      have := lp.norm_apply_le_norm (by simp) (F s - F t) ⟨z, hz⟩
      rw [lp.coeFn_sub, Pi.sub_apply, hFz s (hmemW s hs), hFz t (hmemW t ht)] at this
      rw [map_sub, Pi.sub_apply]
      exact this
    rw [hψ, div_le_iff₀ (pow_pos (hpos _) τ)] at h1
    exact h1

  have hinj : Set.InjOn F hS.toFinset := by
    intro s hs t ht hst
    by_contra hne
    have := hdist s t (hS.mem_toFinset.1 hs) (hS.mem_toFinset.1 ht) hne
    rw [hst, sub_self, norm_zero] at this
    exact absurd this (not_le.2 (Real.exp_pos _))
  have hWfin : Module.Finite ℤ W := by
    have h1 : (AddSubgroup.toIntSubmodule W).FG := IsNoetherian.noetherian _
    have h2 : W.FG := by
      have := (Submodule.fg_iff_addSubgroup_fg _).1 h1
      simpa using this
    exact Module.Finite.iff_addGroup_fg.2 ((AddGroup.fg_iff_addSubgroup_fg W).2 h2)
  have hP := Packing.proof (lp (fun _ : mcPts (mCoordIdeal y) => ℂ) ∞) (LinearMap.range φ.toIntLinearMap)
    (hS.toFinset.image F) b hb
    (by
      intro v hv
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hv
      exact LinearMap.mem_range.2 ⟨⟨s, hmemW s (hS.mem_toFinset.1 hs)⟩, (hF s _).symm⟩)
    (by
      intro v hv
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hv
      exact hnormF s (hS.mem_toFinset.1 hs))
    (by
      intro v hv w hw hvw
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hw
      exact hdist s t (hS.mem_toFinset.1 hs) (hS.mem_toFinset.1 ht) fun h => hvw (by rw [h]))
  rw [Finset.card_image_of_injOn hinj] at hP
  have hrank : (Module.finrank ℤ (LinearMap.range φ.toIntLinearMap) : ℝ) ≤
      Module.finrank ℤ (chartLat y A.a τ) := by
    have h1 := LinearMap.finrank_range_le φ.toIntLinearMap
    have h2 : Module.finrank ℤ W ≤ Module.finrank ℤ (chartLat y A.a τ) :=
      LinearMap.finrank_le_finrank_of_injective (f := W.subtype.toIntLinearMap) fun a b h => Subtype.ext h
    exact_mod_cast h1.trans h2
  unfold smallSectionCount
  rw [show Nat.card {s : chartLat y A.a τ // IsSmallH (mCoordIdeal y) y A τ (s : Ω)} = hS.toFinset.card from
    Nat.card_eq_card_finite_toFinset hS]
  exact hP.trans (mul_le_mul_of_nonneg_right hrank hl3)
end SeparatedSmallCount
end GroundTheory.Heights₂.Heights.HilbertSamuel
