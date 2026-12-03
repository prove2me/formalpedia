-- Prove2me | solution 1 for ReciprocityTheory.Coh.finGen_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:04:47.101147+00:00
-- url     : https://prove2.me/submissions/6c330a73-a675-4424-b4cf-70b192d32971

import Definitions.hex_51.hex_c2.Def_ReciprocityTheory_GroupCohomology_CupConnRightStatement
import Definitions.hex_52.hex_e7.Def_ReciprocityTheory_GroupCohomology_DEqZeroOfMemB
import Definitions.hex_3b.hex_e4.Def_ReciprocityTheory_GroupCohomology_ConnNatHolds
import Definitions.hex_18.hex_ef.Def_ReciprocityTheory_GroupCohomology_IsSuccSubset
import Definitions.hex_76.hex_64.Def_ReciprocityTheory_GroupCohomology_FinGen
import Theorems.hex_81.hex_07.Thm_ReciprocityTheory_Coh_isFiniteLength_of_exact
import Theorems.hex_a3.hex_69.Thm_ReciprocityTheory_Coh_isPrecomplete_pi
import Theorems.hex_8e.hex_5c.Thm_ReciprocityTheory_Coh_ses_smul
import Theorems.hex_2a.hex_bb.Thm_ReciprocityTheory_Coh_ses_j
import Theorems.hex_de.hex_f3.Thm_ReciprocityTheory_Coh_modT_holds
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_61.hex_13.Thm_ReciprocityTheory_Coh_lES_holds
import Theorems.hex_ef.hex_7f.Thm_ReciprocityTheory_Coh_tower_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Coh
open Cx Function
universe u
namespace ReciprocityTheory.Coh
theorem _root_.solution : FinGenStatement.{u} := by
  intro R _ t _ A τ L π hT htf hk h0
  have hfl : ∀ m n, IsFiniteLength R ((A m).H n) := by
    intro m
    induction m with
    | zero => exact h0
    | succ m ih =>
      intro n
      obtain ⟨⟨δ, _, hl⟩, _⟩ := lES_holds R (A 0) (A (m + 1)) (A m) (jHom t hT htf hk m) (τ m)
        (ses_j t hT htf hk m)
      exact isFiniteLength_of_exact _ _ (hl.exB n) (h0 n) (ih n)
  intro n
  refine ⟨?_, fun m => hfl m n⟩
  have hkill : ∀ m (z : (A m).H n), t ^ (m + 1) • z = 0 := by
    intro m z
    induction z using Submodule.Quotient.induction_on with
    | H w =>
      rw [← Submodule.Quotient.mk_smul]
      have : t ^ (m + 1) • w = 0 := by
        apply Subtype.ext
        obtain ⟨l, hl⟩ := tower_pi_surj hT m n w.1
        show t ^ (m + 1) • w.1 = 0
        rw [← hl, ← map_smul, hk]
        exact ⟨l, rfl⟩
      rw [this, Submodule.Quotient.mk_zero]
  have hmem : ∀ k (x : L.H n), x ∈ Ideal.span {t} ^ k • (⊤ : Submodule R (L.H n)) ↔
      ∃ y, x = t ^ k • y := by
    intro k x
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    simp [eq_comm]
  have : IsHausdorff (Ideal.span {t}) (L.H n) := by
    refine ⟨fun x hx => ?_⟩
    refine (tower_holds R A τ L π hT n).2 (fun k _ m => ?_) x (fun m => ?_)
    · exact (isFiniteLength_iff_isNoetherian_isArtinian.1 (hfl m k)).2
    · have h1 := SModEq.sub_mem.1 (hx (m + 1))
      rw [sub_zero] at h1
      obtain ⟨y, rfl⟩ := (hmem (m + 1) x).1 h1
      rw [map_smul, hkill]
  obtain ⟨⟨δ, hc, _⟩, _⟩ := lES_holds R L L (A 0) (smulHom L t) (π 0) (ses_smul t hT htf hk)
  have hmt := (modT_holds R L (A 0) (smulHom L t) (π 0) t δ (fun _ _ => rfl)
    (ses_smul t hT htf hk) hc n).1
  have hmem1 : ∀ x : L.H n, x ∈ Ideal.span {t} • (⊤ : Submodule R (L.H n)) ↔ ∃ y, x = t • y := by
    intro x
    simpa using hmem 1 x
  have hle : Ideal.span {t} • (⊤ : Submodule R (L.H n)) ≤ LinearMap.ker ((π 0).H n) := by
    intro x hx
    exact (hmt x).2 ((hmem1 x).1 hx)
  let q := (Ideal.span {t} • (⊤ : Submodule R (L.H n))).liftQ ((π 0).H n) hle
  have hq : Injective q := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    induction z using Submodule.Quotient.induction_on with
    | H x =>
      rw [Submodule.Quotient.mk_eq_zero, hmem1]
      exact (hmt x).1 hz
  have : IsNoetherian R ((A 0).H n) := (isFiniteLength_iff_isNoetherian_isArtinian.1 (h0 n)).1
  have : Module.Finite R (L.H n ⧸ Ideal.span {t} • (⊤ : Submodule R (L.H n))) :=
    Module.Finite.of_injective q hq
  obtain ⟨r, s, hs⟩ := Module.Finite.exists_fin (R := R)
    (M := L.H n ⧸ Ideal.span {t} • (⊤ : Submodule R (L.H n)))
  choose s' hs' using fun i => Submodule.Quotient.mk_surjective _ (s i)
  have : IsPrecomplete (Ideal.span {t}) (Fin r → R) := isPrecomplete_pi _
  have hsurj : Surjective ((Ideal.span {t} • (⊤ : Submodule R (L.H n))).mkQ ∘ₗ
      Fintype.linearCombination R s') := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hs, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨Pi.single i 1, by simp [hs']⟩
  exact Module.Finite.of_surjective _ (surjective_of_mkQ_comp_surjective hsurj)
end ReciprocityTheory.Coh
