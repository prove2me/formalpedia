-- Prove2me | solution 1 for ReciprocityTheory.Coh.prismOp_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T13:58:02.273982+00:00
-- url     : https://prove2.me/submissions/5c94a656-3f41-4a99-a62d-1821c6787aa7

import Definitions.hex_51.hex_c2.Def_ReciprocityTheory_GroupCohomology_CupConnRightStatement
import Definitions.hex_32.hex_d4.Def_ReciprocityTheory_GroupCohomology_HomogExistsStatement
import Definitions.hex_52.hex_e7.Def_ReciprocityTheory_GroupCohomology_DEqZeroOfMemB
import Definitions.hex_b4.hex_95.Def_ReciprocityTheory_GroupCohomology_PrismOpZeroEval
import Theorems.hex_8c.hex_32.Thm_ReciprocityTheory_Coh_prismOp_zero
import Theorems.hex_0b.hex_01.Thm_ReciprocityTheory_Coh_prismOp_succ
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
open Function
universe u
variable {V X Y : Type u} [AddCommGroup V]
namespace ReciprocityTheory.Coh
theorem _root_.solution {G : Type u} [SMul G X] [SMul G Y] (a b : X → Y)
    (ha : ∀ (g : G) x, a (g • x) = g • a x) (hb : ∀ (g : G) x, b (g • x) = g • b x)
    (g : G) (ρ : V →+ V) (n : ℕ) : ∀ (F F' : (Fin (n + 2) → Y) → V),
      (∀ y, F (fun i => g • y i) = ρ (F' y)) →
      ∀ x, prismOp a b n F (fun i => g • x i) = ρ (prismOp a b n F' x) := by
  have hc : ∀ {m : ℕ} (y0 : Y) (y : Fin m → Y),
      (Fin.cons (g • y0) fun j => g • y j : Fin (m + 1) → Y) = fun i => g • (Fin.cons y0 y : Fin (m + 1) → Y) i := by
    intro m y0 y; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  induction n with
  | zero =>
    intro F F' hF x
    simp only [prismOp_zero, ha, hb]
    rw [hc, hF]
  | succ k ih =>
    intro F F' hF x
    rw [prismOp_succ, prismOp_succ, map_sub]
    congr 1
    · simp only [ha, hb]; rw [hc, hF]
    · refine ih _ _ (fun y => ?_) (Fin.tail x)
      simp only [ha]; rw [hc, hF]
end ReciprocityTheory.Coh
