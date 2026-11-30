-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ChowGraph.isClosedImmersion_q_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:58:54.18212+00:00
-- url     : https://prove2.me/submissions/6536cb14-0bc3-41d0-9d63-7b286e174ee8

import Mathlib
import Definitions.hex_a2.hex_76.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowProduct
import Definitions.hex_c3.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SchemeImage
import Definitions.hex_1a.hex_98.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowGraph
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_dc.hex_7a.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_pr_succ_succ
import Theorems.hex_af.hex_34.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_pr_succ_zero
import Theorems.hex_e3.hex_67.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_pr_zero_zero
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_38.hex_fd.Thm_P2M_GroundTheory_Arith_SchemeCoh_SchemeImage_exists_lift_image__morphismRestrict_9effc2b134c5
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.pr_succ_succ
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.pr_succ_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.pr_zero_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
universe u
noncomputable section
open GroundTheory.Arith.SchemeCoh.ChowGraph
variable {A : Type u} [CommRing A] {X : Scheme.{u}} (s : X ⟶ Spec (.of A))
  {k : ℕ} (n : Fin (k + 1) → ℕ) (U : Fin (k + 1) → X.Opens)
  (c : ∀ i, (U i).toScheme ⟶ (ProjSpace.stdOpen A (n i) 0).toScheme)
  (hc : ∀ i, c i ≫ (ProjSpace.stdOpen A (n i) 0).ι ≫ ProjSpace.toSpecBase A (n i) = (U i).ι ≫ s)
variable [IsProper (ProjSpace.mpStr A k n)]
variable [QuasiCompact (g s n U c hc)]
variable (i : Fin (k + 1))
variable [IsSeparated s]
omit [IsProper (ProjSpace.mpStr A k n)]
namespace GroundTheory.Arith.SchemeCoh.ChowGraph
theorem _root_.solution [IsClosedImmersion (c i)] :
    IsClosedImmersion (q s n U c hc ∣_ V (A := A) n i) := by
  have hQo : IsClosedImmersion (Qo s n U c hc i) := by unfold Qo; infer_instance
  obtain ⟨κ, hκ⟩ := SchemeImage.exists_lift_imageι_morphismRestrict (g s n U c hc) (O s n i)
    (Qo s n U c hc i) (gQ s n U c hc i) (gQ_Qo s n U c hc i)
  have hκc : IsClosedImmersion κ := by
    have : IsClosedImmersion (κ ≫ Qo s n U c hc i) := by rw [hκ]; infer_instance
    exact IsClosedImmersion.of_comp_isClosedImmersion κ (Qo s n U c hc i)
  have e : q s n U c hc ∣_ V (A := A) n i =
      κ ≫ Qφ s n U c hc i ≫ pullback.snd (c i) (ρ (A := A) n i) := by
    change (ι' s n U c hc ≫ pullback.snd _ _) ∣_ V (A := A) n i = _
    rw [morphismRestrict_comp]
    change (ι' s n U c hc ∣_ O s n i) ≫ τ s n i = _
    rw [← hκ, Category.assoc]
    congr 1
    simp only [Qo, Qφ, Category.assoc]
    rw [pullback.condition]
  rw [e]
  have h1 : IsClosedImmersion (Qφ s n U c hc i) := inferInstance
  have h2 : IsClosedImmersion (Qφ s n U c hc i ≫ pullback.snd (c i) (ρ (A := A) n i)) :=
    inferInstance
  exact @IsClosedImmersion.comp _ _ _ κ _ hκc h2
end GroundTheory.Arith.SchemeCoh.ChowGraph
