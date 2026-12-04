-- Prove2me | solution 1 for GlobalTheory.SmallThetaModules.collapsed_isEmpty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:07:21.469794+00:00
-- url     : https://prove2.me/submissions/229f4826-905a-4f78-97a9-766dd3852ec7

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_1a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaXNonemptyProvisional
import Definitions.hex_64.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotForallNonemptyLocP
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_SmallThetaModules_isIrr_one
import Theorems.hex_59.hex_21.Thm_GlobalTheory_SmallThetaModules_collapsed_small
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.KudlaSiegelWeil
open GlobalTheory GlobalTheory.SmallThetaModules
variable {D : D7} {X : ThetaX D}
open MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SmallThetaModules
theorem _root_.solution (X : ThetaX D) (hX : ∀ V W, X.kfin V W = ⊥) : IsEmpty (LocP (collapsed X hX)) := by
  refine ⟨fun P => ?_⟩
  let V : HS D := X.Xs 0 0
  have hne : ∀ v, P.pL V V V 1 1 v (1 : ℂ) ≠ 0 := by
    intro v hv
    have hs := P.pi_def V V V 1 1 v ⟨ℂ, inferInstance, inferInstance, 1, collapsed_small X hX V V _ _ v⟩
    have h0 := P.pL_ne V V V 1 1 v (((collapsed_small X hX V V 1 (1 / 1) v).2 _ _ hs.1).2 ?_)
    · refine h0 (LinearMap.ext fun (z : ℂ) => ?_)
      let f : ℂ →ₗ[ℂ] P.PiT V V V 1 1 v := P.pL V V V 1 1 v
      have h1 : f 1 = 0 := hv
      change f z = 0
      rw [← mul_one z, ← smul_eq_mul, map_smul, h1, smul_zero]
    · obtain ⟨e, he⟩ := (hs.2 ℂ 1 (isIrr_one _)).1
        (((collapsed_small X hX V V 1 (1 / 1) v).2 ℂ 1 (isIrr_one _)).2 ⟨LinearEquiv.refl ℂ ℂ, fun _ _ => rfl⟩)
      refine ⟨e.symm, fun g x => ?_⟩
      obtain ⟨z, rfl⟩ := e.surjective x
      rw [← he, e.symm_apply_apply, e.symm_apply_apply]
  choose l hl using fun v => Module.Projective.exists_dual_eq_one ℂ (hne v)
  obtain ⟨Λ, hΛ⟩ := P.purePi_sep V V V 1 1 l (Set.finite_empty.subset fun v hv => hv (hl v))
  have h1 := hΛ _ (Set.finite_empty.subset fun v hv => hv rfl)
  have h2 := P.pG_pure V V V 1 1 ((collapsed X hX).vac V V) (Set.finite_empty.subset fun v hv => hv rfl)
  rw [← h2] at h1
  have h3 : (collapsed X hX).pure V V ((collapsed X hX).vac V V) = 0 := rfl
  rw [h3, map_zero, map_zero] at h1
  exact zero_ne_one (h1.trans (finprod_eq_one_of_forall_eq_one fun v => hl v))
end GlobalTheory.SmallThetaModules
