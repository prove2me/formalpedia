-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA.locSet_back
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:11:12.996986+00:00
-- url     : https://prove2.me/submissions/0cfc3dad-0818-4a3f-aa30-aed07ff7de83

import Mathlib
import Definitions.hex_54.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfD
import Definitions.hex_6b.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLocInA
import Theorems.hex_a7.hex_73.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_isGeneric_map
import Theorems.hex_ab.hex_23.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_locInA_fs
import Theorems.hex_2f.hex_93.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_lset_eq
import Theorems.hex_9d.hex_84.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_lset_q
import Theorems.hex_36.hex_47.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_iota_q
import Theorems.hex_89.hex_39.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_sendsTo_trans
import Theorems.hex_8c.hex_78.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_ident_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism.MainNotions.S Formalism.L2.SG.Pf.ScalarFramePf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : Loc.HermSp M V)
variable (e : V ≃ₗ[E] V) (hiso : ∀ v w, H.h (e v) (e w) = H.h v w)
variable {r : ℕ} (t₁ : Loc.Term V M r) {f₂' f₃' : Fin (r + 1) → V} (hf : ∀ a, e (t₁.f a) = t₁.f a)
  (hf' : ∀ b, e (f₂' b) = f₃' b) (hX : ∀ v ∈ H.perp (H.X t₁.f), e v - v ∈ H.X t₁.f)
include hiso
include hf hf' hX
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA
theorem _root_.solution {Lam₂ Lam₃ : Submodule M.L.O V} (hL : ∀ x, x ∈ Lam₃ ↔ e.symm x ∈ Lam₂)
    (φ' : H.Wb t₁.f' ≃ₗ[E] H.Wb f₂')
    (hI : H.Ident t₁ ⟨⊥, t₁.f, f₂', t₁.T, t₁.T'⟩ (LinearEquiv.refl E _) φ')
    (hz : H.SendsTo φ'.toLinearMap 1 1 (t₁.f' (Fin.last r)) (f₂' (Fin.last r)))
    (hP : ∀ ψ : H.Wb t₁.f' ≃ₗ[E] H.Wb f₃', H.Ident t₁ ⟨⊥, t₁.f, f₃', t₁.T, t₁.T'⟩ (LinearEquiv.refl E _) ψ →
      H.SendsTo ψ.toLinearMap 1 1 (t₁.f' (Fin.last r)) (f₃' (Fin.last r)) →
      H.IsGeneric ⟨Lam₃, t₁.f, f₃', t₁.T, t₁.T'⟩ ∧
        H.Respects t₁ ⟨Lam₃, t₁.f, f₃', t₁.T, t₁.T'⟩ (LinearEquiv.refl E _) ψ) :
    H.IsGeneric ⟨Lam₂, t₁.f, f₂', t₁.T, t₁.T'⟩ ∧
      H.Respects t₁ ⟨Lam₂, t₁.f, f₂', t₁.T, t₁.T'⟩ (LinearEquiv.refl E _) φ' := by
  obtain ⟨hgen, hres⟩ := hP (φ'.trans (qE H e hiso hf')) (ident_trans H e hiso t₁ hf hf' hX φ' hI)
    (by
      have h0 := sendsTo_trans H e hiso t₁ hf' φ' 1 1 _ _ hz
      rwa [hf' (Fin.last r)] at h0)
  refine ⟨?_, ?_⟩
  · have hL' : ∀ x, x ∈ Lam₂ ↔ e.symm.symm x ∈ Lam₃ := fun x => by
      rw [LinearEquiv.symm_symm, hL, LinearEquiv.symm_apply_apply]
    have hiso' : ∀ v w, H.h (e.symm v) (e.symm w) = H.h v w := fun v w => by
      have h0 := hiso (e.symm v) (e.symm w)
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h0
      exact h0.symm
    have h1 := isGeneric_map H e.symm hiso' hL' t₁.f f₃' t₁.T t₁.T' hgen
    have h2 : (fun a => e.symm (t₁.f a)) = t₁.f := funext (locInA_fs H e hiso t₁ hf)
    have h3 : (fun b => e.symm (f₃' b)) = f₂' := funext (locInA_fs' H e hiso hf')
    rw [h2, h3] at h1
    exact h1
  · obtain ⟨r1, r2, r3, r4, r5⟩ := hres
    refine ⟨r1.trans ?_, r2, ?_, hz, ?_⟩
    · exact (lset_eq H e hiso t₁ hf hX hL).symm
    · have hc : (qE H e hiso hf') '' (φ' '' H.Lset t₁.abelian₂ t₁.f') =
          (qE H e hiso hf') '' H.Lset Lam₂ f₂' := by
        rw [lset_q H e hiso hf' hL, Set.image_image]
        exact r3
      exact Set.image_injective.2 (qE H e hiso hf').injective hc
    · intro g hg
      have he : Prod.map (qE H e hiso hf') id '' (Prod.map φ' (LinearEquiv.refl E (H.Wb t₁.f)) ''
          H.iotaGraph g t₁) =
          Prod.map (qE H e hiso hf') id '' H.iotaGraph g ⟨Lam₂, t₁.f, f₂', t₁.T, t₁.T'⟩ := by
        rw [← iota_q H e hiso t₁ hf hf' hX hL g t₁.T t₁.T', Set.image_image]
        exact r5 g hg
      have hinj : Function.Injective (Prod.map (qE H e hiso hf') (id : H.Wb t₁.f → H.Wb t₁.f)) := by
        first
          | exact (qE H e hiso hf').injective.prodMap Function.injective_id
          | exact (qE H e hiso hf').injective.Prod_map Function.injective_id
          | exact Prod.map_injective.2 ⟨(qE H e hiso hf').injective, Function.injective_id⟩
      exact Set.image_injective.2 hinj he
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA
