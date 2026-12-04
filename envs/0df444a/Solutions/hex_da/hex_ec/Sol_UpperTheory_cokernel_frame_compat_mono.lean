-- Prove2me | solution 1 for UpperTheory.cokernel_frame_compat_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:04:49.572737+00:00
-- url     : https://prove2.me/submissions/1175610b-d371-4cfa-b563-5f9279d7d8d2

import Mathlib
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_c2.hex_9d.Def_Development_AutomorphicArithmetic_DivisorFrames_CokernelFrameCompatMono
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c0.hex_78.Thm_GlobalTheory_VB_IsFrame_iso_hom_app
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace GlobalTheory GlobalTheory.VB
open GlobalTheory.QCoh (pullbackSections)
open GlobalTheory.Twist (resM)
private theorem hom_ext_frame {X : Scheme.{0}} {F G : X.Modules} {κ : Type} [Fintype κ] {e : κ → Γ(F, ⊤)}
    (he : IsFrame e) {φ ψ : F ⟶ G} (h : ∀ i, φ.app ⊤ (e i) = ψ.app ⊤ (e i)) : φ = ψ := by
  ext V s
  refine congr($((he.basis le_top).ext (f₁ := QCoh.appLinear φ V) (f₂ := QCoh.appLinear ψ V)
    fun i => ?_) s)
  rw [IsFrame.basis_apply]
  exact (Twist.app_resM φ _ _).trans ((congrArg _ (h i)).trans (Twist.app_resM ψ _ _).symm)
end

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace GlobalTheory GlobalTheory.VB
open GlobalTheory.QCoh (pullbackSections)
open GlobalTheory.Twist (resM)
namespace UpperTheory
theorem _root_.solution :
    ∀ (X : Scheme.{0}) (E A A' : X.Modules) (u : A ⟶ E) (v : A' ⟶ E) (m r : ℕ) (e : Fin m ⊕ Fin r → Γ(E, ⊤))
        (a : Fin m → Fin r → Γ(X, ⊤)), Mono u → Mono v → IsFrame e →
        IsFrame (fun k => (cokernel.π u).app ⊤ (e (Sum.inr k))) →
        (∀ i, (cokernel.π u).app ⊤ (e (Sum.inl i)) = ∑ k, a i k • (cokernel.π u).app ⊤ (e (Sum.inr k))) →
        IsFrame (fun k => (cokernel.π v).app ⊤ (e (Sum.inr k))) →
        (∀ i, (cokernel.π v).app ⊤ (e (Sum.inl i)) = ∑ k, a i k • (cokernel.π v).app ⊤ (e (Sum.inr k))) →
        ∃ φ : A ≅ A', φ.hom ≫ v = u := by
  intro X E A A' u v m r e a hu hv he fu au fv av
  have key : cokernel.π u ≫ (IsFrame.iso fu fv).hom = cokernel.π v := by
    refine hom_ext_frame he fun i => ?_
    rw [← QCoh.app_app]
    rcases i with i | k
    · rw [au, av]
      refine (map_sum (QCoh.appLinear (IsFrame.iso fu fv).hom ⊤) _ _).trans
        (Finset.sum_congr rfl fun k _ => ?_)
      rw [map_smul]
      exact congrArg _ (IsFrame.iso_hom_app fu fv k)
    · exact IsFrame.iso_hom_app fu fv k
  have h1 : u ≫ cokernel.π v = 0 := by
    rw [← key, ← Category.assoc, cokernel.condition, zero_comp]
  have h2 : v ≫ cokernel.π u = 0 := by
    rw [← cancel_mono (IsFrame.iso fu fv).hom, Category.assoc, key, cokernel.condition, zero_comp]
  have hf := Abelian.monoLift_comp v u h1
  have hg := Abelian.monoLift_comp u v h2
  exact ⟨⟨Abelian.monoLift v u h1, Abelian.monoLift u v h2,
    by rw [← cancel_mono u, Category.assoc, hg, hf, Category.id_comp],
    by rw [← cancel_mono v, Category.assoc, hf, hg, Category.id_comp]⟩, hf⟩
end UpperTheory
