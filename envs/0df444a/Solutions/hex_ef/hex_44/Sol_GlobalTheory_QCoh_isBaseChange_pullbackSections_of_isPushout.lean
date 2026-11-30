-- Prove2me | solution 1 for GlobalTheory.QCoh.isBaseChange_pullbackSections_of_isPushout
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:30:40.440551+00:00
-- url     : https://prove2.me/submissions/07c84405-dba7-4df5-96a3-c60711a56eab

import Mathlib
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7e.hex_c0.Thm_GlobalTheory_QCoh_pullbackSections_smul
import Theorems.hex_98.hex_95.Thm_GlobalTheory_QCoh_isBaseChange_of_eq_pullbackSections
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply


attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite TensorProduct
universe u
noncomputable section
open GlobalTheory GlobalTheory.QCoh
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (G : Y.Modules) {U : X.Opens} {V : Y.Opens}
variable [G.IsQuasicoherent]
namespace GlobalTheory.QCoh
theorem _root_.solution (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : U ≤ f ⁻¹ᵁ V) {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra A Γ(Y, V)] [Algebra B Γ(X, U)] [Algebra A Γ(X, U)] [Algebra Γ(Y, V) Γ(X, U)]
    [IsScalarTower A B Γ(X, U)] [IsScalarTower A Γ(Y, V) Γ(X, U)]
    [Algebra.IsPushout A B Γ(Y, V) Γ(X, U)]
    (halg : ∀ r, algebraMap Γ(Y, V) Γ(X, U) r = f.appLE V U e r)
    [Module A Γ(G, V)] [IsScalarTower A Γ(Y, V) Γ(G, V)]
    [Module A Γ((Scheme.Modules.pullback f).obj G, U)]
    [Module B Γ((Scheme.Modules.pullback f).obj G, U)]
    [IsScalarTower A B Γ((Scheme.Modules.pullback f).obj G, U)]
    [IsScalarTower B Γ(X, U) Γ((Scheme.Modules.pullback f).obj G, U)]
    (l : Γ(G, V) →ₗ[A] Γ((Scheme.Modules.pullback f).obj G, U))
    (hl : ∀ s, l s = pullbackSections f G e s) : IsBaseChange B l := by
  letI : Module Γ(Y, V) Γ((Scheme.Modules.pullback f).obj G, U) :=
    Module.compHom _ (algebraMap Γ(Y, V) Γ(X, U))
  haveI : IsScalarTower Γ(Y, V) Γ(X, U) Γ((Scheme.Modules.pullback f).obj G, U) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have h := isBaseChange_of_eq_pullbackSections f G hU hV e halg
    { toFun := pullbackSections f G e
      map_add' s t := by rw [← hl, ← hl, ← hl, map_add]
      map_smul' r s := by
        rw [pullbackSections_smul, ← halg]
        rfl } fun _ ↦ rfl
  refine IsBaseChange.of_equiv
    ((Algebra.IsPushout.cancelBaseChange A B Γ(Y, V) Γ(X, U) Γ(G, V)).symm ≪≫ₗ
      h.equiv.restrictScalars B) fun s ↦ ?_
  simp [hl]
end GlobalTheory.QCoh
