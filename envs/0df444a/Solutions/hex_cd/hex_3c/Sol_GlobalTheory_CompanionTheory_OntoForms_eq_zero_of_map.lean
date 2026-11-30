-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OntoForms.eq_zero_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:47:26.367577+00:00
-- url     : https://prove2.me/submissions/7ab7b868-26d8-4475-98ca-b90c3b6a71f1

import Mathlib
import Definitions.hex_e8.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormLaws
import Definitions.hex_02.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLaws
import Theorems.hex_8d.hex_66.Thm_GlobalTheory_CompanionTheory_OntoForms_sub_mem_of_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoForms
open exteriorPower
namespace GlobalTheory.CompanionTheory.OntoForms
theorem _root_.solution {A B M N Q : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (hs : Function.Surjective (algebraMap A B)) [AddCommGroup M] [Module A M] [AddCommGroup N]
    [Module A N] [Module B N] [IsScalarTower A B N] [AddCommGroup Q] [Module A Q] [Module B Q]
    [IsScalarTower A B Q] (f : M →ₗ[A] N) (hf : Function.Surjective f) (a : ℕ)
    (p : ⋀[A]^a M →ₗ[A] Q)
    (hp : ∀ (v : Fin a → M) k, f (v k) = 0 → p (ιMulti A a v) = 0)
    (T : ⋀[A]^a M →ₗ[A] ⋀[B]^a N)
    (hT : ∀ v, T (ιMulti A a v) = ιMulti B a fun k => f (v k))
    (ω : ⋀[A]^a M) (h0 : T ω = 0) : p ω = 0 := by
  let s := Function.surjInv hf
  have hs' : ∀ x, f (s x) = x := Function.surjInv_eq hf
  have cong : ∀ u u' : Fin a → M, (∀ k, f (u k) = f (u' k)) →
      p (ιMulti A a u) = p (ιMulti A a u') := by
    intro u u' h
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker]
    exact sub_mem_of_congr (ιMulti A a (M := M)).toMultilinearMap (LinearMap.ker p)
      (LinearMap.ker f) (fun v k hv => hp v k hv) Finset.univ u u' (by simp)
      (fun k => by simp [h k])
  have hcomp : ∀ (v : Fin a → N) (i : Fin a) (y : N),
      (fun k => s (Function.update v i y k)) = Function.update (fun k => s (v k)) i (s y) :=
    fun v i y => funext fun k => Function.apply_update (fun _ => s) v i y k
  let F : N [⋀^Fin a]→ₗ[B] Q :=
    { toFun := fun v => p (ιMulti A a fun k => s (v k))
      map_update_add' := by
        intro inst v i x y
        obtain rfl : inst = instDecidableEqFin a := Subsingleton.elim _ _
        change p (ιMulti A a fun k => s (Function.update v i (x + y) k)) =
          p (ιMulti A a fun k => s (Function.update v i x k)) +
          p (ιMulti A a fun k => s (Function.update v i y k))
        rw [hcomp, hcomp, hcomp, ← map_add, ← AlternatingMap.map_update_add]
        refine cong _ _ fun k => ?_
        by_cases hki : k = i
        · subst hki; simp [hs']
        · simp [Function.update_of_ne hki]
      map_update_smul' := by
        intro inst v i b x
        obtain rfl : inst = instDecidableEqFin a := Subsingleton.elim _ _
        obtain ⟨c, rfl⟩ := hs b
        change p (ιMulti A a fun k => s (Function.update v i (algebraMap A B c • x) k)) =
          algebraMap A B c • p (ιMulti A a fun k => s (Function.update v i x k))
        rw [hcomp, hcomp, algebraMap_smul, algebraMap_smul, ← map_smul, ← AlternatingMap.map_update_smul]
        refine cong _ _ fun k => ?_
        by_cases hki : k = i
        · subst hki; simp [hs']
        · simp [Function.update_of_ne hki]
      map_eq_zero_of_eq' := by
        intro v i j h hij
        change p (ιMulti A a fun k => s (v k)) = 0
        rw [(ιMulti A a (M := M)).map_eq_zero_of_eq (fun k => s (v k)) (congrArg s h) hij, map_zero] }
  let ψ : ⋀[B]^a N →ₗ[B] Q := alternatingMapLinearEquiv F
  have hψ : (ψ.restrictScalars A) ∘ₗ T = p := by
    refine exteriorPower.linearMap_ext ?_
    ext v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, hT]
    change ψ (ιMulti B a fun k => f (v k)) = _
    rw [alternatingMapLinearEquiv_apply_ιMulti]
    exact cong _ _ fun k => hs' _
  have := LinearMap.congr_fun hψ ω
  simpa [h0] using this.symm
end GlobalTheory.CompanionTheory.OntoForms
