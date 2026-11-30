-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.adicIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:37:43.36991+00:00
-- url     : https://prove2.me/submissions/944dbe89-6c70-4ef8-92dd-162a3d6d2ed4

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
import Theorems.hex_60.hex_99.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_towerProj_towerMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.towerProj_towerMap



set_option autoImplicit false
open UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite TensorProduct
namespace UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
theorem _root_.solution :
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module R N] (I : Ideal R) [IsAdicComplete I M] [IsAdicComplete I N] (f : ∀ r : ℕ, M →ₗ[R] N ⧸ (I ^ r • ⊤ : Submodule R N)), (∀ r x, Submodule.factor (Submodule.smul_mono (Ideal.pow_le_pow_right (Nat.le_succ r)) le_rfl) (f (r + 1) x) = f r x) → (∀ r, Function.Surjective (f r)) → (∀ r, LinearMap.ker (f r) = I ^ r • ⊤) → ∃ F : M ≃ₗ[R] N, ∀ r x, Submodule.Quotient.mk (F x) = f r x := by
  intro R _ M _ _ N _ _ I _ _ f hf hs hk
  have hc : ∀ {m n : ℕ} (hle : m ≤ n), Submodule.factorPow I N hle ∘ₗ f n = f m := by
    intro m n hle
    induction n, hle using Nat.le_induction with
    | base => ext x; simp
    | succ n hmn ih =>
      ext x
      rw [← ih, LinearMap.comp_apply, LinearMap.comp_apply, ← hf n x]
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (f (n + 1) x)
      rw [← hy]; rfl
  let F := IsAdicComplete.lift I f hc
  have hF : ∀ r x, Submodule.Quotient.mk (F x) = f r x := fun r x => IsAdicComplete.mk_lift I hc r x
  refine ⟨LinearEquiv.ofBijective F ⟨?_, fun y => ?_⟩, hF⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    refine IsHausdorff.haus (I := I) inferInstance _ fun r => ?_
    rw [SModEq.zero, ← hk, LinearMap.mem_ker, ← hF, hx]; rfl
  · choose x hx using fun r => hs r (Submodule.Quotient.mk y)
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := I) inferInstance (f := x) (fun {a b} hab => by
      rw [SModEq.sub_mem, ← hk, LinearMap.mem_ker, map_sub, hx, ← hc hab, LinearMap.comp_apply, hx]
      exact sub_self _)
    refine ⟨L, sub_eq_zero.1 (IsHausdorff.haus (I := I) inferInstance _ fun r => ?_)⟩
    have := hL r
    rw [SModEq.sub_mem, ← hk, LinearMap.mem_ker, map_sub, hx, ← hF, sub_eq_zero] at this
    rw [SModEq.zero]
    exact (Submodule.Quotient.eq _).1 this.symm
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
