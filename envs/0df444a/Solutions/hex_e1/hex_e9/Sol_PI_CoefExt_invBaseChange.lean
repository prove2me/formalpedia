-- Prove2me | solution 1 for PI.CoefExt.invBaseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:57:09.236801+00:00
-- url     : https://prove2.me/submissions/3adec097-d8a7-4a2f-abfd-b2df9f72c60e

import Mathlib
import Definitions.hex_46.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_InvBaseChange
import Definitions.hex_1d.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_CoordBaseChange
import Theorems.hex_ce.hex_7e.Thm_PI_CoefExt_coord_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open PI PI.CoefExt
namespace PI.CoefExt
theorem _root_.solution : InvBaseChange := by
  intro LL LL' _ _ _ W _ _ G T
  classical
  set V : Submodule LL W := ⨅ g, LinearMap.ker (T g - LinearMap.id) with hV
  have memV : ∀ w, w ∈ V ↔ ∀ g, T g w = w := by
    intro w
    simp [hV, Submodule.mem_iInf, sub_eq_zero]
  obtain ⟨ι, ⟨b⟩⟩ : ∃ ι : Type, Nonempty (Module.Basis ι LL LL') :=
    ⟨_, ⟨Module.Free.chooseBasis LL LL'⟩⟩
  have hinj : Function.Injective (V.subtype.baseChange LL') := by
    intro z₁ z₂ h
    have h' := congrArg (equivFinsuppOfBasisLeft b) h
    rw [coord_baseChange b V.subtype z₁,
      coord_baseChange b V.subtype z₂] at h'
    apply (equivFinsuppOfBasisLeft b).injective
    ext i
    have := congrArg (fun c => c i) h'
    simpa using this
  have hrange : (⨅ g, LinearMap.ker ((T g).baseChange LL' - LinearMap.id) :
      Submodule LL' (LL' ⊗[LL] W)) = LinearMap.range (V.subtype.baseChange LL') := by
    apply le_antisymm
    · intro x hx
      have hfix : ∀ g, (T g).baseChange LL' x = x := by
        intro g
        have := (Submodule.mem_iInf _).1 hx g
        simpa [sub_eq_zero] using this
      have hc : ∀ i, equivFinsuppOfBasisLeft b x i ∈ V := by
        intro i
        rw [memV]
        intro g
        have := congrArg (fun c => c i) (coord_baseChange b (T g) x)
        simp only [hfix g, Finsupp.mapRange_apply] at this
        exact this.symm
      rw [← (equivFinsuppOfBasisLeft b).symm_apply_apply x, equivFinsuppOfBasisLeft_symm_apply]
      unfold Finsupp.sum
      refine Submodule.sum_mem _ fun i _ => ?_
      exact LinearMap.mem_range.2 ⟨b i ⊗ₜ ⟨_, hc i⟩, by simp⟩
    · rintro _ ⟨z, rfl⟩
      rw [Submodule.mem_iInf]
      intro g
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a v =>
        have hv := (memV v).1 v.2 g
        simp [hv]
      | add x y hx hy => simp only [map_add, hx, hy]
  rw [hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_baseChange]
end PI.CoefExt
