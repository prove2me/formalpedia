-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.isGKEndo_eeF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:20:32.362215+00:00
-- url     : https://prove2.me/submissions/d04e2bdf-b41f-4eb3-9efb-b21c80e89cd8

import Definitions.hex_ca.hex_e9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Resolvent
import Definitions.hex_16.hex_6e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Residue
import Definitions.hex_38.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_MultOne
import Definitions.hex_7f.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_IsInLieAlgebraISmulAddConjTranspose
import Definitions.hex_60.hex_19.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_HidaSetting
import Theorems.hex_9e.hex_09.Thm_ReciprocityTheory_ChartRestriction_DS_tset_mem
import Theorems.hex_33.hex_6e.Thm_ReciprocityTheory_ChartRestriction_DS_tset_genSub_E
import Theorems.hex_a1.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_tset_kV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {D : Submodule ℂ H}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
    {E : Fin n → Fin n → Module.End ℂ D} (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E)
    (V : Submodule ℂ D) (dual : Bool) : IsGKEndo dual ε σ E (genSub E V) (eeF dual E) := by
  have hg := hD.glRep
  have hc : ∀ (r c' a' b' : Fin n) (v : D), E r c' (E a' b' v) =
      E a' b' (E r c' v) + ((if c' = a' then E r b' v else 0) - (if b' = r then E a' c' v else 0)) := by
    intro r c' a' b' v
    have h : E r c' (E a' b' v) - E a' b' (E r c' v) =
        ((if c' = a' then E r b' else 0) - (if b' = r then E a' c' else 0) : Module.End ℂ D) v :=
      LinearMap.congr_fun (hg r c' a' b') v
    rw [← sub_eq_iff_eq_add', h]
    split_ifs <;> simp
  have hT : ∀ (a b : Fin n) (g : Fin n → D) (c : Fin n), tensV E a b g c = E a b (g c) + if c = a then g b else 0 := by
    intro a b g c; by_cases h : c = a <;> simp [tensV, coordV, h]
  have hTd : ∀ (a b : Fin n) (g : Fin n → D) (c : Fin n), tensVd E a b g c = E a b (g c) - if c = b then g a else 0 := by
    intro a b g c; by_cases h : c = b <;> simp [tensVd, coordV, h]
  have hEe : ∀ (g : Fin n → D) (s : Fin n), eeV E g s = ∑ r, E r s (g r) := by
    intro g s; simp [eeV, coordV]
  have hEd : ∀ (g : Fin n → D) (r : Fin n), eeVd E g r = -∑ s, E r s (g s) := by
    intro g r; simp [eeVd, coordV]
  have hirr : ∀ (P : Prop) [Decidable P] (g : Fin n → D), (∑ r, if P then g r else 0) = if P then ∑ r, g r else 0 := by
    intro P _ g; split_ifs <;> simp
  refine ⟨?_, ?_, fun k hk f _ f' _ h => tset_kV hσ hD dual hk f f' h⟩
  · intro f hf
    rw [tset_mem] at hf ⊢
    intro s
    cases dual
    · show eeV E f s ∈ genSub E V
      rw [hEe]
      exact Submodule.sum_mem _ fun r _ => tset_genSub_E E V r s (hf r)
    · show eeVd E f s ∈ genSub E V
      rw [hEd]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun r _ => tset_genSub_E E V s r (hf r))
  · intro a b f _
    funext c
    cases dual
    · show eeV E (tensV E a b f) c = tensV E a b (eeV E f) c
      simp only [hEe, hT]
      have e1 : ∀ r, E r c (E a b (f r) + if r = a then f b else 0) =
          E a b (E r c (f r)) + ((if c = a then E r b (f r) else 0) - (if b = r then E a c (f r) else 0))
            + (if r = a then E a c (f b) else 0) := by
        intro r
        rw [map_add, hc r c a b (f r)]
        by_cases h : r = a
        · rw [if_pos h, if_pos h, h]
        · rw [if_neg h, if_neg h, map_zero]
      simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, hirr, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, reduceIte, map_sum]
      abel
    · show eeVd E (tensVd E a b f) c = tensVd E a b (eeVd E f) c
      simp only [hEd, hTd]
      have e2 : ∀ s, E c s (E a b (f s) - if s = b then f a else 0) =
          E a b (E c s (f s)) + ((if s = a then E c b (f s) else 0) - (if b = c then E a s (f s) else 0))
            - (if s = b then E c b (f a) else 0) := by
        intro s
        rw [map_sub, hc c s a b (f s)]
        by_cases h : s = b
        · rw [if_pos h, if_pos h, h]
        · rw [if_neg h, if_neg h, map_zero]
      simp only [e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, hirr, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, reduceIte, map_sum, map_neg]
      by_cases hbc : b = c
      · rw [if_pos hbc, if_pos hbc.symm]; abel
      · rw [if_neg hbc, if_neg (Ne.symm hbc)]; abel
end ReciprocityTheory.ChartRestriction.DS
