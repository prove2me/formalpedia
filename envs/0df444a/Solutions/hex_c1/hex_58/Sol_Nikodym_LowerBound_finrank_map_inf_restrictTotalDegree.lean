-- Prove2me | solution 1 for Nikodym.LowerBound.finrank_map_inf_restrictTotalDegree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:10:39.69789+00:00
-- url     : https://prove2.me/submissions/f64513c9-6efb-4b04-a07d-6ad9dc7b7ef7

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Theorems.hex_d3.hex_53.Thm_Nikodym_LowerBound_coeff_coeffProj
import Theorems.hex_bf.hex_e2.Thm_Nikodym_LowerBound_coeffProj_C
import Theorems.hex_25.hex_f3.Thm_Nikodym_LowerBound_coeffProj_map_mul
import Theorems.hex_e6.hex_8a.Thm_Nikodym_LowerBound_coeffProj_mem_of_mem_map
import Theorems.hex_14.hex_b7.Thm_Nikodym_LowerBound_totalDegree_coeffProj_le
import Theorems.hex_1e.hex_06.Thm_Nikodym_LowerBound_exists_sum_smul_map_coeffProj
import Theorems.hex_43.hex_5a.Thm_Nikodym_LowerBound_totalDegree_map
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
import Theorems.hex_2b.hex_fa.Thm_Nikodym_LowerBound_mem_restrictTotalDegree_iff
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk


attribute [local simp] Nikodym.LowerBound.coeff_coeffProj

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) (t : ℕ) :
    Module.finrank K' ((I.map ι).restrictScalars K' ⊓ restrictTotalDegree (Fin d) K' t :
        Submodule K' (MvPolynomial (Fin d) K')) =
      Module.finrank K (I.restrictScalars K ⊓ restrictTotalDegree (Fin d) K t :
        Submodule K (MvPolynomial (Fin d) K)) := by
  classical
  set V : Submodule K (MvPolynomial (Fin d) K) :=
    I.restrictScalars K ⊓ restrictTotalDegree (Fin d) K t with hV
  set V' : Submodule K' (MvPolynomial (Fin d) K') :=
    (I.map ι).restrictScalars K' ⊓ restrictTotalDegree (Fin d) K' t with hV'
  haveI : FiniteDimensional K V := Submodule.finiteDimensional_of_le inf_le_right
  let b := Module.Free.chooseBasis K V
  let v : Module.Free.ChooseBasisIndex K V → MvPolynomial (Fin d) K' := fun j ↦ ι (b j : _)
  have hv : ∀ j, v j = ι (b j : MvPolynomial (Fin d) K) := fun j ↦ rfl
  -- linear independence of the base-changed basis
  have hli : LinearIndependent K' v := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    rw [← Module.forall_dual_apply_eq_zero_iff K (g i)]
    intro π
    have h1 : coeffProj π (∑ j ∈ s, g j • v j) =
        ∑ j ∈ s, π (g j) • (b j : MvPolynomial (Fin d) K) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_eq_C_mul, mul_comm (C (g j)), hv, coeffProj_map_mul, coeffProj_C, mul_comm,
        ← smul_eq_C_mul]
    rw [hg, map_zero] at h1
    have h2 : ∑ j ∈ s, π (g j) • b j = (0 : V) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      exact h1.symm
    exact linearIndependent_iff'.mp b.linearIndependent s (fun j ↦ π (g j)) h2 i hi
  -- the base-changed basis lies in `V'`
  have hmem : ∀ j, v j ∈ V' := fun j ↦ by
    have hj := Submodule.mem_inf.mp (b j).2
    refine Submodule.mem_inf.mpr ⟨Ideal.mem_map_of_mem ι hj.1, ?_⟩
    rw [mem_restrictTotalDegree_iff, totalDegree_map]
    exact mem_restrictTotalDegree_iff.mp hj.2
  -- `ι` maps `V` into the `K'`-span of the base-changed basis
  have hιV : ∀ w : V, ι (w : MvPolynomial (Fin d) K) ∈ Submodule.span K' (Set.range v) := by
    intro w
    have hw : (w : MvPolynomial (Fin d) K) = ∑ j, b.repr w j • (b j : MvPolynomial (Fin d) K) := by
      conv_lhs => rw [← b.sum_repr w]
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul]
    rw [hw, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  -- the base-changed basis spans `V'`
  have hspan : Submodule.span K' (Set.range v) = V' := by
    refine le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)) fun g' hg' ↦ ?_
    obtain ⟨hgI, hgt⟩ := Submodule.mem_inf.mp hg'
    obtain ⟨s, hs⟩ := exists_sum_smul_map_coeffProj (Module.Free.chooseBasis K K') g'
    rw [hs]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    have hw : coeffProj ((Module.Free.chooseBasis K K').coord j) g' ∈ V :=
      Submodule.mem_inf.mpr ⟨coeffProj_mem_of_mem_map _ I hgI,
        mem_restrictTotalDegree_iff.mpr
          ((totalDegree_coeffProj_le _ g').trans (mem_restrictTotalDegree_iff.mp hgt))⟩
    exact hιV ⟨_, hw⟩
  rw [← hspan, finrank_span_eq_card hli, Module.finrank_eq_card_basis b]
end Nikodym.LowerBound
