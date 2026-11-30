-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.surjective_of_max_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:41:40.594563+00:00
-- url     : https://prove2.me/submissions/c92d311f-a659-407d-9c10-978c3999381c

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_25.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesEvalOfPowMem
import Definitions.hex_d8.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_WPresGen
import Theorems.hex_76.hex_7f.Thm_GlobalTheory_NilpotentEval_isHausdorff_of_pow_le
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
noncomputable section
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia
variable {O R : Type} [CommRing O] [IsLocalRing O] [CommRing R] [Algebra O R] [IsCO O R]
namespace UpperTheory.V.UnitaryThreeInertia
theorem _root_.solution [IsAdicComplete (maximalIdeal O) O] {σ : Type} [Finite σ]
    (π : MvPowerSeries σ O →ₐ[O] R) (hz : ∀ i, π (X i) ∈ maximalIdeal R)
    (h : maximalIdeal R ≤ Ideal.span (Set.range fun i => π (X i)) ⊔ (maximalIdeal O).map (algebraMap O R) ⊔
      maximalIdeal R ^ 2) : Function.Surjective π := by
  classical
  haveI : IsHausdorff (maximalIdeal R) R := (IsCO.complete (O := O) (R := R)).toIsHausdorff
  set J : Ideal R := Ideal.span (Set.range fun i => π (X i)) with hJ
  have hJm : J ≤ maximalIdeal R := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hz i)
  have hOm : (maximalIdeal O).map (algebraMap O R) ≤ maximalIdeal R := by
    haveI := IsCO.isLocalHom (O := O) (R := R)
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha
    exact fun hu => ha (isUnit_of_map_unit _ _ hu)
  have hnak : maximalIdeal R ≤ J ⊔ (maximalIdeal O).map (algebraMap O R) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal R) (IsNoetherian.noetherian _)
      (maximalIdeal_le_jacobson _) ?_
    rw [smul_eq_mul, ← pow_two]
    exact h
  let f : O →+* R ⧸ J := (Ideal.Quotient.mk J).comp (algebraMap O R)
  have hjac : (maximalIdeal O).map f ≤ Ideal.jacobson ⊥ := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_jacobson_bot]
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hm : algebraMap O R a * y ∈ maximalIdeal R :=
      Ideal.mul_mem_right _ _ (hOm (Ideal.mem_map_of_mem _ ha))
    have hu : IsUnit (algebraMap O R a * y + 1) := by
      by_contra hn
      have h1 : (1 : R) ∈ maximalIdeal R := by
        have h2 := (IsLocalRing.mem_maximalIdeal _).mpr hn
        simpa using Ideal.sub_mem _ h2 hm
      exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    simpa [f] using hu.map (Ideal.Quotient.mk J)
  haveI : IsHausdorff ((maximalIdeal O).map f) (R ⧸ J) := IsHausdorff.of_le_jacobson _ _ hjac
  have hle : (J ⊔ (maximalIdeal O).map (algebraMap O R)).map (Ideal.Quotient.mk J) ≤
      (maximalIdeal O).map f := by
    rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_map]
  have hsurjO : Function.Surjective f := by
    apply surjective_of_mk_map_comp_surjective (I := maximalIdeal O) f
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := IsCO.res_surj (O := O) r
    refine ⟨a, ?_⟩
    simp only [RingHom.comp_apply]
    rw [Ideal.Quotient.eq]
    have hmem : algebraMap O R a - r ∈ maximalIdeal R := by
      simpa using neg_mem ha
    have h3 := hle (Ideal.mem_map_of_mem (Ideal.Quotient.mk J) (hnak hmem))
    simpa [f] using h3
  have hmapJ : (Ideal.span (Set.range (X : σ → MvPowerSeries σ O))).map (π : MvPowerSeries σ O →+* R) = J := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  haveI : IsHausdorff ((Ideal.span (Set.range (X : σ → MvPowerSeries σ O))).map
      (π : MvPowerSeries σ O →+* R)) R := by
    rw [hmapJ]
    exact GlobalTheory.NilpotentEval.isHausdorff_of_pow_le (K := maximalIdeal R) (N := 1) (by rw [pow_one]; exact hJm)
  have hs := surjective_of_mk_map_comp_surjective
    (I := Ideal.span (Set.range (X : σ → MvPowerSeries σ O))) (π : MvPowerSeries σ O →+* R) (by
      intro y
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨a, ha⟩ := hsurjO (Ideal.Quotient.mk J r)
      refine ⟨C a, ?_⟩
      simp only [RingHom.comp_apply]
      rw [Ideal.Quotient.eq, hmapJ]
      have h4 : algebraMap O R a - r ∈ J := by
        rw [← Ideal.Quotient.eq]
        simpa [f] using ha
      convert h4 using 2
      rw [show (C a : MvPowerSeries σ O) = algebraMap O _ a by simp [MvPowerSeries.algebraMap_apply]]
      exact π.commutes a)
  exact hs
end UpperTheory.V.UnitaryThreeInertia
