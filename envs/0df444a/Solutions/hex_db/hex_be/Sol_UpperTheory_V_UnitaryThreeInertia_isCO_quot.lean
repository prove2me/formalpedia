-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.isCO_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:52:42.162491+00:00
-- url     : https://prove2.me/submissions/885702c2-7049-4e79-be40-a06e834dc8df

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_25.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesEvalOfPowMem
import Definitions.hex_d8.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_WPresGen
import Theorems.hex_b7.hex_52.Thm_UpperTheory_V_UnitaryThreeInertia_isAdicComplete_of_pow_le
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
theorem _root_.solution (I : Ideal R) (hI : I ≤ maximalIdeal R) {n : ℕ} (hn : maximalIdeal R ^ n ≤ I) :
    ∃ _ : IsCO O (R ⧸ I), maximalIdeal (R ⧸ I) ^ n ≤ ⊥ := by
  have hIt : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hI
  haveI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hIt
  haveI : IsLocalRing (R ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hmap : (maximalIdeal R).map (Ideal.Quotient.mk I) ≤ maximalIdeal (R ⧸ I) := by
    refine IsLocalRing.le_maximalIdeal ?_
    intro htop
    have h1 : (1 : R ⧸ I) ∈ (maximalIdeal R).map (Ideal.Quotient.mk I) := by
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨y, hy, hy1⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h1
    rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at hy1
    have h2 : y - 1 ∈ maximalIdeal R := hI hy1
    have h3 : (1 : R) ∈ maximalIdeal R := by
      have := Ideal.sub_mem _ hy h2
      simpa using this
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 h3)
  have hback : maximalIdeal (R ⧸ I) ≤ (maximalIdeal R).map (Ideal.Quotient.mk I) := by
    intro y hy
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine Ideal.mem_map_of_mem _ ?_
    by_contra hr
    have hu : IsUnit r := by
      by_contra hu
      exact hr ((IsLocalRing.mem_maximalIdeal r).2 hu)
    exact (IsLocalRing.mem_maximalIdeal _).1 hy (hu.map _)
  have hpow : maximalIdeal (R ⧸ I) ^ n ≤ ⊥ := by
    calc maximalIdeal (R ⧸ I) ^ n ≤ ((maximalIdeal R).map (Ideal.Quotient.mk I)) ^ n := Ideal.pow_right_mono hback n
      _ = (maximalIdeal R ^ n).map (Ideal.Quotient.mk I) := (Ideal.map_pow _ _ _).symm
      _ ≤ ⊥ := by
        rw [Ideal.map_le_iff_le_comap]
        intro y hy
        rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
        exact hn hy
  refine ⟨{ complete := ?_, isLocalHom := ?_, res_surj := ?_ }, hpow⟩
  · exact isAdicComplete_of_pow_le (K := ⊥) hpow bot_le
  · haveI := IsCO.isLocalHom (O := O) (R := R)
    refine ⟨fun a ha => ?_⟩
    have hu : IsUnit (algebraMap O R a) := by
      by_contra hu
      have hm : algebraMap O R a ∈ maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).2 hu
      have := hmap (Ideal.mem_map_of_mem (Ideal.Quotient.mk I) hm)
      rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply] at this
      exact (IsLocalRing.mem_maximalIdeal _).1 this ha
    exact isUnit_of_map_unit (algebraMap O R) a hu
  · intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := IsCO.res_surj (O := O) r
    refine ⟨a, ?_⟩
    have := hmap (Ideal.mem_map_of_mem (Ideal.Quotient.mk I) ha)
    rwa [map_sub, ← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply] at this
end UpperTheory.V.UnitaryThreeInertia
