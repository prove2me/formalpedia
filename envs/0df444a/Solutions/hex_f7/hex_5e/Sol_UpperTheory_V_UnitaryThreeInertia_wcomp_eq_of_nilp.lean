-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.wcomp_eq_of_nilp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:14:58.223165+00:00
-- url     : https://prove2.me/submissions/5ecd0fb6-5b34-4333-b0a3-c3684d897466

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_25.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesEvalOfPowMem
import Definitions.hex_d8.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_WPresGen
import Theorems.hex_55.hex_9f.Thm_UpperTheory_V_UnitaryThreeInertia_aeval_weight
import Theorems.hex_bc.hex_46.Thm_UpperTheory_V_UnitaryThreeInertia_zpow_indep
import Theorems.hex_8b.hex_cf.Thm_GlobalTheory_algHom_sub_aeval_truncTotal_mem
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_a1.hex_61.Thm_UpperTheory_V_Alg_coeff_wcomp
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


section
noncomputable section
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
namespace UpperTheory.V.UnitaryThreeInertia
section CO
variable {O R : Type} [CommRing O] [IsLocalRing O] [CommRing R] [Algebra O R] [IsCO O R]
end CO
section Wt
variable {O : Type} [CommRing O] {σ : Type} [Finite σ] (w : σ → ℤ)
private theorem mvPolynomial_aeval_powerSeries_C {O A σ : Type} [CommRing O] [CommRing A] [Algebra O A] (z : σ → A)
    (p : MvPolynomial σ O) :
    MvPolynomial.aeval (fun i => PowerSeries.C (z i)) p = PowerSeries.C (MvPolynomial.aeval z p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [PowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]
end Wt
end UpperTheory.V.UnitaryThreeInertia
end
end

set_option autoImplicit false
noncomputable section
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia
variable {O : Type} [CommRing O] {σ : Type} [Finite σ] (w : σ → ℤ)
namespace UpperTheory.V.UnitaryThreeInertia
theorem _root_.solution {A : Type} [CommRing A] [Algebra O A] (J : Ideal A) {n : ℕ} (hJ : J ^ n ≤ ⊥)
    (t : (PowerSeries A)ˣ) (ht : (t : PowerSeries A) = PowerSeries.X + 1)
    (ψ : MvPowerSeries σ O →ₐ[O] A) (φ : MvPowerSeries σ O →ₐ[O] PowerSeries A) (hψ : ∀ i, ψ (X i) ∈ J)
    (h : ∀ i, φ (X i) = ((t ^ w i : (PowerSeries A)ˣ) : PowerSeries A) * PowerSeries.C (ψ (X i)))
    {j : ℤ} {G : MvPowerSeries σ O}
    (hG : φ G = ((t ^ j : (PowerSeries A)ˣ) : PowerSeries A) * PowerSeries.C (ψ G)) : ψ (wcomp O w j G) = ψ G := by
  classical
  have hJn : ∀ x ∈ J ^ n, x = 0 := fun x hx => by simpa using hJ hx
  have hψe : ∀ g, ψ g = MvPolynomial.aeval (fun i => ψ (X i)) (truncTotal n g) := by
    intro g
    exact sub_eq_zero.mp (hJn _ (GlobalTheory.algHom_sub_aeval_truncTotal_mem ψ hψ n g))
  set J' : Ideal (PowerSeries A) := J.map PowerSeries.C with hJ'
  have hφX : ∀ i, φ (X i) ∈ J' := fun i => by
    rw [h i]
    exact J'.mul_mem_left _ (Ideal.mem_map_of_mem _ (hψ i))
  have hJ'n : ∀ x ∈ J' ^ n, x = 0 := by
    intro x hx
    rw [hJ', ← Ideal.map_pow] at hx
    have h0 : (J ^ n).map (PowerSeries.C (R := A)) ≤ ⊥ := by
      rw [Ideal.map_le_iff_le_comap]
      intro y hy
      rw [hJn y hy]
      exact Ideal.zero_mem _
    simpa using h0 hx
  have hφe : ∀ g, φ g = MvPolynomial.aeval (fun i => φ (X i)) (truncTotal n g) := by
    intro g
    exact sub_eq_zero.mp (hJ'n _ (GlobalTheory.algHom_sub_aeval_truncTotal_mem φ hφX n g))
  set P := truncTotal n G with hP
  set K : Finset ℤ := insert j (P.support.image (Finsupp.weight w)) with hK
  let Pk : ℤ → MvPolynomial σ O := fun k => MvPolynomial.weightedHomogeneousComponent w k P
  have hsum : ∑ k ∈ K, Pk k = P := by
    ext d
    rw [MvPolynomial.coeff_sum]
    simp only [Pk, MvPolynomial.coeff_weightedHomogeneousComponent]
    rw [Finset.sum_ite_eq]
    split_ifs with hd
    · rfl
    · by_contra hne
      apply hd
      rw [hK]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, MvPolynomial.mem_support_iff.mpr (Ne.symm hne), rfl⟩)
  let c : ℤ → A := fun k => MvPolynomial.aeval (fun i => ψ (X i)) (Pk k)
  have hφk : ∀ k, MvPolynomial.aeval (fun i => φ (X i)) (Pk k) =
      ((t ^ k : (PowerSeries A)ˣ) : PowerSeries A) * PowerSeries.C (c k) := by
    intro k
    simp only [h]
    rw [aeval_weight w (fun i => PowerSeries.C (ψ (X i))) t k (Pk k), mvPolynomial_aeval_powerSeries_C]
    intro d hd
    simp only [Pk]
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_neg hd]
  have hψG : ψ G = ∑ k ∈ K, c k := by
    rw [hψe G, ← hP, ← hsum, map_sum]
  have hφG : φ G = ∑ k ∈ K, ((t ^ k : (PowerSeries A)ˣ) : PowerSeries A) * PowerSeries.C (c k) := by
    rw [hφe G, ← hP, ← hsum, map_sum]
    exact Finset.sum_congr rfl fun k _ => hφk k
  have hz : ∑ k ∈ K, ((t ^ k : (PowerSeries A)ˣ) : PowerSeries A) *
      PowerSeries.C (c k - if k = j then ψ G else 0) = 0 := by
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib]
    rw [← hφG, hG]
    rw [sub_eq_zero]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · intro hj
      exact absurd (Finset.mem_insert_self j _) hj
  have hb := zpow_indep t ht K _ hz
  have hcj : c j = ψ G := by
    have := hb j (Finset.mem_insert_self j _)
    simp at this
    exact sub_eq_zero.mp this
  have hwP : truncTotal n (wcomp O w j G) = Pk j := by
    ext d
    simp only [Pk, MvPolynomial.coeff_weightedHomogeneousComponent, coeff_truncTotal_eq_ite, coeff_wcomp, hP]
    split_ifs <;> rfl
  rw [hψe, hwP]
  exact hcj
end UpperTheory.V.UnitaryThreeInertia
