-- Prove2me | solution 1 for GlobalTheory.EtC.GalSec.Tens.lem_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:44:09.583582+00:00
-- url     : https://prove2.me/submissions/87127f33-896f-49e0-9b91-58d92b5299c8

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_67.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantApply
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdSubConjEqZero
import Definitions.hex_ee.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisLocallyConstantTupleRingTensorPowerUnivers
import Theorems.hex_c1.hex_48.Thm_GlobalTheory_EtC_GalSec_Tens_idem_spec
import Theorems.hex_3a.hex_61.Thm_GlobalTheory_EtC_GalSec_Tens_prod_sub_conj_eq_zero
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory.EtC.GalSec
private theorem exists_unitary_diagonal_of_isHermitian {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
    {B : Type} [CommRing B] (g₀ σ' : Ω →+* B)
    (h : σ'.comp (algebraMap K Ω) = g₀.comp (algebraMap K Ω)) (θ : Ω) :
    CompleteOrthogonalIdempotents (Tens.idem (K := K) g₀ θ (σ' θ)) ∧
      (∀ s : Tens.conj K Ω θ, σ' θ * Tens.idem (K := K) g₀ θ (σ' θ) s = g₀ s * Tens.idem (K := K) g₀ θ (σ' θ) s) ∧
      σ' θ = ∑ s : Tens.conj K Ω θ, g₀ s * Tens.idem (K := K) g₀ θ (σ' θ) s :=
  Tens.idem_spec (K := K) g₀ θ (σ' θ) (Tens.prod_sub_conj_eq_zero (K := K) g₀ σ' h θ)
private theorem sum_pi_prod_eq_prod_sum {ι κ R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [CommSemiring R]
    (f : ι → κ → R) : ∑ t : ι → κ, ∏ i, f i (t i) = ∏ i, ∑ s, f i s := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
private theorem sum_prod_tens_idem {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
    {B : Type} [CommRing B] {k : ℕ} (g₀ : Ω →+* B) (gs : Fin k → (Ω →+* B))
    (hgs : ∀ i, (gs i).comp (algebraMap K Ω) = g₀.comp (algebraMap K Ω)) (θ : Ω) :
    ∑ t : Fin k → Tens.conj K Ω θ, ∏ i, Tens.idem (K := K) g₀ θ (gs i θ) (t i) = 1 := by
  rw [sum_pi_prod_eq_prod_sum]
  exact Finset.prod_eq_one fun i _ => (exists_unitary_diagonal_of_isHermitian g₀ (gs i) (hgs i) θ).1.complete
private theorem prod_tens_idem_mul {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
    {B : Type} [CommRing B] {k : ℕ} (g₀ : Ω →+* B) (gs : Fin k → (Ω →+* B))
    (hgs : ∀ i, (gs i).comp (algebraMap K Ω) = g₀.comp (algebraMap K Ω)) (θ : Ω)
    [DecidableEq (Tens.conj K Ω θ)] (t s : Fin k → Tens.conj K Ω θ) :
    (∏ i, Tens.idem (K := K) g₀ θ (gs i θ) (t i)) * (∏ i, Tens.idem (K := K) g₀ θ (gs i θ) (s i)) =
      if t = s then ∏ i, Tens.idem (K := K) g₀ θ (gs i θ) (t i) else 0 := by
  rw [← Finset.prod_mul_distrib]
  by_cases hts : t = s
  · subst hts
    rw [if_pos rfl]
    exact Finset.prod_congr rfl fun i _ => ((exists_unitary_diagonal_of_isHermitian g₀ (gs i) (hgs i) θ).1.idem (t i)).eq
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hts
    rw [if_neg hts]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [(exists_unitary_diagonal_of_isHermitian g₀ (gs i) (hgs i) θ).1.toOrthogonalIdempotents.mul_eq (t i) (s i), if_neg hi]
namespace GlobalTheory.EtC.GalSec.Tens
end GlobalTheory.EtC.GalSec.Tens
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory.EtC.GalSec
namespace GlobalTheory.EtC.GalSec.Tens
theorem _root_.solution : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] (B : Type) [CommRing B] (k : ℕ) (g₀ : Ω →+* B) (gs : Fin k → (Ω →+* B)), (∀ i, (gs i).comp (algebraMap K Ω) = g₀.comp (algebraMap K Ω)) → ∀ θ : Ω, ∃ v : GlobalTheory.EtC.GalSec.LCRing K Ω k →+* B, ∀ φ, v φ = GlobalTheory.EtC.GalSec.Tens.lev g₀ gs θ φ := by
  intro K Ω _ _ _ _ B _ k g₀ gs hgs θ
  classical
  refine ⟨{ toFun := fun φ => Tens.lev g₀ gs θ φ, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, fun φ => rfl⟩
  · simp only [Tens.lev, LocallyConstant.coe_one, Pi.one_apply, map_one, one_mul]
    exact sum_prod_tens_idem g₀ gs hgs θ
  · intro φ ψ
    simp only [Tens.lev, LocallyConstant.coe_mul, Pi.mul_apply, map_mul]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_congr rfl fun s _ => by rw [mul_mul_mul_comm, prod_tens_idem_mul g₀ gs hgs θ]]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · simp [Tens.lev]
  · intro φ ψ
    simp only [Tens.lev, LocallyConstant.coe_add, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
end GlobalTheory.EtC.GalSec.Tens
