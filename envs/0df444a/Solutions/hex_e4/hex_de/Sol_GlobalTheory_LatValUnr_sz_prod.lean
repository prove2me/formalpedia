-- Prove2me | solution 1 for GlobalTheory.LatValUnr.sz_prod
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T01:45:37.379294+00:00
-- url     : https://prove2.me/submissions/23ed8df8-cbb9-4be1-98f4-926c5eb851f0

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_73.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerIntegralValuationLowerBoundIffForallEmbeddiStatement
import Definitions.hex_1a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotDvdDiscrIffRamificationIdx
import Definitions.hex_fd.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeValueIntegralityUnramifiedOfJetIntegralit
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory GlobalTheory.LatValUnr
variable {l : ℕ} [hl : Fact l.Prime] {lam : algebraicClosure ℚ ℂ →+* ℂ_[l]}
theorem solution {ι : Type} (s : Finset ι) (r : ι → ℝ) (x : ι → ℂ) (h : ∀ i ∈ s, Sz l lam (r i) (x i)) :
    Sz l lam (∑ i ∈ s, r i) (∏ i ∈ s, x i) := by
  classical
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using one_mem (algebraicClosure ℚ ℂ), ?_⟩
    have e : (⟨∏ i ∈ (∅ : Finset ι), x i, by simpa using one_mem (algebraicClosure ℚ ℂ)⟩ : algebraicClosure ℚ ℂ) = 1 := by
      apply Subtype.ext; simp
    rw [e, map_one, norm_one, Finset.sum_empty, Real.rpow_zero]
  | insert a s ha ih =>
    obtain ⟨hm1, hle1⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨hm2, hle2⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hm : (∏ i ∈ insert a s, x i) ∈ algebraicClosure ℚ ℂ := by
      rw [Finset.prod_insert ha]; exact mul_mem hm1 hm2
    refine ⟨hm, ?_⟩
    have e : (⟨∏ i ∈ insert a s, x i, hm⟩ : algebraicClosure ℚ ℂ) = ⟨x a, hm1⟩ * ⟨∏ i ∈ s, x i, hm2⟩ := by
      apply Subtype.ext; simp [Finset.prod_insert ha]
    rw [e, map_mul, norm_mul, Finset.sum_insert ha, Real.rpow_add hl0]
    exact mul_le_mul hle1 hle2 (norm_nonneg _) (Real.rpow_nonneg hl0.le _)
