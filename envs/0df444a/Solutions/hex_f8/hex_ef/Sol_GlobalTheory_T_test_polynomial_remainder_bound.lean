-- Prove2me | solution 1 for GlobalTheory.T.test_polynomial_remainder_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:14:56.137681+00:00
-- url     : https://prove2.me/submissions/e51265c5-0b5e-49ee-9cd8-8467ba074e69

import Mathlib
import Definitions.hex_dc.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialRemainderBound
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_69.hex_df.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialRemainderBoundStatement
import Theorems.hex_10.hex_d4.Thm_GlobalTheory_CompanionTheory_Ar_Top_TestRest_fib_sg
import Theorems.hex_0a.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_Top_TestRest_flagI_rl
import Theorems.hex_ab.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_Top_TestRest_isFlag
import Theorems.hex_ba.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_Top_TestRest_lie_eq
import Theorems.hex_ac.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_Top_TestRest_mu_eq
import Theorems.hex_b3.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Top_TestRest_psumAt_eq
import Theorems.hex_bd.hex_da.Thm_GlobalTheory_T_remainder_term_summable
import Theorems.hex_ff.hex_c6.Thm_GlobalTheory_T_test_polynomial_shift_total
import Theorems.hex_ba.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestBound_full_9b54a3883cda
import Theorems.hex_e7.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestBound_imp_418d1793129e
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke
namespace GlobalTheory.CompanionTheory.Ar.Top.TestRest
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {j k : ℕ}
theorem finite_bound [Nonempty Ψ] (hj : 1 ≤ j) (hk : 1 ≤ k) (frob : ℕ → Ψ → ℕ → Ψ ⊕ Ψ) (B₀ : ℕ)
    (Q : Ψ → ℕ → RP Ψ (j + k)) (hB : 4 * Fintype.card Ψ * (j + k) ^ 2 ≤ B₀)
    (hQ : IsDecomp (testPoly j) Q) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ B₀ < p) :
    |∑ p ∈ S, ∑ τ, ∑ m ∈ Finset.Icc 1 (j + k), restTerm j p (frob p τ) m (Q τ m)| ≤
      1.6 * (((dimX Ψ (j + k) j : ℝ) + 1) * testDeg Ψ (j + k) j) := by
  let e : Ψ ≃ Fin (Fintype.card Ψ) := Fintype.equivFin Ψ
  have hf1 : 1 ≤ Fintype.card Ψ := Fintype.card_pos
  let bot : Bool := decide (k ≤ j)
  have hsmall : RestTerms.IsSmallBlock j k bot := by
    refine ⟨fun h => by simpa [bot] using h, fun h => ?_⟩
    have : ¬ k ≤ j := by simpa [bot] using h
    omega
  obtain ⟨ε, hε, hfib⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      RestTerms.fibClass (Fintype.card Ψ) j k bot = ε • rl e j k (fibClass j) := by
    rcases fib_sg (j := j) (k := k) e bot with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_smul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h, neg_smul, one_smul]⟩
  have hmu := mu_eq (j := j) (k := k) e bot rfl
  have hn : RestTerms.nDim (Fintype.card Ψ) j k = dimX Ψ (j + k) j := by
    have : j + k - j = k := by omega
    simp only [RestTerms.nDim, dimX, this, mul_assoc]
  have hrest : RestTerms.restPoly (Fintype.card Ψ) j k bot = ε • rl e j k (testPoly j) := by
    unfold RestTerms.restPoly testPoly
    rw [hmu, hfib, hn, map_mul, map_pow, mul_smul_comm]
  have hdeg : RestTerms.degPoly (Fintype.card Ψ) j k bot =
      ε • rl e j k (muSmall j ^ dimX Ψ (j + k) j * fibClass j) := by
    unfold RestTerms.degPoly
    rw [hmu, hfib, hn, map_mul, map_pow, mul_smul_comm]
  let Q' : Fin (Fintype.card Ψ) → ℕ → RestTerms.Roots (Fintype.card Ψ) j k :=
    fun τ m => ε • rl e j k (Q (e.symm τ) m)
  have hdec : RestTerms.IsPsumDecomp (Fintype.card Ψ) j k
      (RestTerms.restPoly (Fintype.card Ψ) j k bot) Q' := by
    refine ⟨fun τ m h1 h2 => ?_, ?_⟩
    · have h := (hQ.1 (e.symm τ) m h1 h2).rename_isHomogeneous
        (f := fun x : Ψ × Fin (j + k) => (e x.1, x.2))
      have h3 := (isHomogeneous_C (Fin (Fintype.card Ψ) × Fin (j + k)) ε).mul h
      rw [zero_add] at h3
      simp only [Q', smul_eq_C_mul]
      exact h3
    · rw [hrest, hQ.2, (Equiv.sum_comp e _).symm]
      simp only [Q', map_sum, Finset.smul_sum, map_mul, Equiv.symm_apply_apply, psumAt_eq,
        mul_smul_comm]
  let σ : ℕ → ℕ → Fin (Fintype.card Ψ) → Fin (Fintype.card Ψ) × Bool :=
    fun p n τ => conv e (frob p (e.symm τ) (n - 1))
  have hat : ∀ p, RestTerms.restAt (Fintype.card Ψ) j k (flagI e j k) 1 σ Q' p =
      ε * ∑ τ, ∑ m ∈ Finset.Icc 1 (j + k), restTerm j p (frob p τ) m (Q τ m) := by
    intro p
    have hterm : ∀ (τ : Ψ) (m n : ℕ), RestTerms.restTerm (Fintype.card Ψ) j k (flagI e j k) σ Q' p (e τ) m n =
        ε * (((p : ℝ) ^ ((n + 1) * m))⁻¹ * m * degFl (pLie j (m - 1) (frob p τ n) * Q τ m)) := by
      intro τ m n
      unfold RestTerms.restTerm
      simp only [σ, Q', Equiv.symm_apply_apply, Nat.add_sub_cancel, lie_eq, mul_smul_comm,
        ← map_mul, map_smul, flagI_rl, smul_eq_mul]
      ring
    have hin : ∀ (τ : Ψ) (m : ℕ),
        ∑' n, RestTerms.restTerm (Fintype.card Ψ) j k (flagI e j k) σ Q' p (e τ) m n =
          ε * (m * ∑' n : ℕ, ((p : ℝ) ^ m)⁻¹ ^ (n + 1) * degFl (pLie j (m - 1) (frob p τ n) * Q τ m)) := by
      intro τ m
      simp_rw [hterm]
      rw [tsum_mul_left]
      congr 1
      refine Eq.trans (tsum_congr fun n => ?_) (tsum_mul_left (a := (m : ℝ)))
      rw [inv_pow, ← pow_mul, mul_comm m (n + 1)]
      ring
    have hsub : ∀ τ : Ψ, ∑ m ∈ Finset.Icc 1 (j + k), restTerm j p (frob p τ) m (Q τ m) =
        ∑ m ∈ Finset.Icc 2 (j + k), Real.log p *
          (m * ∑' n : ℕ, ((p : ℝ) ^ m)⁻¹ ^ (n + 1) * degFl (pLie j (m - 1) (frob p τ n) * Q τ m)) := by
      intro τ
      have h := Finset.sum_subset (s₁ := Finset.Icc 2 (j + k)) (s₂ := Finset.Icc 1 (j + k))
        (f := fun m => restTerm j p (frob p τ) m (Q τ m))
        (fun x hx => by
          rw [Finset.mem_Icc] at hx ⊢
          omega)
        (fun x hx hnx => by
          rw [Finset.mem_Icc] at hx hnx
          unfold restTerm
          rw [if_neg (by omega)])
      rw [← h]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      unfold restTerm
      rw [if_pos hm.1, mul_assoc]
    unfold RestTerms.restAt
    rw [(Equiv.sum_comp e _).symm]
    simp only [hin, hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  have htsum : ∀ g : ℕ → ℝ,
      ∑' p : RestTerms.primesOver (↑S : Set ℕ) (B₀ : ℝ), g p.1 = ∑ p ∈ S, g p := by
    intro g
    let e2 : RestTerms.primesOver (↑S : Set ℕ) (B₀ : ℝ) ≃ {p // p ∈ S} :=
      { toFun := fun p => ⟨p.1, by simpa using p.2.1⟩
        invFun := fun p => ⟨p.1, by simpa using p.2, (hS _ p.2).1, by exact_mod_cast (hS _ p.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Finset.tsum_subtype S g]
    exact e2.tsum_eq (fun p => g p.1)
  have hB' : 4 * ((Fintype.card Ψ : ℕ) : ℝ) * ((j + k : ℕ) : ℝ) ^ 2 ≤ (B₀ : ℝ) := by
    exact_mod_cast hB
  have hmain := (GroundTheory.Heights₂.Heights.RestTerms.RestBound.imp
    GroundTheory.Heights₂.Heights.RestTerms.RestBound.full (Fintype.card Ψ) j k hf1 hj hk bot hsmall
    (flagI e j k) (isFlag e rfl) 1 one_pos (↑S) (fun p hp => (hS p hp).1) (B₀ : ℝ) hB' σ Q' hdec).2
  rw [htsum (RestTerms.restAt (Fintype.card Ψ) j k (flagI e j k) 1 σ Q')] at hmain
  simp only [hat] at hmain
  have hI : flagI e j k (RestTerms.degPoly (Fintype.card Ψ) j k bot) = ε * testDeg Ψ (j + k) j := by
    rw [hdeg, map_smul, flagI_rl]
    rfl
  have hpos : 0 < testDeg Ψ (j + k) j := (GlobalTheory.T.test_polynomial_shift_total Ψ (j + k) j hj (by omega)).2.1
  have habs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  rw [← Finset.mul_sum, abs_mul, habs, one_mul, hI, abs_mul, habs, one_mul, abs_of_pos hpos, hn] at hmain
  calc _ ≤ _ := hmain
    _ = _ := by ring
end GlobalTheory.CompanionTheory.Ar.Top.TestRest
end
end
section
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke
namespace GlobalTheory.CompanionTheory.Ar.Top
theorem testRest_bound : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (j : ℕ) (bad : Finset ℕ) (frob : ℕ → Ψ → ℕ → Ψ ⊕ Ψ) (B₀ : ℕ) (Q : Ψ → ℕ → RP Ψ N), 1 ≤ j → j < N → 4 * Fintype.card Ψ * N ^ 2 ≤ B₀ → IsDecomp (testPoly j) Q → |∑ τ, ∑ k ∈ Finset.Icc 1 N, restSum j bad frob B₀ τ k (Q τ k)| ≤ 1.6 * (((dimX Ψ N j : ℝ) + 1) * testDeg Ψ N j) := by
  intro Ψ _ _ N j bad frob B₀ Q hj hjN hB hQ
  obtain ⟨k, rfl⟩ : ∃ k, N = j + k := ⟨N - j, by omega⟩
  have hk : 1 ≤ k := by omega
  have hJ : 0 < testDeg Ψ (j + k) j := (GlobalTheory.T.test_polynomial_shift_total Ψ (j + k) j hj hjN).2.1
  rcases isEmpty_or_nonempty Ψ with hΨ | hΨ
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, abs_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) hJ.le)
  have hlim : Tendsto (fun B : ℕ => ∑ τ, ∑ m ∈ Finset.Icc 1 (j + k),
      ∑ p ∈ (Finset.Ioc B₀ B).filter (fun p => p.Prime ∧ p ∉ bad), restTerm j p (frob p τ) m (Q τ m))
      atTop (𝓝 (∑ τ, ∑ m ∈ Finset.Icc 1 (j + k), restSum j bad frob B₀ τ m (Q τ m))) :=
    tendsto_finset_sum _ fun τ _ => tendsto_finset_sum _ fun m _ =>
      (GlobalTheory.T.remainder_term_summable Ψ (j + k) j bad frob τ m (Q τ m)).2 B₀
  refine le_of_tendsto hlim.abs (Eventually.of_forall fun B => ?_)
  have h := TestRest.finite_bound hj hk frob B₀ Q hB hQ
    ((Finset.Ioc B₀ B).filter (fun p => p.Prime ∧ p ∉ bad))
    (fun p hp => by
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp
      exact ⟨hp.2.1, hp.1.1⟩)
  have h2 : ∑ p ∈ (Finset.Ioc B₀ B).filter (fun p => p.Prime ∧ p ∉ bad), ∑ τ,
      ∑ m ∈ Finset.Icc 1 (j + k), restTerm j p (frob p τ) m (Q τ m) =
      ∑ τ, ∑ m ∈ Finset.Icc 1 (j + k),
        ∑ p ∈ (Finset.Ioc B₀ B).filter (fun p => p.Prime ∧ p ∉ bad), restTerm j p (frob p τ) m (Q τ m) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun τ _ => Finset.sum_comm
  rwa [h2] at h
end GlobalTheory.CompanionTheory.Ar.Top
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
set_option maxHeartbeats 1000000
theorem solution : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (j : ℕ) (bad : Finset ℕ) (frob : ℕ → Ψ → ℕ → Ψ ⊕ Ψ) (B₀ : ℕ) (Q : Ψ → ℕ → RP Ψ N), 1 ≤ j → j < N → 4 * Fintype.card Ψ * N ^ 2 ≤ B₀ → IsDecomp (testPoly j) Q → |∑ τ, ∑ k ∈ Finset.Icc 1 N, restSum j bad frob B₀ τ k (Q τ k)| ≤ 1.6 * (((dimX Ψ N j : ℝ) + 1) * testDeg Ψ N j) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Top.testRest_bound | exact GlobalTheory.CompanionTheory.Ar.Top.testRest_bound | (intros; apply GlobalTheory.CompanionTheory.Ar.Top.testRest_bound <;> assumption)
