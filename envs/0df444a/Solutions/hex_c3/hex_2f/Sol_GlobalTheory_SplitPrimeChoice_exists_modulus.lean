-- Prove2me | solution 1 for GlobalTheory.SplitPrimeChoice.exists_modulus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:30:49.716765+00:00
-- url     : https://prove2.me/submissions/85539856-ddc4-4ea1-b15c-9bd996431459

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_14.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplZeta_63546cc11c238c13
import Definitions.hex_3d.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplChi_835b5c3e5944dd1c
import Definitions.hex_51.hex_30.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LogDerOne_a1ce1da79bfc3842
import Definitions.hex_5d.hex_26.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ZeroCount_7adbd364936f9fe0
import Definitions.hex_b4.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsExcRat_5b5b692fee064c30
import Definitions.hex_df.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__PageThm_f2e9c9300440fc89
import Definitions.hex_84.hex_90.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__Jutila_fbdb89691f60b7b2
import Definitions.hex_20.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BadCharsCountOfDensity
import Definitions.hex_5d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GChiApproximationSumStatement
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardPrimesResidueGeRpow
import Definitions.hex_88.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicativeWeightPrimeSumStatement
import Definitions.hex_6b.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KroneckerTwoNegEqJacobiSymTwo
import Definitions.hex_c6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfEqOnCoprime
import Definitions.hex_15.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeSevenModSixteenGood
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_32.hex_62.Thm_GlobalTheory_QuadPrim_IsPrimQuad_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SplitPrimeChoice
namespace GlobalTheory.SplitPrimeChoice
theorem _root_.solution (n q : ℕ) (hq : q.Prime) (hq2 : q % 2 = 1) :
    ∃ M : ℕ, M % 2 = 1 ∧ q ∣ M ∧ (∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ n → p ∣ M) ∧
      (∀ p : ℕ, p.Prime → p ∣ M → p ≤ n ∨ p = q) ∧ M ≤ q * 4 ^ n := by
  set S := (range (n + 1)).filter (fun p => p.Prime ∧ p ≠ 2) with hS
  refine ⟨q * ∏ p ∈ S, p, ?_, dvd_mul_right _ _, ?_, ?_, ?_⟩
  · rw [← Nat.odd_iff] at hq2 ⊢
    refine hq2.mul (Finset.prod_induction _ Odd (fun a b => Odd.mul) odd_one ?_)
    intro p hp
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hp
    exact h1.odd_of_ne_two h2
  · intro p hp h2 hn
    exact (dvd_prod_of_mem (fun p => p) (mem_filter.2 ⟨mem_range.2 (by omega), hp, h2⟩)).mul_left q
  · intro p hp hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp hq).1 h)
    · obtain ⟨r, hr, hpr⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
      obtain ⟨h0, h1, -⟩ := mem_filter.1 hr
      have := (Nat.prime_dvd_prime_iff_eq hp h1).1 hpr
      have := mem_range.1 h0
      exact Or.inl (by omega)
  · refine Nat.mul_le_mul_left q (le_trans ?_ (primorial_le_four_pow n))
    refine Nat.le_of_dvd (primorial_pos n) (prod_dvd_prod_of_subset _ _ _ ?_)
    intro p hp
    obtain ⟨h0, h1, -⟩ := mem_filter.1 hp
    exact mem_filter.2 ⟨h0, h1⟩
end GlobalTheory.SplitPrimeChoice
