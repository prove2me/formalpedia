-- Prove2me | solution 1 for Gp91.GlobalTheory.SupTau.tau_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:46:15.241218+00:00
-- url     : https://prove2.me/submissions/4b05ca1d-071e-4917-9cc6-59a8c0e7fc0b

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_51.hex_9a.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_ImportsBisTer
import Definitions.hex_87.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselDatumBothSidesAreSidesStatement
import Definitions.hex_19.hex_ce.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FamilySetupMomentClosureStatement
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_d3.hex_f3.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_HsqNonneg
import Theorems.hex_b6.hex_b5.Thm_GlobalTheory_besselSide_of_isType
import Theorems.hex_ec.hex_58.Thm_Gp91_GlobalTheory_SupTau_arith
import Theorems.hex_9b.hex_ff.Thm_Gp91_GlobalTheory_SupTau_hsq_nonneg
import Theorems.hex_81.hex_77.Thm_Gp91_GlobalTheory_T_wedge_raising_scalar_sq_mul_degree_ratio_le
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open Gp91.GlobalTheory Gp91.GlobalTheory.SupTau
theorem solution : HypsG → ∀ (P : M.Par) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (p : KB.Pl P Wp Wq) (lam : Fin (2 * P.r + P.k + 1) → ℝ) (b bv ga h : ℝ) (q0 : ℕ) (R : (Fin (2 * P.r + P.k + 1) → ℤ) → Rep P.k P.r) (l : ∀ ν, (R ν).H → Wp) (l' : ∀ ν, (R ν).H → Wq) (dg : (Fin (2 * P.r + P.k + 1) → ℤ) → ℝ) (s : (Fin (2 * P.r + P.k + 1) → ℤ) → ℂ) (J : (Fin (2 * P.r + P.k + 1) → ℤ) → B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (tau : (Fin (2 * P.r + P.k + 1) → ℤ) → Finset (Fin (2 * P.r + P.k + 1)) → ℂ), Num P.k P.r lam P.u b bv ga h q0 → Num P.k P.r lam P.u' b bv ga h q0 → SupG p lam q0 R l l' dg s J tau → ∀ ν, n1 ν + (P.r + 1) * (P.r + 2) ≤ q0 → ∀ I : Finset (Fin (2 * P.r + P.k + 1)), I.card = P.r + 1 → ‖tau ν I‖ ≤ Real.sqrt (Hsq P.r P.T b * Hsq P.r P.T' b) ^ (P.r + 1) := by
  intro hG P Wp Wq _ _ _ _ _ _ p lam b bv ga h q0 R l l' dg s J tau hN hN' hS ν hν I hI
  by_cases hJ : J ν = 0 ∨ J (ν + eZ I) = 0
  · rw [hS.tau_zero ν I hJ, norm_zero]
    exact pow_nonneg (Real.sqrt_nonneg _) _
  · obtain ⟨hJ1, hJ2⟩ := not_or.mp hJ
    obtain ⟨io, pr, ep, hT, hall⟩ := hS.tau_eq ν hν
    obtain ⟨κ, κ', hκ, hκ', htau⟩ := hall ⟨I, hI⟩ hJ1 hJ2
    have hκbb : ‖κ‖ ^ 2 * dg ν / dg (ν + eZ I) ≤ Hsq P.r P.T b ^ (P.r + 1) ∧
        ‖κ'‖ ^ 2 * dg ν / dg (ν + eZ I) ≤ Hsq P.r P.T' b ^ (P.r + 1) ∧
        0 < dg ν ∧ 0 < dg (ν + eZ I) ∧ ‖s ν‖ = dg ν ∧ ‖s (ν + eZ I)‖ = dg (ν + eZ I) := by
      haveI : CompleteSpace Wp := FiniteDimensional.complete ℂ Wp
      haveI : CompleteSpace Wq := FiniteDimensional.complete ℂ Wq
      have hz1 : n1 ν ≤ q0 ∧ NzOn (R ν) (l ν) ∧ NzOn (R ν) (l' ν) := by
        by_contra hc
        exact hJ1 (hS.zero ν hc)
      have hz2 : n1 (ν + eZ I) ≤ q0 ∧ NzOn (R (ν + eZ I)) (l (ν + eZ I)) ∧
          NzOn (R (ν + eZ I)) (l' (ν + eZ I)) := by
        by_contra hc
        exact hJ2 (hS.zero (ν + eZ I) hc)
      have hd1 : 0 < dg ν := (hS.left ν hz1.1).2.1
      have hd2 : 0 < dg (ν + eZ I) := (hS.left (ν + eZ I) hz2.1).2.1
      have hs1 : ‖s ν‖ = dg ν := (hS.coef ν hz1.1 hz1.2.1 hz1.2.2).2
      have hs2 : ‖s (ν + eZ I)‖ = dg (ν + eZ I) := (hS.coef (ν + eZ I) hz2.1 hz2.2.1 hz2.2.2).2
      have hPl := p.hP
      obtain ⟨νq, hνq⟩ := besselSide_of_isType P.k P.r Wp p.T.base.z p.T.base.π P.u p.T.base.μW p.T.base.μN
        p.T.base.μG hN.1 p.T.base.z_mem p.T.base.T_pos p.T.base.haarW p.T.base.haarN p.T.base.haarG
        hPl.2.2.2.2.2.1
      obtain ⟨νq', hνq'⟩ := besselSide_of_isType P.k P.r Wq p.T.base.z' p.T.base.π' P.u' p.T.base.μW'
        p.T.base.μN p.T.base.μG hN'.1 p.T.base.z'_mem p.T.base.T'_pos p.T.base.haarW' p.T.base.haarN
        p.T.base.haarG hPl.2.2.2.2.2.2
      have hb1 := Gp91.GlobalTheory.T.wedge_raising_scalar_sq_mul_degree_ratio_le hG P.k P.r Wp lam P.u b bv ga h q0 p.T.base.z p.T.base.π p.T.base.μW
        p.T.base.μN p.T.base.μG νq R l dg ⟨hN, hS.fam, hνq, hS.left⟩ ν hν io pr ep hT hz1.2.1 ⟨I, hI⟩ κ hz2.2.1 hκ
      have hb2 := Gp91.GlobalTheory.T.wedge_raising_scalar_sq_mul_degree_ratio_le hG P.k P.r Wq lam P.u' b bv ga h q0 p.T.base.z' p.T.base.π' p.T.base.μW'
        p.T.base.μN p.T.base.μG νq' R l' dg ⟨hN', hS.fam, hνq', hS.right⟩ ν hν io pr ep hT hz1.2.2 ⟨I, hI⟩ κ' hz2.2.2 hκ'
      rw [hPl.2.2.2.1] at hb1
      rw [hPl.2.2.2.2.1] at hb2
      exact ⟨hb1, hb2, hd1, hd2, hs1, hs2⟩
    obtain ⟨hκb, hκb', hd1, hd2, hs1, hs2⟩ := hκbb
    have htau' : tau ν I = ↑(ep ⟨I, hI⟩) * κ' * star κ * s ν / s (ν + eZ I) := htau
    obtain ⟨-, hep, -, -⟩ := hT
    have hepn : ‖((ep ⟨I, hI⟩ : ℝ) : ℂ)‖ = 1 := by
      rcases hep ⟨I, hI⟩ with h1 | h1 <;> simp [h1]
    rw [htau', norm_div, norm_mul, norm_mul, norm_mul, hepn, norm_star, hs1, hs2, one_mul]
    exact arith ‖κ‖ ‖κ'‖ (dg ν) (dg (ν + eZ I)) (Hsq P.r P.T b) (Hsq P.r P.T' b) (P.r + 1) (norm_nonneg _)
      (norm_nonneg _) hd1 hd2 (hsq_nonneg _ _ _) (hsq_nonneg _ _ _) hκb hκb'
