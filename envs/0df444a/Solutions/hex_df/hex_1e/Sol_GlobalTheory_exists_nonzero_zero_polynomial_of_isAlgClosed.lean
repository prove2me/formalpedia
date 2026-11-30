-- Prove2me | solution 1 for GlobalTheory.exists_nonzero_zero_polynomial_of_isAlgClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:21:20.430755+00:00
-- url     : https://prove2.me/submissions/60539111-eff7-4c88-a4e3-02a6383b5080

import Mathlib
import Definitions.hex_36.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroCommonZeroOfIsHomogeneousStatement
import Definitions.hex_8e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroZeroFormPolynomialIsAlgClosed
import Theorems.hex_93.hex_30.Thm_GlobalTheory_TsenCount_CoeffHom_sum
import Theorems.hex_d8.hex_bf.Thm_P2M_GlobalTheory_TsenCount_coeffHom_eval__9df7a831f0ab
import Theorems.hex_e9.hex_4b.Thm_GlobalTheory_TsenCount_natDegree_eval_le
import Theorems.hex_00.hex_da.Thm_P2M_GlobalTheory_T_exists_ne_zero_common_zero_of_isHomogeneous__8cb5b43e1925


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
open Polynomial TsenCount
namespace GlobalTheory
theorem _root_.solution (k : Type) [Field k] [IsAlgClosed k] (n d : ℕ)
    (f : MvPolynomial (Fin n) (Polynomial k)) (hf : f.IsHomogeneous d) (hd : 0 < d) (hn : d < n) :
    ∃ x : Fin n → Polynomial k, x ≠ 0 ∧ MvPolynomial.eval x f = 0 := by
  classical
  obtain ⟨D, hD⟩ : ∃ D, ∀ s ∈ f.support, (MvPolynomial.coeff s f).natDegree ≤ D :=
    ⟨f.support.sup fun s => (MvPolynomial.coeff s f).natDegree, fun s hs =>
      Finset.le_sup (f := fun s => (MvPolynomial.coeff s f).natDegree) hs⟩
  let y : Fin n → (MvPolynomial (Fin (n * (D + 1))) k)[X] := fun i =>
    ∑ m : Fin (D + 1), monomial (m : ℕ) (MvPolynomial.X (finProdFinEquiv (i, m)))
  have hy : ∀ i, CoeffHom 1 (y i) := fun i => CoeffHom.sum _ _ _ fun m _ j => by
    rw [coeff_monomial]
    split_ifs
    · exact MvPolynomial.isHomogeneous_X _ _
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  have hP := coeffHom_eval₂ hf y hy
  obtain ⟨c, hc0, hc⟩ := GlobalTheory.T.exists_ne_zero_common_zero_of_isHomogeneous' k (n * (D + 1)) (D + d * D + 1)
    (fun j => (MvPolynomial.eval₂ (mapRingHom MvPolynomial.C) y f).coeff j)
    (fun j => ⟨d, hd, hP j⟩) (by nlinarith)
  let x : Fin n → k[X] := fun i => (y i).map (MvPolynomial.eval c)
  have hx : ∀ i, x i = ∑ m : Fin (D + 1), monomial (m : ℕ) (c (finProdFinEquiv (i, m))) := fun i => by
    simp [x, y, Polynomial.map_sum]
  have hdeg : ∀ i, (x i).natDegree ≤ D := fun i => by
    rw [hx]
    exact natDegree_sum_le_of_forall_le _ _ fun m _ =>
      (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 m.2)
  have hev : MvPolynomial.eval x f =
      (MvPolynomial.eval₂ (mapRingHom MvPolynomial.C) y f).map (MvPolynomial.eval c) := by
    rw [← coe_mapRingHom, MvPolynomial.eval₂_comp_left, mapRingHom_comp]
    have : (MvPolynomial.eval c).comp (MvPolynomial.C : k →+* MvPolynomial (Fin (n * (D + 1))) k)
        = RingHom.id k := by ext; simp
    rw [this, mapRingHom_id]
    rfl
  refine ⟨x, fun h0 => hc0 ?_, ?_⟩
  · funext a
    obtain ⟨⟨i, m⟩, rfl⟩ := finProdFinEquiv.surjective a
    have h1 : (x i).coeff m = 0 := by rw [h0]; simp
    rw [hx, finsetSum_coeff, Finset.sum_eq_single m] at h1
    · simpa using h1
    · intro b _ hb
      rw [coeff_monomial, if_neg fun h => hb (Fin.ext h)]
    · simp
  · ext j
    rw [coeff_zero]
    by_cases hj : j < D + d * D + 1
    · rw [hev, coeff_map]
      exact hc ⟨j, hj⟩
    · exact coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_eval_le hf hD x hdeg) (by omega))
end GlobalTheory
