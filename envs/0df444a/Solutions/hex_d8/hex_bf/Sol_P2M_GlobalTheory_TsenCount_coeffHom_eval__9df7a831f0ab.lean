-- Prove2me | solution 1 for P2M_GlobalTheory_TsenCount_coeffHom_eval__9df7a831f0ab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:53:49.711876+00:00
-- url     : https://prove2.me/submissions/5d317c8b-e2e3-4f4d-8be8-5f68cff486d6

import Mathlib
import Definitions.hex_36.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroCommonZeroOfIsHomogeneousStatement
import Definitions.hex_8e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroZeroFormPolynomialIsAlgClosed
import Theorems.hex_1f.hex_9f.Thm_GlobalTheory_TsenCount_CoeffHom_mul
import Theorems.hex_bd.hex_db.Thm_GlobalTheory_TsenCount_coeffHom_map
import Theorems.hex_62.hex_ab.Thm_GlobalTheory_TsenCount_CoeffHom_pow
import Theorems.hex_10.hex_d1.Thm_GlobalTheory_TsenCount_CoeffHom_prod
import Theorems.hex_93.hex_30.Thm_GlobalTheory_TsenCount_CoeffHom_sum
import Theorems.hex_54.hex_2f.Thm_GlobalTheory_TsenCount_sum_eq_of_mem_support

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
open GlobalTheory.TsenCount
open Polynomial
variable {σ k : Type} [CommRing k]
namespace GlobalTheory.TsenCount
theorem _root_.solution {n d : ℕ} {f : MvPolynomial (Fin n) k[X]} (hf : f.IsHomogeneous d)
    (y : Fin n → (MvPolynomial σ k)[X]) (hy : ∀ i, CoeffHom 1 (y i)) :
    CoeffHom d (MvPolynomial.eval₂ (mapRingHom (MvPolynomial.C : k →+* MvPolynomial σ k)) y f) := by
  rw [MvPolynomial.eval₂_eq']
  refine CoeffHom.sum _ _ _ fun s hs => ?_
  have h := (coeffHom_map (σ := σ) (MvPolynomial.coeff s f)).mul
    (CoeffHom.prod Finset.univ (fun i => s i) (fun i => y i ^ s i) fun i => (hy i).pow _)
  rwa [zero_add, sum_eq_of_mem_support hf hs] at h
end GlobalTheory.TsenCount
