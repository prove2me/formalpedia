-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.qc_detDiv_bidet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:19:07.480512+00:00
-- url     : https://prove2.me/submissions/a6d8523e-b8a5-4770-9613-06a3ea11b17a

import Definitions.hex_75.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_NuOfLoZero
import Definitions.hex_00.hex_e1.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_QaWeightRowInd
import Definitions.hex_8c.hex_58.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDbasisLemmas
import Definitions.hex_02.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DerivativeRepresentation
import Theorems.hex_f9.hex_6b.Thm_Formalism_MainNotions_flipOneThree_Pf_qc_shapeDeg_succ
import Theorems.hex_2a.hex_f9.Thm_Formalism_MainNotions_flipOneThree_Pf_qc_shapeDeg_zero
import Theorems.hex_9e.hex_a0.Thm_Formalism_MainNotions_flipOneThree_Pf_qc_initMinor_mem
import Theorems.hex_22.hex_b3.Thm_Formalism_MainNotions_flipOneThree_Pf_qc_bidet_succ
import Theorems.hex_1c.hex_4c.Thm_Formalism_MainNotions_flipOneThree_Pf_qc_bidet_zero
import Theorems.hex_2f.hex_44.Thm_Formalism_MainNotions_flipOneThree_Pf_qc_full_minor
import Theorems.hex_6f.hex_29.Thm_Formalism_GradedWeylDivisibility_dualWeyl_mul
import Theorems.hex_39.hex_03.Thm_Formalism_GradedWeylDivisibility_one_mem_dualWeyl
import Theorems.hex_ec.hex_27.Thm_Formalism_MainNotions_flipOneThree_Pf_dualWeyl_mul
import Theorems.hex_3a.hex_9f.Thm_Formalism_MainNotions_flipOneThree_Pf_one_mem_dualWeyl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (A : Type) [CommRing A] (r : ℕ) : ∀ (K : ℕ) (sz : Fin K → ℕ) (hsz : ∀ k, sz k ≤ r)
    (I : ∀ k, Fin (sz k) → Fin r), (∀ k, StrictMono (I k)) →
    ∃ (n : ℕ) (γ : Fin r → ℕ) (u₀ : MvPolynomial (Fin r × Fin r) A), (∀ t, shapeDeg sz t = γ t + n) ∧
      (∀ t : Fin r, t.val + 1 = r → γ t = 0) ∧ u₀ ∈ dualWeyl A r r γ ∧ bideterminant A sz hsz I = detY A r ^ n * u₀ := by
  intro K
  induction K with
  | zero =>
    intro sz hsz I _
    exact ⟨0, 0, 1, by intro t; rw [qc_shapeDeg_zero]; rfl, fun _ _ => rfl, one_mem_dualWeyl A r r,
      by rw [qc_bidet_zero, pow_zero, one_mul]⟩
  | succ K ih =>
    intro sz hsz I hI
    obtain ⟨n, γ, u₀, h1, h2, h3, h4⟩ :=
      ih (fun k => sz k.succ) (fun k => hsz k.succ) (fun k => I k.succ) (fun k => hI k.succ)
    by_cases hr : sz 0 = r
    · refine ⟨n + 1, γ, u₀, ?_, h2, h3, ?_⟩
      · intro t
        rw [qc_shapeDeg_succ, Pi.add_apply, h1 t]
        have : qcOm r (sz 0) t = 1 := by
          unfold qcOm
          rw [if_pos (by rw [hr]; exact t.isLt)]
        omega
      · rw [qc_bidet_succ, h4, qc_full_minor A r _ (hsz 0) (I 0) (hI 0) hr]
        ring
    · refine ⟨n, qcOm r (sz 0) + γ, initMinor A (I 0) (hsz 0) * u₀, ?_, ?_,
        dualWeyl_mul A r r _ _ (qc_initMinor_mem A (I 0) (hsz 0)) h3, ?_⟩
      · intro t
        rw [qc_shapeDeg_succ, Pi.add_apply, Pi.add_apply, h1 t]
        omega
      · intro t ht
        rw [Pi.add_apply, h2 t ht, add_zero]
        unfold qcOm
        rw [if_neg]
        have := hsz 0
        omega
      · rw [qc_bidet_succ, h4]
        ring
end Formalism.MainNotions.flipOneThree.Pf
