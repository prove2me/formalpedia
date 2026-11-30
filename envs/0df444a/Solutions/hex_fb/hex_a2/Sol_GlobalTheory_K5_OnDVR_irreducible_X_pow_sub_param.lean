-- Prove2me | solution 1 for GlobalTheory.K5.OnDVR.irreducible_X_pow_sub_param
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:46:43.063914+00:00
-- url     : https://prove2.me/submissions/cfbf247e-220f-4ab5-ab96-d173d04b89b8

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_cd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedLaurentIsDVRStatementStatement
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOnZetaPowMulQPowStatement
import Definitions.hex_ae.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingCyclotomicTowerLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.OnDVR
open Polynomial GlobalTheory.K5
namespace GlobalTheory.K5.OnDVR
theorem _root_.solution (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    Irreducible (X ^ N - C (HahnSeries.single (1 : ℤ) (1 : K)) : Polynomial (LaurentSeries K)) := by
  have hmon : (X ^ N - C (PowerSeries.X : PowerSeries K)).Monic := monic_X_pow_sub_C _ (by omega)
  have hP : (Ideal.span {(PowerSeries.X : PowerSeries K)}).IsPrime := PowerSeries.span_X_isPrime
  have hirr : Irreducible (X ^ N - C (PowerSeries.X : PowerSeries K)) := by
    refine irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ hmon.isPrimitive
    · rw [hmon.leadingCoeff]
      exact (Ideal.ne_top_iff_one _).1 hP.ne_top
    · intro i hi
      rw [degree_X_pow_sub_C (by omega)] at hi
      have hi' : i ≠ N := by
        have : i < N := by exact_mod_cast hi
        omega
      rw [coeff_sub, coeff_X_pow, if_neg hi', coeff_C]
      split_ifs
      · simp
      · simp
    · rw [degree_X_pow_sub_C (by omega)]
      exact_mod_cast hN
    · rw [coeff_sub, coeff_X_pow, if_neg (by omega), coeff_C, if_pos rfl, zero_sub, neg_mem_iff,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
      intro h
      have := h 1 (by norm_num)
      simp at this
  have := (hmon.irreducible_iff_irreducible_map_fraction_map (K := LaurentSeries K)).1 hirr
  simpa using this
end GlobalTheory.K5.OnDVR
