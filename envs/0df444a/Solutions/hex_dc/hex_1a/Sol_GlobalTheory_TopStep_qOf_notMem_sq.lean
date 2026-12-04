-- Prove2me | solution 1 for GlobalTheory.TopStep.qOf_notMem_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:03:01.211417+00:00
-- url     : https://prove2.me/submissions/96ed791e-47d3-48a6-8b5d-c2d0c558ee39

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_3d.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPDivOfUnit
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_b1.hex_0d.Thm_Formalism_L2_Col_Fields_Ok_rankQ
import Theorems.hex_39.hex_8e.Thm_Formalism_L2_Col_Fields_absNorm_conjO
import Theorems.hex_7d.hex_4f.Thm_Formalism_L2_Col_Fields_absNorm_nat
import Theorems.hex_d1.hex_e4.Thm_Formalism_L2_Col_decoFin_mem_of_mem_divs
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.TopStep
variable {X : Fields} {Pr : Primes X}
namespace GlobalTheory.TopStep
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) {w : HeightOneSpectrum (𝓞 X.E)} (hw : w ∈ Pr.vGs) :
    ((qOf w : ℕ) : 𝓞 X.E) ∉ w.asIdeal ^ 2 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, w ∈ Pr.vG i := (Finset.mem_union.1 hw).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  have hg0 : (Pr.g i : 𝓞 X.E) ≠ 0 := by exact_mod_cast (hPr.g_prime i).ne_zero
  set b := X.conjO (Pr.piG i) with hb
  have h0 : b ≠ 0 := fun h => hg0 (by rw [← hPr.piG_norm i, ← hb, h, mul_zero])
  have hnorm : Ideal.absNorm (Ideal.span {b}) = Pr.g i ^ X.f := by
    have h1 : Ideal.absNorm (Ideal.span {Pr.piG i}) * Ideal.absNorm (Ideal.span {b}) = Pr.g i ^ (2 * X.f) := by
      rw [← map_mul, Ideal.span_singleton_mul_span_singleton, hPr.piG_norm, X.absNorm_nat, hX.rankQ]
    rw [← X.absNorm_conjO] at h1
    have h2 : Ideal.absNorm (Ideal.span {b}) ^ 2 = (Pr.g i ^ X.f) ^ 2 := by
      rw [sq, h1, ← pow_mul, mul_comm]
    exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) h2
  intro hT
  rw [qOf, hPr.vG_norm i w hi] at hT
  have hbw : b ∈ w.asIdeal := decoFin_mem_of_mem_divs hi
  have hmem : b ∈ w.asIdeal ^ 2 := by
    obtain ⟨s, t, e⟩ := hPr.piG_cop i
    have e1 : b = s * (Pr.g i : 𝓞 X.E) + t * (b * b) := by
      rw [← hPr.piG_norm i]
      calc b = (s * Pr.piG i + t * b) * b := by rw [e, one_mul]
        _ = _ := by ring
    rw [e1]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ hT) (Ideal.mul_mem_left _ _ ?_)
    rw [sq]
    exact Ideal.mul_mem_mul hbw hbw
  have hdvd : (∏ Q ∈ Pr.vG i, Q.asIdeal ^ (if Q = w then 2 else 1)) ∣ Ideal.span {b} := by
    refine Finset.prod_dvd_of_coprime (fun Q _ Q' _ hne => ?_) fun Q hQ => ?_
    · refine IsCoprime.pow ?_
      rw [Ideal.isCoprime_iff_sup_eq]
      exact Ideal.IsMaximal.coprime_of_ne Q.isMaximal Q'.isMaximal fun h => hne (HeightOneSpectrum.ext h)
    · rw [Ideal.dvd_span_singleton]
      split_ifs with h
      · rw [h]; exact hmem
      · rw [pow_one]; exact decoFin_mem_of_mem_divs hQ
  have hN : Ideal.absNorm (∏ Q ∈ Pr.vG i, Q.asIdeal ^ (if Q = w then 2 else 1)) = Pr.g i ^ (X.f + 1) := by
    rw [map_prod]
    have h1 : ∀ Q ∈ Pr.vG i, Ideal.absNorm (Q.asIdeal ^ (if Q = w then 2 else 1)) = Pr.g i * (if Q = w then Pr.g i else 1) := by
      intro Q hQ
      rw [map_pow, hPr.vG_norm i Q hQ]
      split_ifs
      · rw [sq]
      · rw [pow_one, mul_one]
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, hPr.vG_card, Finset.prod_ite_eq', if_pos hi, pow_succ]
  have h3 := map_dvd Ideal.absNorm hdvd
  rw [hN, hnorm] at h3
  have := (Nat.pow_dvd_pow_iff_le_right (hPr.g_prime i).one_lt).1 h3
  omega
end GlobalTheory.TopStep
