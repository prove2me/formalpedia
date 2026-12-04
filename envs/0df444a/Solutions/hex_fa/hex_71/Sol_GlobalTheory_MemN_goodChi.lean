-- Prove2me | solution 1 for GlobalTheory.MemN.goodChi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:45:51.661152+00:00
-- url     : https://prove2.me/submissions/78cc014c-dc9c-4815-9a67-f8537d0f93ac

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_d9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FrobeniusTorusMinpolyDegreeRootPowerSum
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentralBinomLePowCardPrimesBetween
import Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeWindow
import Theorems.hex_a6.hex_85.Thm_GlobalTheory_MemN_GoodEx_exists_isGood
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_63.hex_ec.Thm_GlobalTheory_Mem_Pre_g_cond
import Theorems.hex_64.hex_9d.Thm_P2M_Formalism_BasicNotions_Host_four_le_n__da3ddea1485c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.CyclotomicNorms
open GlobalTheory GlobalTheory.MemN
open Formalism.BasicNotions GlobalTheory.Mem
namespace GlobalTheory.MemN
theorem _root_.solution (B : Pre) (χ : Chi B) : GoodChi B χ := by
  classical
  have h1 := B.R.m_le_f
  have h2 := B.R.f_le_k
  have h3 := B.R.two_le_m
  have hn : 4 ≤ B.R.ord := B.host.four_le_n'
  have hr : 8 ≤ B.R.r := by unfold Ranks.r; omega
  haveI : Nontrivial (Fin B.R.f) := Fin.nontrivial_iff_two_le.2 (by unfold Ranks.f Ranks.n; omega)
  have key : ∀ k, haveI : Fact (B.host.g k).Prime := ⟨B.host.g_prime k⟩
      ∃ f : Fin B.R.f → Polynomial (ZMod (B.host.g k)), Formalism.CyclotomicNorms.IsGood B.R.r (B.host.g k) f (χ k) ∧
        Formalism.CyclotomicNorms.IsGood B.R.r (B.host.g k) f (fun v j => (χ k v j)⁻¹) := by
    intro k
    haveI : Fact (B.host.g k).Prime := ⟨B.host.g_prime k⟩
    have hbig : 2 * B.R.m + 1 < B.host.g k := by
      have hq := B.host.qd_big
      have hc := B.g_cond k
      have hg := (B.host.g_prime k).two_le
      have h4 : B.host.QS * B.host.q * B.host.d < B.host.g k := by
        by_contra hlt
        rcases (not_lt.1 hlt).eq_or_lt with h | h
        · rw [← h, Nat.mod_self] at hc
          omega
        · rw [Nat.mod_eq_of_lt h] at hc
          omega
      have hQ := B.host.QS_pos
      have h5 : 1 * B.host.q * 1 ≤ B.host.QS * B.host.q * B.host.d :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hQ) (by omega)
      have h6 : 4 * B.R.t * 1 ≤ 4 * B.R.t * B.R.r := Nat.mul_le_mul_left _ (by omega)
      have h7 := B.R.three_m_lt_t
      omega
    obtain ⟨f, hf⟩ := GoodEx.exists_isGood (B.level_mod_four _ (B.host.g_level k)) hr
      (fun v : Fin B.R.f => Finset.univ.image (χ k v) ∪ Finset.univ.image (fun j => (χ k v j)⁻¹)) (fun v => by
        have a1 := Finset.card_union_le (Finset.univ.image (χ k v)) (Finset.univ.image (fun j => (χ k v j)⁻¹))
        have a2 := Finset.card_image_le (s := Finset.univ) (f := χ k v)
        have a3 := Finset.card_image_le (s := Finset.univ) (f := fun j => (χ k v j)⁻¹)
        rw [Finset.card_univ, Fintype.card_fin] at a2 a3
        omega)
    exact ⟨f, hf _ _ fun v j => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
      hf _ _ fun v j => Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j => (χ k v j)⁻¹) (Finset.mem_univ j))⟩
  choose f hf using key
  exact ⟨f, hf⟩
end GlobalTheory.MemN
