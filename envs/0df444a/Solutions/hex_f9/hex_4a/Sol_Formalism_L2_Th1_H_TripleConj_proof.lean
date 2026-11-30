-- Prove2me | solution 1 for Formalism.L2.Th1.H.TripleConj_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:44:18.361026+00:00
-- url     : https://prove2.me/submissions/fa503b18-7892-45df-9b9f-9ed718862bcd

import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_ab.hex_0e.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_DifferentialRepresentation
import Definitions.hex_44.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_GapStatement
import Definitions.hex_e3.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleSumEighthOf
import Definitions.hex_64.hex_66.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleEighthProof
import Theorems.hex_60.hex_a7.Thm_Formalism_L2_Th1_H_Tri_idx_reps
import Theorems.hex_02.hex_4f.Thm_Formalism_L2_Th1_H_Tri_card_idx
import Theorems.hex_e2.hex_5e.Thm_Formalism_L2_Th1_H_Tri_big_swap
import Theorems.hex_ce.hex_de.Thm_Formalism_L2_Th1_H_Tri_psi_conj
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_33.hex_3e.Thm_Formalism_G_LogP_hb0
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_20.hex_05.Thm_Formalism_L2_Th1_H_CharacterSumTripleLemmas_sum_shift
import Theorems.hex_86.hex_00.Thm_Formalism_L2_Th1_H_Tri_tripleSum_eq
import Theorems.hex_de.hex_ad.Thm_Formalism_L2_Th1_H_indexEq
import Theorems.hex_4c.hex_99.Thm_Formalism_L2_Th1_H_triplePhaseQuadratic
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
open Tri
namespace Formalism.L2.Th1.H
theorem _root_.solution : TripleConj := by
  intro V _ _ H α Λ₁ Λ₂ Λ₃ hT S₂ S₃ S₂' S₃' hS₂ hS₃ hS₃' hS₂'
  obtain ⟨-, -, -, h4⟩ := triplePhaseQuadratic V H α Λ₁ Λ₂ Λ₃ hT
  have hR := idx_reps hS₂ hS₃
  have hR' := idx_reps hS₃' hS₂'
  obtain ⟨R, hRdef⟩ : ∃ R, R = idx Λ₁ S₂ S₃ := ⟨_, rfl⟩
  obtain ⟨R', hR'def⟩ : ∃ R', R' = idx Λ₁ S₃' S₂' := ⟨_, rfl⟩
  rw [← hRdef] at hR
  rw [← hR'def] at hR'

  have hinv : ∀ x ∈ pairs Λ₁ Λ₂ Λ₃, ∀ t ∈ pairs Λ₁ Λ₂ Λ₃, t ∈ triv Λ₁ Λ₂ Λ₃ →
      (fun p : V × V => psiT H α p.1 p.2) (x + t) = (fun p : V × V => psiT H α p.1 p.2) x := by
    rintro x ⟨x1, x2, x3⟩ t - ⟨t1, t2⟩
    have key := h4 x.1 x1 x.2 x2 x3 0 (Λ₁ ⊓ Λ₃).zero_mem _ t2 _ t1
    show psiT H α (x.1 + t.1) (x.2 + t.2) = psiT H α x.1 x.2
    rw [← key]
    congr 1
    · simp
    · abel
  have hinv' : ∀ x ∈ pairs Λ₁ Λ₃ Λ₂, ∀ t ∈ pairs Λ₁ Λ₃ Λ₂, t ∈ triv Λ₁ Λ₃ Λ₂ →
      (fun p : V × V => psiT H α p.2 p.1) (x + t) = (fun p : V × V => psiT H α p.2 p.1) x := by
    rintro x ⟨x1, x2, x3⟩ t - ⟨t1, t2⟩
    rw [add_comm] at x3
    have key := h4 x.2 x2 x.1 x1 x3 _ t2 0 (Λ₁ ⊓ Λ₂).zero_mem _ ((Λ₂ ⊓ Λ₃).neg_mem ⟨t1.2, t1.1⟩)
    show psiT H α (x.2 + t.2) (x.1 + t.1) = psiT H α x.2 x.1
    rw [← key]
    congr 1
    · abel
    · abel
  have h1 : ∑ q ∈ R', ∑ x ∈ R, psiT H α (x.1 + q.2) (x.2 + q.1)
      = (R'.card : ℂ) * ∑ x ∈ R, psiT H α x.1 x.2 := by
    have : ∀ q ∈ R', ∑ x ∈ R, psiT H α (x.1 + q.2) (x.2 + q.1) = ∑ x ∈ R, psiT H α x.1 x.2 := by
      intro q hq
      obtain ⟨q1, q2, q3⟩ := hR'.1 q hq
      rw [add_comm] at q3
      exact CharacterSumTripleLemmas.sum_shift hR (fun p : V × V => psiT H α p.1 p.2) hinv
        (a := (q.2, q.1)) ⟨q2, q1, q3⟩
    rw [Finset.sum_congr rfl this]
    simp
  have h2 : ∑ x ∈ R, ∑ q ∈ R', psiT H α (x.1 + q.2) (x.2 + q.1)
      = (R.card : ℂ) * ∑ q ∈ R', psiT H α q.2 q.1 := by
    have : ∀ x ∈ R, ∑ q ∈ R', psiT H α (x.1 + q.2) (x.2 + q.1) = ∑ q ∈ R', psiT H α q.2 q.1 := by
      intro x hx
      obtain ⟨x1, x2, x3⟩ := hR.1 x hx
      rw [add_comm] at x3
      rw [← CharacterSumTripleLemmas.sum_shift hR' (fun p : V × V => psiT H α p.2 p.1) hinv'
        (a := (x.2, x.1)) ⟨x2, x1, x3⟩]
      refine Finset.sum_congr rfl fun q _ => ?_
      show _ = psiT H α (q.2 + x.1) (q.1 + x.2)
      rw [add_comm x.1, add_comm x.2]
    rw [Finset.sum_congr rfl this]
    simp
  have h3 : (R'.card : ℂ) * ∑ x ∈ R, psiT H α x.1 x.2 = (R.card : ℂ) * ∑ q ∈ R', psiT H α q.2 q.1 := by
    rw [← h1, ← h2, Finset.sum_comm]

  have hB : tripleSum H α Λ₁ S₃' S₂' = conj (∑ q ∈ R', psiT H α q.2 q.1) := by
    rw [tripleSum_eq, ← hR'def, map_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨q1, q2, q3⟩ := hR'.1 q hq
    rw [add_comm] at q3
    exact psi_conj hT q2 q1 q3
  have hA : tripleSum H α Λ₁ S₂ S₃ = ∑ x ∈ R, psiT H α x.1 x.2 := by
    rw [tripleSum_eq, ← hRdef]

  have n13 : relIdx Λ₁ Λ₃ = (Λ₁ ⊓ Λ₃).relIndex Λ₁ := by
    rw [indexEq V H hT.herm Λ₁ Λ₃ hT.sd₁ hT.sd₃ hT.i₁₃ hT.i₃₁, AddSubgroup.inf_relIndex_left]; rfl
  have n12 : relIdx Λ₁ Λ₂ = (Λ₁ ⊓ Λ₂).relIndex Λ₁ := by
    rw [indexEq V H hT.herm Λ₁ Λ₂ hT.sd₁ hT.sd₂ hT.i₁₂ hT.i₂₁, AddSubgroup.inf_relIndex_left]; rfl
  have n23 : relIdx Λ₃ Λ₂ = relIdx Λ₂ Λ₃ := indexEq V H hT.herm Λ₃ Λ₂ hT.sd₃ hT.sd₂ hT.i₃₂ hT.i₂₃
  have hcard : R.card * relIdx Λ₁ Λ₃ = R'.card * relIdx Λ₁ Λ₂ := by
    have a13 := AddSubgroup.relIndex_mul_relIndex (Λ₁ ⊓ Λ₂ ⊓ Λ₃) (Λ₁ ⊓ Λ₃) Λ₁
      (le_inf (inf_le_left.trans inf_le_left) inf_le_right) inf_le_left
    have a12 := AddSubgroup.relIndex_mul_relIndex (Λ₁ ⊓ Λ₂ ⊓ Λ₃) (Λ₁ ⊓ Λ₂) Λ₁ inf_le_left inf_le_left
    rw [hRdef, hR'def, card_idx hS₂ hS₃, card_idx hS₃' hS₂', big_swap, n13, n12,
      inf_right_comm Λ₁ Λ₃ Λ₂, mul_right_comm, a13, mul_right_comm, a12]
  have hR'0 : (R'.card : ℂ) ≠ 0 := by
    obtain ⟨q, hq, -⟩ := hR'.2.2 0 (pairs Λ₁ Λ₃ Λ₂).zero_mem
    exact_mod_cast (Finset.card_pos.2 ⟨q, hq⟩).ne'
  obtain ⟨A, hAdef⟩ : ∃ A, A = ∑ x ∈ R, psiT H α x.1 x.2 := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = ∑ q ∈ R', psiT H α q.2 q.1 := ⟨_, rfl⟩
  rw [← hAdef, ← hBdef] at h3
  rw [← hAdef] at hA
  rw [← hBdef] at hB
  have hcardC : (R.card : ℂ) * (relIdx Λ₁ Λ₃ : ℂ) = (R'.card : ℂ) * (relIdx Λ₁ Λ₂ : ℂ) := by
    exact_mod_cast hcard
  have hAB : (relIdx Λ₁ Λ₃ : ℂ) * A = (relIdx Λ₁ Λ₂ : ℂ) * B := by
    refine mul_left_cancel₀ hR'0 ?_
    linear_combination (relIdx Λ₁ Λ₃ : ℂ) * h3 + B * hcardC
  have hABc : (relIdx Λ₁ Λ₃ : ℂ) * conj A = (relIdx Λ₁ Λ₂ : ℂ) * conj B := by
    have := congrArg conj hAB
    simpa only [map_mul, map_natCast] using this
  unfold tripleMu
  rw [hA, hB, n23, map_mul, Complex.conj_ofReal]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.sqrt (relIdx Λ₁ Λ₂) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = Real.sqrt (relIdx Λ₁ Λ₃) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = Real.sqrt (relIdx Λ₂ Λ₃) := ⟨_, rfl⟩
  have pos : ∀ n : ℕ, n ≠ 0 → Real.sqrt n ≠ 0 := fun n hn =>
    (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)).ne'
  have ha0 : (a : ℂ) ≠ 0 := by rw [ha]; exact_mod_cast pos _ hT.i₁₂
  have hb0 : (b : ℂ) ≠ 0 := by rw [hb]; exact_mod_cast pos _ hT.i₁₃
  have hd0 : (d : ℂ) ≠ 0 := by rw [hd]; exact_mod_cast pos _ hT.i₂₃
  have haa : (a : ℂ) * a = (relIdx Λ₁ Λ₂ : ℂ) := by
    rw [ha]; exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hbb : (b : ℂ) * b = (relIdx Λ₁ Λ₃ : ℂ) := by
    rw [hb]; exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
  rw [← ha, ← hb, ← hd]
  rw [← haa, ← hbb] at hABc
  push_cast
  field_simp
  linear_combination -hABc
end Formalism.L2.Th1.H
