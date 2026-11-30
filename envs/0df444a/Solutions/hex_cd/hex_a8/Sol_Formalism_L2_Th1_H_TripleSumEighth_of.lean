-- Prove2me | solution 1 for Formalism.L2.Th1.H.TripleSumEighth_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:46:31.746678+00:00
-- url     : https://prove2.me/submissions/cd33c631-b8a1-4e5b-bf21-0b1a8d32cf35

import Definitions.hex_86.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_GaussDegenerate
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_e3.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleSumEighthOf
import Theorems.hex_0b.hex_c9.Thm_Formalism_L2_Th1_H_Tri_phi_mk
import Theorems.hex_4c.hex_e7.Thm_Formalism_L2_Th1_H_Tri_quo_finite
import Theorems.hex_ef.hex_87.Thm_Formalism_L2_Th1_H_Tri_sum_phi
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_38.hex_a1.Thm_Formalism_L2_Th1_F_SemicharacterPairingLemmas_altE_add_left
import Theorems.hex_5e.hex_12.Thm_Formalism_L2_Th1_H_Inv_altE_add_left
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
theorem _root_.solution (hP : PsiQuadratic) (hG : GaussDegenerate) : TripleSumEighth := by
  intro V _ _ H α Λ₁ Λ₂ Λ₃ hT S₂ S₃ hS₂ hS₃ hne
  obtain ⟨h1, h2, h3, h4⟩ := hP V H α Λ₁ Λ₂ Λ₃ hT
  have : Finite (Quo Λ₁ Λ₂ Λ₃) := quo_finite hS₂ hS₃
  let _ : Fintype (Quo Λ₁ Λ₂ Λ₃) := Fintype.ofFinite _
  rw [sum_phi h4 hS₂ hS₃] at hne ⊢
  have hφne : ∀ c, phi H α Λ₁ Λ₂ Λ₃ c ≠ 0 := by
    intro c
    induction c using QuotientAddGroup.induction_on with
    | H p =>
      rw [phi_mk h4]
      intro h0
      have := h3 _ p.2.1 _ p.2.2.1 p.2.2.2
      rw [h0] at this
      simp at this
  have hb : ∀ p q : pairs Λ₁ Λ₂ Λ₃,
      phi H α Λ₁ Λ₂ Λ₃ (QuotientAddGroup.mk p + QuotientAddGroup.mk q)
        / (phi H α Λ₁ Λ₂ Λ₃ (QuotientAddGroup.mk p) * phi H α Λ₁ Λ₂ Λ₃ (QuotientAddGroup.mk q))
        = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (altE H p.1.2 q.1.1 : ℂ)) := by
    intro p q
    have hp := hφne (QuotientAddGroup.mk p)
    have hq := hφne (QuotientAddGroup.mk q)
    rw [div_eq_iff (mul_ne_zero hp hq), ← QuotientAddGroup.mk_add, phi_mk h4, phi_mk h4, phi_mk h4]
    have := h1 _ p.2.1 _ p.2.2.1 p.2.2.2 _ q.2.1 _ q.2.2.1 q.2.2.2
    simp only [AddSubgroup.coe_add, Prod.fst_add, Prod.snd_add]
    rw [this]; ring
  refine hG (Quo Λ₁ Λ₂ Λ₃) (phi H α Λ₁ Λ₂ Λ₃)
    (fun c c' => phi H α Λ₁ Λ₂ Λ₃ (c + c') / (phi H α Λ₁ Λ₂ Λ₃ c * phi H α Λ₁ Λ₂ Λ₃ c')) ⟨?_, ?_, ?_, hφne⟩ hne
  · intro x y
    rw [mul_div_cancel₀ _ (mul_ne_zero (hφne x) (hφne y))]
  · intro x y z
    induction x using QuotientAddGroup.induction_on with
    | H p =>
    induction y using QuotientAddGroup.induction_on with
    | H q =>
    induction z using QuotientAddGroup.induction_on with
    | H r =>
      rw [← QuotientAddGroup.mk_add, hb, hb, hb, ← Complex.exp_add]
      congr 1
      simp only [AddSubgroup.coe_add, Prod.snd_add, Inv.altE_add_left]
      push_cast; ring
  · intro k x
    induction x using QuotientAddGroup.induction_on with
    | H p =>
      rw [← QuotientAddGroup.mk_nsmul, phi_mk h4, phi_mk h4]
      exact h2 _ p.2.1 _ p.2.2.1 p.2.2.2 k
end Formalism.L2.Th1.H
