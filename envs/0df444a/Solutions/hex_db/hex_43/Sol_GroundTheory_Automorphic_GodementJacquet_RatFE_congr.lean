-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.RatFE.congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:43:30.177748+00:00
-- url     : https://prove2.me/submissions/85f0f52e-3587-482b-b503-4821abbfe852

import Mathlib
import Definitions.hex_12.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJLocalZeta
import Definitions.hex_38.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GJFERat
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Polynomial
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
open GroundTheory.Automorphic.GodementJacquet.RatFE
variable {γ γ' γ₁ γ₂ : RatFunc ℂ} {a b a₁ a₂ b₁ b₂ : ℂ → ℂ}
namespace GroundTheory.Automorphic.GodementJacquet.RatFE
theorem _root_.solution {a' b' : ℂ → ℂ} (h : RatFE F γ a b) (ha : ∃ t : ℝ, ∀ s : ℂ, t < s.re → a' s = a s)
    (hb : ∃ t : ℝ, ∀ s : ℂ, s.re < t → b' s = b s) : RatFE F γ a' b' := by
  obtain ⟨R, s₁, h₁, h₂⟩ := h
  obtain ⟨t, ht⟩ := ha
  obtain ⟨u, hu⟩ := hb
  refine ⟨R, max s₁ (max t (-u)), fun s hs => ?_, fun s hs => ?_⟩
  · simp only [max_lt_iff] at hs
    rw [ht s hs.2.1, h₁ s hs.1]
  · have h1 : s.re < -s₁ := lt_of_lt_of_le hs (neg_le_neg (le_max_left _ _))
    have h2 : s.re < u := by
      have : -max s₁ (max t (-u)) ≤ u := by
        have := le_max_right s₁ (max t (-u))
        have := le_max_right t (-u)
        linarith
      linarith
    rw [hu s h2, h₂ s h1]
end GroundTheory.Automorphic.GodementJacquet.RatFE
