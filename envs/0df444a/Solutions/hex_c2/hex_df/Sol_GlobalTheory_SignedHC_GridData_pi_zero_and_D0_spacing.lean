-- Prove2me | solution 1 for GlobalTheory.SignedHC.GridData.pi_zero_and_D0_spacing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:08:08.62324+00:00
-- url     : https://prove2.me/submissions/4fc11fda-9ebc-41a8-b31a-b0fbbb7bdcc4

import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_9c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParametersSpacingAndGap
import Theorems.hex_cf.hex_46.Thm_GlobalTheory_SignedHC_GridData_isEnum_mem
import Theorems.hex_2f.hex_0c.Thm_GlobalTheory_SignedHC_GridData_lam_wide
import Theorems.hex_f1.hex_d1.Thm_GlobalTheory_SignedHC_GridData_lam_gap
import Theorems.hex_74.hex_87.Thm_GlobalTheory_SignedHC_GridData_two_le_sub_of_mem_parD0_of_lt
import Theorems.hex_43.hex_34.Thm_GlobalTheory_SignedHC_GridData_le_abs_sub_of_mem_parD0_of_ne_sign
import Theorems.hex_ff.hex_8d.Thm_GlobalTheory_SignedHC_GridData_parPi_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Theta
open GlobalTheory GlobalTheory.SignedHC GlobalTheory.SignedHC.GridData
variable {G : GridData}
namespace GlobalTheory.SignedHC.GridData
theorem _root_.solution : ∀ {G : GlobalTheory.SignedHC.GridData} {n : ℕ} {lam : Fin (n + 1) → ℝ}
    {ε : Fin (n + 1) → Bool} {mu : Fin n → ℝ} {ε' : Fin n → Bool} {H : ℝ}, 2 ≤ H → H ≤ G.ga →
    (∀ i, 2 ≤ i → i < G.k → G.v (i + 1) + 2 ≤ G.v i) → 2 ≤ G.v G.k + G.b 1 →
    (∀ l, 1 ≤ l → l < G.m → (G.b l : ℝ) + H ≤ G.b (l + 1)) → IsEnum (G.parPi 0) lam ε → IsEnum G.parD0 mu ε' →
    (∀ a c, a < c → 2 ≤ lam a - lam c) ∧ (∀ a c, a < c → 2 ≤ mu a - mu c) ∧ Formalism.QuantumDeterminants.GapAtLeast ε lam H ∧
      Formalism.QuantumDeterminants.GapAtLeast ε' mu H := by
  intro G n lam ε mu ε' H hH hga hv hvb hb hl hm
  rw [G.parPi_zero] at hl
  refine ⟨fun a c hac => ?_, fun a c hac => ?_, fun a c hs => ?_, fun a c hs => ?_⟩
  · obtain ⟨x, hx, hxa, -⟩ := isEnum_mem hl a
    obtain ⟨y, hy, hyc, -⟩ := isEnum_mem hl c
    have := hl.1 hac
    rw [hxa, hyc] at this ⊢
    exact lam_wide hH hga hv x hx y hy this
  · obtain ⟨x, hx, hxa, -⟩ := isEnum_mem hm a
    obtain ⟨y, hy, hyc, -⟩ := isEnum_mem hm c
    have := hm.1 hac
    rw [hxa, hyc] at this ⊢
    exact two_le_sub_of_mem_parD0_of_lt hH hv hvb hb x hx y hy this
  · obtain ⟨x, hx, hxa, hxe⟩ := isEnum_mem hl a
    obtain ⟨y, hy, hyc, hye⟩ := isEnum_mem hl c
    rw [hxa, hyc]
    exact lam_gap hH hga x hx y hy (by rw [← hxe, ← hye]; exact hs)
  · obtain ⟨x, hx, hxa, hxe⟩ := isEnum_mem hm a
    obtain ⟨y, hy, hyc, hye⟩ := isEnum_mem hm c
    rw [hxa, hyc]
    exact le_abs_sub_of_mem_parD0_of_ne_sign hH hvb hb x hx y hy (by rw [← hxe, ← hye]; exact hs)
end GlobalTheory.SignedHC.GridData
