-- Prove2me | solution 1 for GlobalTheory.BadShare.convCalc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:10:52.069521+00:00
-- url     : https://prove2.me/submissions/2c631f5a-4411-4239-9108-f95673606780

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_96.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GroupAlgebraOperatorConvolutionCalculus
import Theorems.hex_b1.hex_e3.Thm_GlobalTheory_BadShare_convCalc_assoc
import Theorems.hex_04.hex_f3.Thm_GlobalTheory_BadShare_convCalc_sub_left
import Theorems.hex_08.hex_3e.Thm_GlobalTheory_BadShare_convCalc_sub_right
import Theorems.hex_58.hex_56.Thm_GlobalTheory_BadShare_convCalc_dirac_left
import Theorems.hex_fa.hex_26.Thm_GlobalTheory_BadShare_convCalc_dirac_right
import Theorems.hex_1f.hex_74.Thm_GlobalTheory_BadShare_convCalc_isProj_conv
import Theorems.hex_b7.hex_60.Thm_GlobalTheory_BadShare_convCalc_isProj_compl
import Theorems.hex_9e.hex_92.Thm_GlobalTheory_BadShare_convCalc_op_conv
import Theorems.hex_07.hex_05.Thm_GlobalTheory_BadShare_convCalc_op_sub
import Theorems.hex_09.hex_8a.Thm_GlobalTheory_BadShare_convCalc_op_add
import Theorems.hex_f8.hex_c8.Thm_GlobalTheory_BadShare_convCalc_op_dirac
import Theorems.hex_d9.hex_c6.Thm_GlobalTheory_BadShare_convCalc_rk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare
namespace GlobalTheory.BadShare
theorem _root_.solution : ∀ (G : Type) [Group G] [Fintype G] (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] (ρ : Representation ℂ G M), (∀ a b : G → ℂ, op ρ (conv a b) = op ρ a * op ρ b ∧ op ρ (a - b) = op ρ a - op ρ b ∧ op ρ (a + b) = op ρ a + op ρ b) ∧ op ρ dirac = 1 ∧ (∀ a b c : G → ℂ, conv (conv a b) c = conv a (conv b c) ∧ conv (a - b) c = conv a c - conv b c ∧ conv c (a - b) = conv c a - conv c b) ∧ (∀ a : G → ℂ, conv dirac a = a ∧ conv a dirac = a) ∧ (∀ a b : G → ℂ, IsProj a → IsProj b → conv a b = conv b a → IsProj (conv a b)) ∧ (∀ a : G → ℂ, IsProj a → IsProj (dirac - a)) ∧ ∀ e : G → ℂ, conv e e = e → (rk ρ e : ℂ) = ∑ γ, e γ * LinearMap.trace ℂ M (ρ γ) := by
  intro G _ _ M _ _ _ ρ
  exact ⟨fun a b => ⟨convCalc_op_conv ρ a b, convCalc_op_sub ρ a b, convCalc_op_add ρ a b⟩, convCalc_op_dirac ρ,
    fun a b c => ⟨convCalc_assoc a b c, convCalc_sub_left a b c, convCalc_sub_right a b c⟩,
    fun a => ⟨convCalc_dirac_left a, convCalc_dirac_right a⟩, convCalc_isProj_conv, convCalc_isProj_compl,
    convCalc_rk ρ⟩
end GlobalTheory.BadShare
