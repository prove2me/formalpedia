-- Prove2me | solution 1 for GlobalTheory.ThetaFacCompl.q_span_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:18:06.955224+00:00
-- url     : https://prove2.me/submissions/aa05e8bd-e221-4954-9e62-e1d91db26362

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
import Theorems.hex_51.hex_ff.Thm_GlobalTheory_ThetaFacCompl_q_zero_left
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaFacCompl
open scoped ComplexConjugate
variable {M : Type*} [AddCommGroup M] [Module ℂ M] (Z : Submodule ℂ M) (q : M → M → ℂ)
namespace GlobalTheory.ThetaFacCompl
theorem _root_.solution (hadd : ∀ a ∈ Z, ∀ b ∈ Z, ∀ c ∈ Z, q (a + b) c = q a c + q b c)
    (hsmul : ∀ a ∈ Z, ∀ c ∈ Z, ∀ t : ℂ, q (t • a) c = t * q a c) {S : Set M} (hS : S ⊆ Z) {r : M} (hr : r ∈ Z)
    (h : ∀ u ∈ S, q u r = 0) : ∀ n ∈ Submodule.span ℂ S, q n r = 0 := by
  have hle : Submodule.span ℂ S ≤ Z := Submodule.span_le.2 hS
  intro n hn
  induction hn using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact q_zero_left Z q hsmul hr
  | add x y hx hy ihx ihy => rw [hadd x (hle hx) y (hle hy) r hr, ihx, ihy, add_zero]
  | smul t x hx ihx => rw [hsmul x (hle hx) r hr t, ihx, mul_zero]
end GlobalTheory.ThetaFacCompl
