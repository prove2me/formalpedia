-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.NonEll.eigSum_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:18:42.556743+00:00
-- url     : https://prove2.me/submissions/bd55863c-296f-4434-85d7-34bc34869cb6

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_c2.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfRight
import Theorems.hex_8c.hex_1d.Thm_GlobalTheory_CompanionTheory_NonEll_formB_add_left
import Theorems.hex_69.hex_5c.Thm_GlobalTheory_CompanionTheory_NonEll_formB_add_right
import Theorems.hex_1c.hex_c4.Thm_GlobalTheory_CompanionTheory_NonEll_formB_zero_left
import Theorems.hex_8d.hex_6e.Thm_GlobalTheory_CompanionTheory_NonEll_formB_zero_right
import Theorems.hex_25.hex_f8.Thm_GlobalTheory_CompanionTheory_NonEll_eigen_pair
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open scoped ComplexConjugate ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NonEll
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.NonEll
theorem _root_.solution (D : GL (Fin n) ℂ) {P Q : ℂ → Prop} (h : ∀ μ ν, P μ → Q ν → conj μ * ν ≠ 1)
    {x y : Fin n → ℂ} (hx : x ∈ eigSum D P) (hy : y ∈ eigSum D Q) : formB D x y = 0 := by
  induction hx using Submodule.iSup_induction' with
  | mem μ x hx =>
    induction hy using Submodule.iSup_induction' with
    | mem ν y hy => exact eigen_pair D hx hy (h _ _ μ.2 ν.2)
    | zero => exact formB_zero_right D x
    | add a b _ _ ha hb => rw [formB_add_right, ha, hb, add_zero]
  | zero => exact formB_zero_left D y
  | add a b _ _ ha hb => rw [formB_add_left, ha, hb, add_zero]
end GlobalTheory.CompanionTheory.NonEll
