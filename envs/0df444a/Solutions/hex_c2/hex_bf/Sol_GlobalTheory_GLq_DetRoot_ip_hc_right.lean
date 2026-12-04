-- Prove2me | solution 1 for GlobalTheory.GLq.DetRoot.ip_hc_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:13:58.960491+00:00
-- url     : https://prove2.me/submissions/24a2167a-b0ff-427f-9209-3d530c3788b8

import Mathlib
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesKillsAvg
import Definitions.hex_7f.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelMulOfConstituent
import Definitions.hex_be.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCuspidalListHarishChandraPairingNeZero
import Definitions.hex_66.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterPairingHarishChandraCuspidalMackey
import Definitions.hex_da.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterIrreducibleLabel
import Definitions.hex_35.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterLabelRootOfHarishChandraConstituent
import Theorems.hex_ea.hex_1b.Thm_GlobalTheory_GLq_DetRoot_ip_add_ne_zero
import Theorems.hex_28.hex_6f.Thm_GlobalTheory_GLq_DetRoot_isChar_hcL_cusp
import Theorems.hex_74.hex_b8.Thm_GlobalTheory_CharDec_isChar_of_isIrr
import Theorems.hex_2e.hex_31.Thm_GlobalTheory_GLq_LabelMul_exists_add_of_ip_ne_zero
import Theorems.hex_be.hex_9e.Thm_GlobalTheory_GLq_LabelMul_hc_add_right
import Theorems.hex_fe.hex_4e.Thm_GlobalTheory_GLq_LabelMul_isChar_of_isIrr
import Theorems.hex_30.hex_4e.Thm_GlobalTheory_T_harishChandra_induction_character_restriction_decomp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.MirAvg Polynomial
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.DetRoot
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLq.DetRoot
theorem _root_.solution (m : ℕ) (ψ : Gn g (m + 1) → ℂ) (hψ : IsIrr ψ) (σ : Gn g m → ℂ) (hσ : IsIrr σ)
    (β : Gn g 1 → ℂ) (hβ : IsChar β) (K : List (Pc g)) (hK : ∀ p ∈ K, IsCusp p.2) (hd : degL K = m)
    (hσK : ip σ (hcL K m) ≠ 0) (h : ip ψ (hc 1 m β σ (m + 1)) ≠ 0) : ip ψ (hc 1 m β (hcL K m) (m + 1)) ≠ 0 := by
  obtain ⟨R, hR, he⟩ := GlobalTheory.GLq.LabelMul.exists_add_of_ip_ne_zero hσ (isChar_hcL_cusp K hK m hd) hσK
  rw [he, GlobalTheory.GLq.LabelMul.hc_add_right]
  have hc := (GlobalTheory.T.harishChandra_induction_character_restriction_decomp g 1 m (m + 1) (by omega)).1
  exact ip_add_ne_zero hψ (hc β σ hβ (GlobalTheory.GLq.LabelMul.isChar_of_isIrr hσ)) (hc β R hβ hR) h
end GlobalTheory.GLq.DetRoot
