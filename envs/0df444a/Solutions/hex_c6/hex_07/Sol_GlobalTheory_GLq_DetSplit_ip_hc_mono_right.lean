-- Prove2me | solution 1 for GlobalTheory.GLq.DetSplit.ip_hc_mono_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:31:01.082484+00:00
-- url     : https://prove2.me/submissions/9bbfc747-ede8-434c-a181-bdf673af22ca

import Mathlib
import Definitions.hex_e3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsLiftOfMemKO
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_35.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterLabelRootOfHarishChandraConstituent
import Definitions.hex_59.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLabelRootOfHarishChandraConstituent
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_74.hex_b8.Thm_GlobalTheory_CharDec_isChar_of_isIrr
import Theorems.hex_ea.hex_1b.Thm_GlobalTheory_GLq_DetRoot_ip_add_ne_zero
import Theorems.hex_2e.hex_31.Thm_GlobalTheory_GLq_LabelMul_exists_add_of_ip_ne_zero
import Theorems.hex_be.hex_9e.Thm_GlobalTheory_GLq_LabelMul_hc_add_right
import Theorems.hex_fe.hex_4e.Thm_GlobalTheory_GLq_LabelMul_isChar_of_isIrr
import Theorems.hex_3e.hex_e3.Thm_GlobalTheory_GLq_Label_isChar_of_isIrr
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_30.hex_4e.Thm_GlobalTheory_T_harishChandra_induction_character_restriction_decomp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.PendOf GlobalTheory.LevelType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.DetSplit
open GlobalTheory.GLq Polynomial
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLq.DetSplit
theorem _root_.solution (m k n : ℕ) (hn : n = m + k) (ψ : Gn g n → ℂ) (hψ : IsIrr ψ)
    (α : Gn g m → ℂ) (hα : IsChar α) (β B : Gn g k → ℂ) (hβ : IsIrr β) (hB : IsChar B) (hβB : ip β B ≠ 0)
    (h : ip ψ (hc m k α β n) ≠ 0) : ip ψ (hc m k α B n) ≠ 0 := by
  obtain ⟨R, hR, he⟩ := GlobalTheory.GLq.LabelMul.exists_add_of_ip_ne_zero hβ hB hβB
  rw [he, GlobalTheory.GLq.LabelMul.hc_add_right]
  have hc := (GlobalTheory.T.harishChandra_induction_character_restriction_decomp g m k n hn).1
  exact GlobalTheory.GLq.DetRoot.ip_add_ne_zero hψ (hc α β hα (GlobalTheory.GLq.LabelMul.isChar_of_isIrr hβ)) (hc α R hα hR) h
end GlobalTheory.GLq.DetSplit
