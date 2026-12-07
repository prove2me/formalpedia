-- Prove2me | solution 1 for GlobalTheory.DegKeep.mem_degLE_of_hw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:39:16.215542+00:00
-- url     : https://prove2.me/submissions/dde5e2aa-3e04-4d4f-9d60-df8eee85146c

import Mathlib
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartTensorSpan
import Definitions.hex_be.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentInvariant
import Definitions.hex_27.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarmonicHighestWeight
import Definitions.hex_2c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirLtAddRoot
import Definitions.hex_19.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonIrreducibleQuotient
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Definitions.hex_00.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicHomogeneousOfKType
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Definitions.hex_d4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStable
import Definitions.hex_61.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTensSpanOfKilled
import Theorems.hex_44.hex_a2.Thm_GlobalTheory_DegKeep_atPl_tensSpan_zero
import Theorems.hex_e4.hex_9a.Thm_GlobalTheory_DegKeep_exists_proj
import Theorems.hex_32.hex_11.Thm_GlobalTheory_DegKeep_mem_tensSpan_of_killed
import Theorems.hex_b0.hex_9a.Thm_GlobalTheory_DegKeep_deg_le_of_harm
import Theorems.hex_b3.hex_28.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_exists_proj
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_9c.hex_fc.Thm_GlobalTheory_ColPeriodCompare_exists_proj
import Theorems.hex_8f.hex_d0.Thm_GlobalTheory_FockAlg_harm_graded_stable
import Theorems.hex_05.hex_1a.Thm_GlobalTheory_IsoTorus_exists_proj
import Theorems.hex_15.hex_0e.Thm_GlobalTheory_KFixIrr_TensProj_atPl_sub_smul_one
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_KFixIrr_tprod_mem_degLE
import Theorems.hex_68.hex_83.Thm_GlobalTheory_RealIwasawa_exists_proj
import Theorems.hex_e8.hex_53.Thm_P2M_GlobalTheory_CommonQuot_mem_hwSub__e03945fbcba9
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.RealLift GlobalTheory.KFixIrr GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.DegKeep
open MvPolynomial
variable {P Q R S : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {Z : Type} [AddCommGroup Z] [Module ℂ Z]
namespace GlobalTheory.DegKeep
theorem _root_.solution (μ : ι → Ix R S → ℚ) (T : ⨂[ℂ] _ : ι, Formalism.BasicNotions.TH.Pol P Q R S)
    (hT : T ∈ tensSpan (fun _ : ι => Submodule.span ℂ (harm2 P Q R S)))
    (hw : ∀ w, T ∈ hwSub (actAt (fockAct2 P Q R S) w) (μ w)) :
    T ∈ degLE ι P Q R S (∑ w, ⌊degW (cPair P Q) (μ w)⌋₊) := by
  obtain ⟨π, hπ, hπ'⟩ := exists_proj (Submodule.span ℂ (harm2 P Q R S))
  have hs : (Submodule.span ℂ (harm2 P Q R S) : Set _) = harm2 P Q R S :=
    (GlobalTheory.FockAlg.harm_graded_stable P Q R S _ (Or.inr (Or.inl rfl))).1
  have h := mem_tensSpan_of_killed
    (fun w => {L | L = π - 1 ∨ (∃ c, L = fockAct2 P Q R S (Eab c c) - ((μ w c : ℚ) : ℂ) • 1) ∨
      ∃ c d, posC c d ∧ L = fockAct2 P Q R S (Eab c d)})
    (fun w => restrictTotalDegree (Ln P Q R S) ℂ ⌊degW (cPair P Q) (μ w)⌋₊) (fun w v hv => by
      rw [mem_restrictTotalDegree]
      refine deg_le_of_harm ?_ ((GlobalTheory.CommonQuot.mem_hwSub' _ _ _).2 ⟨fun c => ?_, fun c d hcd => ?_⟩)
      · have := hv _ (Or.inl rfl)
        rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at this
        rw [← hs, ← this]; exact hπ v
      · exact hv _ (Or.inr (Or.inl ⟨c, rfl⟩))
      · exact hv _ (Or.inr (Or.inr ⟨c, d, hcd, rfl⟩))) T (by
      rintro w L (rfl | ⟨c, rfl⟩ | ⟨c, d, hcd, rfl⟩)
      · exact atPl_tensSpan_zero w (fun v hv => by
          rw [LinearMap.sub_apply, Module.End.one_apply, hπ' v hv, sub_self]) hT
      · rw [TensProj.atPl_sub_smul_one]
        exact ((GlobalTheory.CommonQuot.mem_hwSub' _ _ _).1 (hw w)).1 c
      · exact ((GlobalTheory.CommonQuot.mem_hwSub' _ _ _).1 (hw w)).2 c d hcd)
  refine (Submodule.span_le.2 ?_ : tensSpan _ ≤ degLE ι P Q R S _) h
  rintro _ ⟨f, hf, rfl⟩
  exact tprod_mem_degLE f (Finset.sum_le_sum fun w _ => (mem_restrictTotalDegree _ _ _).1 (hf w))
end GlobalTheory.DegKeep
