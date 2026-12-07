-- Prove2me | solution 1 for GlobalTheory.ThK.Bot.zpow_max_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:08:56.472741+00:00
-- url     : https://prove2.me/submissions/53baf573-8817-4c3a-afc3-c2faf767ed64

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_07.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalFunctionLatticeSupport
import Theorems.hex_01.hex_34.Thm_GlobalTheory_ThK_Bot_zpow_mem_of_nonneg
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
open Formalism.UG (IsUnifV qV)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Bot
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n d : ℕ}
namespace GlobalTheory.ThK.Bot
theorem _root_.solution {ϖ : Fv F v} (hϖ : ϖ ∈ v.adicCompletionIntegers F) (hϖ0 : ϖ ≠ 0) (e : ℤ) (z : Fv F v) :
    ϖ ^ (-max e 0) * z ∈ v.adicCompletionIntegers F ↔
      ϖ ^ (-e) * z ∈ v.adicCompletionIntegers F ∧ z ∈ v.adicCompletionIntegers F := by
  rcases le_total e 0 with he | he
  · rw [max_eq_right he, neg_zero, zpow_zero, one_mul]
    exact ⟨fun h => ⟨mul_mem (zpow_mem_of_nonneg hϖ (by omega)) h, h⟩, fun h => h.2⟩
  · rw [max_eq_left he]
    refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
    have : z = ϖ ^ e * (ϖ ^ (-e) * z) := by
      rw [← mul_assoc, ← zpow_add₀ hϖ0, add_neg_cancel, zpow_zero, one_mul]
    rw [this]
    exact mul_mem (zpow_mem_of_nonneg hϖ he) h
end GlobalTheory.ThK.Bot
