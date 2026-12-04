-- Prove2me | solution 1 for PositivityTheory.ThK.SplitLoc.shells_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:57:36.910256+00:00
-- url     : https://prove2.me/submissions/ca5ea505-9a81-4685-91e9-be016e713b30

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_22.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyDeepSubset
import Definitions.hex_8e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableZetaIntegrand
import Definitions.hex_70.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyConstantExtensionByZero
import Definitions.hex_fb.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsUpperProjectionInverseTranspose
import Theorems.hex_04.hex_35.Thm_PositivityTheory_ThK_SplitLoc_setIntegral_left
import Theorems.hex_ca.hex_ae.Thm_PositivityTheory_ThK_SplitLoc_avg_setIntegral
import Theorems.hex_44.hex_c7.Thm_PositivityTheory_ThK_SplitLoc_continuous_zint
import Theorems.hex_f8.hex_1e.Thm_PositivityTheory_ThK_SplitLoc_shellSum_eq
import Theorems.hex_52.hex_e8.Thm_PositivityTheory_ThK_SplitLoc_finsum_cells
import Theorems.hex_ee.hex_f5.Thm_PositivityTheory_ThK_SplitLoc_exists_compact_avg
import Theorems.hex_37.hex_27.Thm_PositivityTheory_ThK_SplitLoc_measureReal_KO_ne
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix Topology Filter
open scoped NNReal ENNReal Pointwise
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitLoc
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.GLDoubling
open GlobalTheory.IwahoriInj (Deep)
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
attribute [local instance 10000] GlobalTheory.SplitWeil.matrixMeasurableSpace
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k] {a : ℕ}
namespace PositivityTheory.ThK.SplitLoc
theorem _root_.solution (μ : Measure (GL (Fin a) k)) [μ.IsHaarMeasure] {ϖ : kˣ} (hϖ : IsUnif ϖ) {ν : kˣ →* ℂˣ} {e : ℕ}
    (hν : ¬ IsUnram ν) (he : CondLE ϖ e ν) (z : ℂ) {φ : Matrix (Fin a) (Fin a) k → ℂ}
    (hφ : φ ∈ SB (Matrix (Fin a) (Fin a) k)) :
    (Function.support fun m : {m : Fin a → ℤ // Antitone m} => ∫ g in cell k (Fin a) ϖ m.1, zint ν z φ g ∂μ).Finite ∧
      (μ.real (KO k (Fin a)) : ℂ) * shellSum μ ϖ ν z φ = ∫ g, ∫ x in KO k (Fin a), zint ν z φ (x * g) ∂μ ∂μ := by
  obtain ⟨C, hC, h0⟩ := exists_compact_avg μ hϖ hν z hφ
  have hf := continuous_zint he z hφ
  rw [shellSum_eq]
  refine finsum_cells μ hϖ hf hC (fun g hg => (h0 g hg).1) (measureReal_KO_ne μ) fun S hS hinv => ?_
  exact avg_setIntegral μ isCompact_KO hS (fun x g => zint ν z φ (x * g)) (hf.comp continuous_mul) _
    fun x hx => setIntegral_left μ hS.measurableSet x (fun g => (hinv x hx g).1) _
end PositivityTheory.ThK.SplitLoc
