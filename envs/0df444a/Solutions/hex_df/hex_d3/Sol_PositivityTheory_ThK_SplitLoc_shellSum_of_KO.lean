-- Prove2me | solution 1 for PositivityTheory.ThK.SplitLoc.shellSum_of_KO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:57:52.40836+00:00
-- url     : https://prove2.me/submissions/2a13dcb2-c50b-4f1d-92c1-ac8a8c0eac80

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_22.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyDeepSubset
import Definitions.hex_8e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableZetaIntegrand
import Definitions.hex_70.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyConstantExtensionByZero
import Definitions.hex_fb.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsUpperProjectionInverseTranspose
import Theorems.hex_44.hex_c7.Thm_PositivityTheory_ThK_SplitLoc_continuous_zint
import Theorems.hex_f8.hex_1e.Thm_PositivityTheory_ThK_SplitLoc_shellSum_eq
import Theorems.hex_52.hex_e8.Thm_PositivityTheory_ThK_SplitLoc_finsum_cells
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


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
theorem _root_.solution (μ : Measure (GL (Fin a) k)) [μ.IsHaarMeasure] {ϖ : kˣ} (hϖ : IsUnif ϖ) {ν : kˣ →* ℂˣ}
    {e : ℕ} (he : CondLE ϖ e ν) (z : ℂ) {φ : Matrix (Fin a) (Fin a) k → ℂ}
    (hφ : φ ∈ SB (Matrix (Fin a) (Fin a) k)) (h0 : ∀ g, g ∉ KO k (Fin a) → zint ν z φ g = 0) :
    shellSum μ ϖ ν z φ = ∫ g, zint ν z φ g ∂μ := by
  have := (finsum_cells μ hϖ (continuous_zint he z hφ) isCompact_KO h0 one_ne_zero fun S _ _ => one_mul _).2
  rwa [one_mul, ← shellSum_eq] at this
end PositivityTheory.ThK.SplitLoc
