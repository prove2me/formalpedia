-- Prove2me | solution 1 for GlobalTheory.FilGrowth.kSpan_le_wtSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:30:57.02595+00:00
-- url     : https://prove2.me/submissions/2dddab0e-20b7-426e-8c02-c0fadccfd2e9

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_e8.hex_00.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_SumOfSquaresIdentityHolds
import Definitions.hex_ec.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightLeOfMemWtSpan
import Theorems.hex_89.hex_db.Thm_GlobalTheory_FilGrowth_exists_isWeight_word
import Theorems.hex_2f.hex_b6.Thm_Formalism_REAL_glRel_kRel
import Theorems.hex_98.hex_74.Thm_Formalism_REAL_kLow
import Theorems.hex_93.hex_91.Thm_Formalism_REAL_kWtBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.FilGrowth
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {n : ℕ} {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ V}
namespace GlobalTheory.FilGrowth
theorem _root_.solution (hE : GlRel E) (hU : KUnit ε E) {μ : Fin n → ℝ} {u : V}
    (hu : KHighest ε E μ u) : kSpan ε E u ≤ wtSpan E (Real.sqrt (ckv ε μ)) := by
  have hl := (kLow V n ε E μ u (glRel_kRel ε E hE) hu).1
  rw [hl]
  refine Submodule.span_le.2 ?_
  rintro y ⟨w, hw, rfl⟩
  have hmem : ew E w u ∈ kSpan ε E u := by
    rw [hl]; exact Submodule.subset_span ⟨w, hw, rfl⟩
  by_cases h0 : ew E w u = 0
  · rw [h0]; exact Submodule.zero_mem _
  obtain ⟨ν, hν⟩ := exists_isWeight_word hE hu.1 w
  have hb := kWtBound V n ε E μ ν u _ (glRel_kRel ε E hE) hU hu hmem h0 hν
  refine Submodule.subset_span ⟨ν, hν, fun a => ?_⟩
  apply Real.abs_le_sqrt
  refine le_trans ?_ hb
  unfold Formalism.REAL.nsq Formalism.REAL.dot
  rw [sq]
  exact Finset.single_le_sum (f := fun a => ν a * ν a) (fun i _ => mul_self_nonneg _)
    (Finset.mem_univ a)
end GlobalTheory.FilGrowth
