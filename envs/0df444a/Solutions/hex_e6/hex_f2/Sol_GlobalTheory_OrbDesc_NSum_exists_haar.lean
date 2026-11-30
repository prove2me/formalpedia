-- Prove2me | solution 1 for GlobalTheory.OrbDesc.NSum.exists_haar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:46:48.60558+00:00
-- url     : https://prove2.me/submissions/46d2cd4a-2dbf-47ea-b2cd-e8e519415016

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
import Definitions.hex_df.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumUnipotentConjEqZeroOfConstantTermZero
import Theorems.hex_66.hex_3e.Thm_GlobalTheory_OrbDesc_NSum_exists_haar_of_le
import Theorems.hex_1b.hex_83.Thm_GlobalTheory_OrbDesc_NSum_measurable_of_continuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbDesc GlobalTheory.OrbDesc.NSum
variable {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [MeasurableSpace K]
  [BorelSpace K] {a b : ℕ}
namespace GlobalTheory.OrbDesc.NSum
theorem _root_.solution [LocallyCompactSpace K] : ∃ μ : Measure (Fin a → Fin b → K), μ.IsAddHaarMeasure := by
  refine exists_haar_of_le (Fin a → Fin b → K) ?_ ?_
  · exact fun s hs => @measurable_of_continuous K _ _ _ _ _ a b (Fin a → Fin b → K) _ (borel _)
      (@BorelSpace.mk _ _ (borel _) rfl) id continuous_id s hs
  · intro C hC
    refine ⟨Set.univ.pi fun i => Set.univ.pi fun j => closure ((fun X => X i j) '' C), ?_, ?_, ?_⟩
    · exact fun X hX i _ j _ => subset_closure ⟨X, hX, rfl⟩
    · exact isCompact_univ_pi fun i => isCompact_univ_pi fun j => (hC.image (by fun_prop)).closure
    · exact MeasurableSet.univ_pi fun i => MeasurableSet.univ_pi fun j => isClosed_closure.measurableSet
end GlobalTheory.OrbDesc.NSum
