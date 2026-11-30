-- Prove2me | solution 1 for GlobalTheory.ColEx.ev_map_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:22:12.401668+00:00
-- url     : https://prove2.me/submissions/ee959cff-3d30-4683-9745-468390934984

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_45.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_XMulMemSpanOfColemanLevelsStatement
import Definitions.hex_82.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColemanNormOperatorIterateSuccCongrFrobeniusStatement
import Definitions.hex_40.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvNormOpEqNrmStatement
import Definitions.hex_b8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsColemanLevelRingBasisOneAddXPowStatement
import Definitions.hex_72.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsAdicCompleteComapConstantCoeff
import Definitions.hex_97.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneAddXPowSubOneMem
import Theorems.hex_7e.hex_94.Thm_GlobalTheory_ChartRing_evalAdic_C
import Theorems.hex_36.hex_e8.Thm_GlobalTheory_ChartRing_evalAdic_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ChartRing.evalAdic_C
attribute [local simp] GlobalTheory.ChartRing.evalAdic_X



set_option autoImplicit false
open GlobalTheory.Col PowerSeries
open GlobalTheory GlobalTheory.ColEx
namespace GlobalTheory.ColEx
theorem _root_.solution : ∀ (R : Type) [CommRing R] (p m : ℕ) (τ : R →+* R) (g g' : PowerSeries R), ev R p m g = ev R p m g' → ev R p m (PowerSeries.map τ g) = ev R p m (PowerSeries.map τ g') := by
  intro R _ p m τ g g' hg
  have hc : PowerSeries.map τ (cyc R p m) = cyc R p m := by
    unfold cyc
    rw [Polynomial.hom_eval₂]
    have h1 : (PowerSeries.map τ).comp (PowerSeries.C (R := R)) = (PowerSeries.C (R := R)).comp τ := by
      ext a : 1; simp
    rw [h1, map_add, map_one, PowerSeries.map_X, ← Polynomial.eval₂_map, Polynomial.map_cyclotomic]
  rw [Ideal.Quotient.eq] at hg ⊢
  rw [← map_sub]
  obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.1 hg
  rw [← hc', map_mul, hc]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
end GlobalTheory.ColEx
