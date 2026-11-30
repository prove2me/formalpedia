-- Prove2me | solution 1 for GlobalTheory.HWL.SeriesEval.ev_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:44:20.840682+00:00
-- url     : https://prove2.me/submissions/0af2e536-1388-43a3-ae34-0a37d70ef1af

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_c2.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueFixedPointOfAdicContraction
import Definitions.hex_49.hex_d2.Def_ReciprocityTheory_AdicCompleteness_IsAdicCompleteComapConstantCoeff
import Definitions.hex_7b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueEv
import Theorems.hex_95.hex_21.Thm_GlobalTheory_HWL_SeriesEval_exists_div

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.SeriesEval
open PowerSeries IsLocalRing Filter Topology
variable {O : Type*} [CommRing O] [IsLocalRing O]
variable [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]
variable {L : Type*} [CommRing L] [Algebra O L]
namespace GlobalTheory.HWL.SeriesEval
theorem _root_.solution {c : O} (hc : c ∈ maximalIdeal O) (x : L⟦X⟧)
    (hx : constantCoeff x = algebraMap O L c) :
    ∃ z : L⟦X⟧, ∀ b : O⟦X⟧, ∃ (r : O) (q : O⟦X⟧), ∀ ev : O⟦X⟧ →ₐ[O] L⟦X⟧, ev X = x →
      ev b = C (algebraMap O L r) + X * (z * ev q) := by
  refine ⟨mk fun p => coeff (p + 1) x, fun b => ?_⟩
  obtain ⟨r, q, rfl⟩ := exists_div hc b
  refine ⟨r, q, fun ev hev => ?_⟩
  have hC : ∀ r, ev (C r) = C (algebraMap O L r) := fun r =>
    (ev.commutes r).trans PowerSeries.algebraMap_apply
  rw [map_add, map_mul, map_sub, hC, hC, hev, ← hx, ← mul_assoc]
  congr 2
  rw [sub_eq_iff_eq_add]
  exact eq_X_mul_shift_add_const x
end GlobalTheory.HWL.SeriesEval
