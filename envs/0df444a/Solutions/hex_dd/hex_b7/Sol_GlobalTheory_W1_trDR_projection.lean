-- Prove2me | solution 1 for GlobalTheory.W1.trDR_projection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:15:36.676526+00:00
-- url     : https://prove2.me/submissions/2fe58c99-6284-4c4c-ae71-18c962f8be6b

import Mathlib
import Definitions.hex_63.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KaehlerOneFormsToExtensionDeRhamMulSelf
import Definitions.hex_16.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormsBaseChangeStatement
import Definitions.hex_4e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamFormTraceExistsUniqueStatement
import Definitions.hex_d5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamFormTraceProjectionFormula
import Theorems.hex_48.hex_eb.Thm_GlobalTheory_T_deRhamFormTrace_exists_unique
import Theorems.hex_35.hex_4b.Thm_GlobalTheory_T_mapDR_span_and_linearIndependent_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.W1 GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory GlobalTheory.W1
namespace GlobalTheory.W1
theorem _root_.solution : ∀ (k K L : Type) [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L] [FiniteDimensional K L], ∀ (α : DR k K) (β : DR k L),
    trDR k K L (mapDR k K L α * β) = α * trDR k K L β ∧ trDR k K L (β * mapDR k K L α) = trDR k K L β * α := by
  intro k K L _ _ _ _ _ _ _ _ _ α β
  obtain ⟨m, b, ω, rfl⟩ := (GlobalTheory.T.mapDR_span_and_linearIndependent_baseChange k K L).1 β
  have hT := (GlobalTheory.T.deRhamFormTrace_exists_unique k K L).1
  constructor
  · rw [Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, ← map_mul, hT, hT, mul_smul_comm]
  · rw [Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, ← map_mul, hT, hT, smul_mul_assoc]
end GlobalTheory.W1
