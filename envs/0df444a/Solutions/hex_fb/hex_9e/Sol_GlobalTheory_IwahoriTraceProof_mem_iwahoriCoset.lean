-- Prove2me | solution 1 for GlobalTheory.IwahoriTraceProof.mem_iwahoriCoset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:02:02.590061+00:00
-- url     : https://prove2.me/submissions/7f35b5c1-8950-48aa-9013-9984629ae19d

import Mathlib
import Definitions.hex_2d.hex_fe.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IwahoriDoubleCosets
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelCasselmanHolds
import Definitions.hex_f4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantOrbit
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_43.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockTriangularOneAddMat
import Definitions.hex_f9.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsCharacterEigenvectorOfCommutingRepresentat
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriTraceOfBorelCasselman
import Theorems.hex_09.hex_11.Thm_GlobalTheory_IwahoriTraceProof_mem_unipO_iff
import Theorems.hex_67.hex_f6.Thm_GlobalTheory_IwahoriTraceProof_iwahori_factorisation
import Theorems.hex_88.hex_e1.Thm_GlobalTheory_SmGL_KOne_le_iwahori


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets
open GlobalTheory GlobalTheory.IwahoriTraceProof
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : Type} [Fintype n] [DecidableEq n] [LinearOrder n]
namespace GlobalTheory.IwahoriTraceProof
theorem _root_.solution {t : n → kˣ} (ht : Contracts t) (g : GL n k) :
    g ∈ iwahoriCoset t ↔ ∃ u ∈ unipB k n, u ∈ iwahori k n ∧ ∃ i ∈ iwahori k n, g = u * diagT k n t * i := by
  refine ⟨?_, fun ⟨u, _, hu, i, hi, e⟩ => ⟨u, hu, i, hi, e⟩⟩
  rintro ⟨a, ha, b, hb, rfl⟩
  obtain ⟨u, hu, d, hd, c, hc, rfl⟩ := iwahori_factorisation ha
  refine ⟨u, hu.1, (mem_unipO_iff hu.1).2 hu, _, mul_mem (mul_mem (diagT_mem_iwahori hd)
    (KOne_le_iwahori k n (ht.2 c hc).2)) hb, ?_⟩
  have : diagT k n t * diagT k n d = diagT k n d * diagT k n t := by rw [← map_mul, mul_comm, map_mul]
  calc u * diagT k n d * c * diagT k n t * b
      = u * (diagT k n d * diagT k n t) * ((diagT k n t)⁻¹ * c * diagT k n t) * b := by group
    _ = _ := by rw [← this]; group
end GlobalTheory.IwahoriTraceProof
