-- Prove2me | solution 1 for GlobalTheory.StdLocZeta.StdSupp.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:52:05.04613+00:00
-- url     : https://prove2.me/submissions/01d30154-8f95-4320-b0ee-0eb67c3bed04

import Mathlib
import Definitions.hex_e3.hex_60.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_VolumeFlatSection
import Definitions.hex_b4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainStepIdentities
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_00.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowBlockIndicatorFromLtIff
import Definitions.hex_1b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EulerFactorEqOneOfExpAt
import Theorems.hex_15.hex_31.Thm_GlobalTheory_StdLocZeta_int_mul
import Theorems.hex_f5.hex_c2.Thm_GlobalTheory_StdLocZeta_cball_mul
import Theorems.hex_9c.hex_c4.Thm_P2M_GlobalTheory_StdLocZeta_toRows__mul_99c8505124f9
import Theorems.hex_66.hex_f9.Thm_P2M_GlobalTheory_StdLocZeta_toRows__mul_e4efe3775668
import Theorems.hex_5b.hex_de.Thm_GlobalTheory_StdLocZeta_valuation_det_KO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection
open scoped NNReal ENNReal
noncomputable section
attribute [local instance 2000] GlobalTheory.SplitWeil.matrixMeasurableSpace
open GlobalTheory GlobalTheory.StdLocZeta
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n n' : ℕ}
namespace GlobalTheory.StdLocZeta
namespace StdSupp
theorem _root_.solution {ϖ : kˣ} {c : ℕ} {x : Matrix (Fin n ⊕ Fin n') (Fin n) k} (h : StdSupp ϖ c x)
    {g : GL (Fin n) k} (hg : g ∈ KO k (Fin n)) : StdSupp ϖ c (x * g.val) := by
  have hgi := ((SplitFlip.mem_KO_iff g).1 hg).1
  refine ⟨?_, ?_, ?_⟩
  · rw [toRows₁_mul]; exact int_mul h.1 hgi
  · rw [toRows₁_mul, Matrix.det_mul, map_mul, h.2.1, valuation_det_KO hg, one_mul]
  · rw [toRows₂_mul]; exact cball_mul h.2.2 hgi
end StdSupp
end GlobalTheory.StdLocZeta
