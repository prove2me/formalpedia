-- Prove2me | solution 1 for GlobalTheory.HolDS.eq_one_of_smul_haar_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:40:12.076138+00:00
-- url     : https://prove2.me/submissions/5d280e21-39fa-483e-9a86-08e29d772079

import Mathlib
import Definitions.hex_e4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InstSecondCountable
import Definitions.hex_62.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BlockOrdFinSumFinEquiv
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOneOfSmulHaarEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.HolDS Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.HolDS
namespace GlobalTheory.HolDS
theorem _root_.solution {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
    [BorelSpace H] [LocallyCompactSpace H] (ν : Measure H) [ν.IsHaarMeasure] {c : NNReal} (h : c • ν = ν) :
    c = 1 := by
  obtain ⟨K⟩ : Nonempty (TopologicalSpace.PositiveCompacts H) := inferInstance
  have h0 : ν K ≠ 0 := (Measure.measure_pos_of_nonempty_interior ν K.interior_nonempty).ne'
  have h1 : ν K ≠ ⊤ := K.isCompact.measure_lt_top.ne
  have h2 : (c : ENNReal) * ν K = 1 * ν K := by
    conv_rhs => rw [← h]
    rw [one_mul, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [ENNReal.mul_left_inj h0 h1] at h2
  exact_mod_cast h2
end GlobalTheory.HolDS
