-- Prove2me | Theorems.hex_08.hex_72.Thm_GlobalTheory_GaugeRightInv_isGaugeSub_map_mul_right
-- name    : GlobalTheory.GaugeRightInv.isGaugeSub_map_mul_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:42:27.141418+00:00
-- url     : https://prove2.me/theorems/0872af16-f71c-5f64-8dd9-b66fb9b19268
-- title:
--   Gauge Right Inv: is Gauge Sub map mul right
-- statement:
--   The Gauge Right Inv construction uses the is Gauge Sub map mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsRiemannianHaarOnSubgroupMapMulRightUnitary.lean#L126-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsRiemannianHaarOnSubgroupMapMulRightUnitary.lean#L126-L167

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRiemannianHaarOnSubgroupMapMulRightUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.GaugeRightInv
open Topology

theorem GlobalTheory.GaugeRightInv.isGaugeSub_map_mul_right (n : ℕ) (ε : Fin n → Bool) (M : Subgroup (Formalism.REAL.UJ ε)) (d : ℕ)
    (μ : Measure (Formalism.REAL.UJ ε)) (hM : IsClosed (M : Set (Formalism.REAL.UJ ε)))
    (hμ : IsGaugeSub (M : Set (Formalism.REAL.UJ ε)) d μ) (l : Formalism.REAL.UJ ε) (hlM : l ∈ M) (hlK : l ∈ maxK ε) :
    μ.map (fun g => g * l) = μ := by sorry
