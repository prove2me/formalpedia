-- Prove2me | Theorems.hex_2b.hex_1a.Thm_PositivityTheory_ThKF0_LatSum_mem_latPi
-- name    : PositivityTheory.ThKF0.LatSum.mem_latPi
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:13:55.212691+00:00
-- url     : https://prove2.me/theorems/2b1a58af-0f65-5981-ae18-b7241b940727
-- title:
--   Lat Sum: mem lat Pi
-- statement:
--   The Lat Sum construction uses the mem lat Pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/AdelicThetaSumNormLePolynomialScale.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/AdelicThetaSumNormLePolynomialScale.lean#L21-L29

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_05.hex_80.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_AdelicThetaSumNormLePolynomialScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open scoped Classical
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.LatSum
open mixedEmbedding

theorem PositivityTheory.ThKF0.LatSum.mem_latPi (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (y : κ → F)
    (hy : ∀ i, IsIntegral ℤ (y i)) : (fun i => mixedEmbedding F (y i)) ∈ latPi F κ := by sorry
