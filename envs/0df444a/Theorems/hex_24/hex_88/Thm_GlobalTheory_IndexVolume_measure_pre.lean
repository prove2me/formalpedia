-- Prove2me | Theorems.hex_24.hex_88.Thm_GlobalTheory_IndexVolume_measure_pre
-- name    : GlobalTheory.IndexVolume.measure_pre
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:08:37.986105+00:00
-- url     : https://prove2.me/theorems/2488187f-23b8-57d6-9104-3402ecf88e38
-- title:
--   Index Volume: measure pre
-- statement:
--   The Index Volume construction uses the measure pre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableSetPreSingleton.lean#L202-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableSetPreSingleton.lean#L202-L220

import Mathlib
import Definitions.hex_bf.hex_0b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_GLVolumeIndex
import Definitions.hex_bb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableSetPreSingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndexVolume
open MeasureTheory Matrix Finset ValuativeRel
open Formalism.MainNotions.ZetaProductPairs (qE zetaProd idxPar Lpair)
open GlobalTheory.IndefiniteRowSideFullHecke.GLVolumeIndex
open scoped Classical
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F] (ν : Measure F) [ν.IsAddHaarMeasure]

theorem GlobalTheory.IndexVolume.measure_pre (hν : ν (𝒪[F] : Set F) = 1) {m n : Type} [Fintype m] [Fintype n]
    (S : Set (Matrix m n 𝓀[F])) :
    volAdd ν m n (pre S) =
      Nat.card S * (Nat.card 𝓀[F] : ENNReal)⁻¹ ^ (Fintype.card m * Fintype.card n) := by sorry
