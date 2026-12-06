-- Prove2me | Theorems.hex_0c.hex_d5.Thm_GlobalTheory_ChainCells_vol_dcell_and_disjoint
-- name    : GlobalTheory.ChainCells.vol_dcell_and_disjoint
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:42:52.310245+00:00
-- url     : https://prove2.me/theorems/0cd5c110-0c94-59f3-9513-5c2e6157a17c
-- title:
--   Chain Cells: vol dcell and disjoint
-- statement:
--   The Chain Cells construction uses the vol dcell and disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TwistedPlaceDoubleCosetVolumeAndDisjoint.lean#L16-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TwistedPlaceDoubleCosetVolumeAndDisjoint.lean#L16-L35

import Mathlib
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_e0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasureRealDoubleCosetEqRelIndexConjMulStatement
import Definitions.hex_1c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenIsCompactTwoBlockParahoricSubgroupStatement
import Definitions.hex_c9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexTwoBlockParahoricConjTorusDiagElementStatement
import Definitions.hex_87.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexConjUniformizerPowerDiagonalGLReindexStatement
import Definitions.hex_77.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairwiseDisjointParahoricTorusDoubleCosetAntitonStatement
import Definitions.hex_6a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TwistedPlaceDoubleCosetVolumeAndDisjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection
  GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
open GlobalTheory GlobalTheory.ChainCells

theorem GlobalTheory.ChainCells.vol_dcell_and_disjoint : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ϖ : kˣ), valuation k (ϖ : k) = uniformizer k →
  ∀ (r l t : ℕ) [MeasurableSpace (GL (Fin r ⊕ Blocks l t) k)] [BorelSpace (GL (Fin r ⊕ Blocks l t) k)]
    (m : Measure (GL (Fin r ⊕ Blocks l t) k)) [m.IsHaarMeasure], m (parahoric k (Fin r) (Blocks l t)) = 1 →
  ∀ [MeasurableSpace (GL (Fin (l * t)) k)] [BorelSpace (GL (Fin (l * t)) k)] (μK : Measure (GL (Fin (l * t)) k))
    [μK.IsHaarMeasure], μK (KO k (Fin (l * t))) = 1 →
  (∀ e : Fin (l * t) → ℤ, m.real (dcell ϖ (e ∘ (blkEquiv l t).symm)) =
    (resCard k : ℝ) ^ ((r : ℤ) * sumAbs e) * μK.real (cell k (Fin (l * t)) ϖ e)) ∧
  Pairwise (Function.onFun Disjoint fun e : {e : Fin (l * t) → ℤ // Antitone e} =>
    (dcell ϖ (e.1 ∘ (blkEquiv l t).symm) : Set (GL (Fin r ⊕ Blocks l t) k))) := by sorry
