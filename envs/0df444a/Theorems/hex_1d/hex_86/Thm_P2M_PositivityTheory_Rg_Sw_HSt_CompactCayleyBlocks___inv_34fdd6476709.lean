-- Prove2me | Theorems.hex_1d.hex_86.Thm_P2M_PositivityTheory_Rg_Sw_HSt_CompactCayleyBlocks___inv_34fdd6476709
-- name    : P2M_PositivityTheory_Rg_Sw_HSt_CompactCayleyBlocks___inv_34fdd6476709
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:27:57.475475+00:00
-- url     : https://prove2.me/theorems/1d86a377-374f-59c1-869c-faef3162a1ed
-- title:
--   P2 M Positivity Theory Rg Sw HSt Compact Cayley Blocks   inv 34fdd6476709: P2 M Positivity Theory Rg Sw HSt Compact Cayley Blocks   inv 34fdd6476709
-- statement:
--   The P2 M Positivity Theory Rg Sw HSt Compact Cayley Blocks   inv 34fdd6476709 construction uses the P2 M Positivity Theory Rg Sw HSt Compact Cayley Blocks   inv 34fdd6476709 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/MultiplicityOneTestOperators.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/MultiplicityOneTestOperators.lean#L52-L54

import Definitions.hex_4e.hex_f9.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_DifferentiableHf
import Definitions.hex_b1.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_MultiplicityOneTestOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.CompactCayleyBlocks
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.LoweringDerivative
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {Kg : Type} [Group Kg] [TopologicalSpace Kg] [IsTopologicalGroup Kg] [CompactSpace Kg] [MeasurableSpace Kg]
  [BorelSpace Kg] (μ : Measure Kg) [μ.IsHaarMeasure] (ι : Kg →* M2 n) (hK : ∀ g, InK g ↔ ∃ k, ι k = g)

theorem P2M_PositivityTheory_Rg_Sw_HSt_CompactCayleyBlocks___inv_34fdd6476709 (k : Kg) : ι k⁻¹ = (ι k)⁻¹ := by sorry

alias «PositivityTheory».«Rg».«Sw».«HSt».«CompactCayleyBlocks».«ι_inv» := P2M_PositivityTheory_Rg_Sw_HSt_CompactCayleyBlocks___inv_34fdd6476709
