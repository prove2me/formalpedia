-- Prove2me | Theorems.hex_30.hex_d3.Thm_P2M_GlobalTheory_ParahoricConjBlocks_conj_toBlocks___b1cb4ac601e8
-- name    : P2M_GlobalTheory_ParahoricConjBlocks_conj_toBlocks___b1cb4ac601e8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:29:54.303977+00:00
-- url     : https://prove2.me/theorems/30d3c099-fb91-5060-a1ef-0da5051ff68a
-- title:
--   P2 M Global Theory Parahoric Conj Blocks conj to Blocks   b1cb4ac601e8: P2 M Global Theory Parahoric Conj Blocks conj to Blocks   b1cb4ac601e8
-- statement:
--   The P2 M Global Theory Parahoric Conj Blocks conj to Blocks   b1cb4ac601e8 construction uses the P2 M Global Theory Parahoric Conj Blocks conj to Blocks   b1cb4ac601e8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ValTwoBlockParahoricInfTorusConjBlockwise.lean#L182-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ValTwoBlockParahoricInfTorusConjBlockwise.lean#L182-L192

import Mathlib
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_4d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValTwoBlockParahoricInfTorusConjBlockwise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
noncomputable section
open GlobalTheory GlobalTheory.ParahoricConjBlocks
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] (ϖ : kˣ) (e : D → ℤ)
  (x : Matrix (A ⊕ D) (A ⊕ D) k)

theorem P2M_GlobalTheory_ParahoricConjBlocks_conj_toBlocks___b1cb4ac601e8 :
    (((mtor (A := A) ϖ e)⁻¹.val * x * (mtor (A := A) ϖ e).val : Matrix (A ⊕ D) (A ⊕ D) k)).toBlocks₂₂ =
      ((torusElt k D ϖ e)⁻¹.val * x.toBlocks₂₂ * (torusElt k D ϖ e).val : Matrix D D k) := by sorry

alias «GlobalTheory».«ParahoricConjBlocks».«conj_toBlocks₂₂» := P2M_GlobalTheory_ParahoricConjBlocks_conj_toBlocks___b1cb4ac601e8
