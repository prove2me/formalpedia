-- Prove2me | Theorems.hex_2b.hex_f0.Thm_P2M_GlobalTheory_ParahoricConjBlocks_conj_toBlocks___e323a921bf26
-- name    : P2M_GlobalTheory_ParahoricConjBlocks_conj_toBlocks___e323a921bf26
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:45:15.270788+00:00
-- url     : https://prove2.me/theorems/2bf00651-3d91-489c-a2c6-e5b7013c4b28
-- title:
--   P2 M Global Theory Parahoric Conj Blocks conj to Blocks   e323a921bf26: P2 M Global Theory Parahoric Conj Blocks conj to Blocks   e323a921bf26
-- statement:
--   The P2 M Global Theory Parahoric Conj Blocks conj to Blocks   e323a921bf26 construction uses the P2 M Global Theory Parahoric Conj Blocks conj to Blocks   e323a921bf26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ValTwoBlockParahoricInfTorusConjBlockwise.lean#L175-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ValTwoBlockParahoricInfTorusConjBlockwise.lean#L175-L180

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

theorem P2M_GlobalTheory_ParahoricConjBlocks_conj_toBlocks___e323a921bf26 (i : D) (j : A) :
    (((mtor (A := A) ϖ e)⁻¹.val * x * (mtor (A := A) ϖ e).val : Matrix (A ⊕ D) (A ⊕ D) k)).toBlocks₂₁ i j =
      (ϖ : k) ^ (-e i) * x.toBlocks₂₁ i j := by sorry

alias «GlobalTheory».«ParahoricConjBlocks».«conj_toBlocks₂₁» := P2M_GlobalTheory_ParahoricConjBlocks_conj_toBlocks___e323a921bf26
