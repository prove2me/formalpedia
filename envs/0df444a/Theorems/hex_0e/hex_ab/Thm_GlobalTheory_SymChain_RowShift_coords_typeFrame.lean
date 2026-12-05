-- Prove2me | Theorems.hex_0e.hex_ab.Thm_GlobalTheory_SymChain_RowShift_coords_typeFrame
-- name    : GlobalTheory.SymChain.RowShift.coords_typeFrame
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:21:57.301279+00:00
-- url     : https://prove2.me/theorems/0eab4734-486e-53bf-899f-52d022cec19b
-- title:
--   Row Shift: coords type Frame
-- statement:
--   The Row Shift construction uses the coords type Frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymLevelChainTestFunctionAddRow.lean#L140-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymLevelChainTestFunctionAddRow.lean#L140-L158

import Mathlib
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AllPositions
import Definitions.hex_d2.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedDepthOneLevelCharacterClosedForm
import Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymLevelChainTestFunctionAddRow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain
open GlobalTheory GlobalTheory.SymChain GlobalTheory.SymChain.RowShift
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {s κ : ℕ} (S : SymData k s κ) (t : Type) [Fintype t] [DecidableEq t]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.SymChain.RowShift.coords_typeFrame {ι ι' n n' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n]
    [DecidableEq n] [Fintype n'] [DecidableEq n'] {c c' : ℕ} (ϖ : kˣ) (o : ι ≃ n ⊕ Fin c) (o' : ι' ≃ n' ⊕ Fin c')
    (x : Matrix (n ⊕ Fin c) (n' ⊕ Fin c') k) (a : ι) (b : ι') :
    (typeFrame ϖ o).coords (typeFrame ϖ o') x a b =
      Sum.elim (fun _ => 1) (fun i : Fin c => (((ϖ ^ (i.val + 1))⁻¹ : kˣ) : k)) (o a) * x (o a) (o' b) *
        Sum.elim (fun _ => 1) (fun i : Fin c' => ((ϖ ^ (i.val + 1) : kˣ) : k)) (o' b) := by sorry
