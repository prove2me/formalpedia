-- Prove2me | Theorems.hex_08.hex_ff.Thm_P2M_GlobalTheory_SeeSawFold_theta_sum__20ebe0ea45f5
-- name    : P2M_GlobalTheory_SeeSawFold_theta_sum__20ebe0ea45f5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T01:30:37.265298+00:00
-- url     : https://prove2.me/theorems/08ff9588-b56e-59b2-9145-9a176853d782
-- title:
--   P2 M Global Theory See Saw Fold theta sum  20ebe0ea45f5: P2 M Global Theory See Saw Fold theta sum  20ebe0ea45f5
-- statement:
--   The P2 M Global Theory See Saw Fold theta sum  20ebe0ea45f5 construction uses the P2 M Global Theory See Saw Fold theta sum  20ebe0ea45f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaConstMul.lean#L47-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaConstMul.lean#L47-L54

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_90.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastDat
import Definitions.hex_b4.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaConstMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain
noncomputable section
open GlobalTheory GlobalTheory.SeeSawFold
variable {D : D7}

theorem P2M_GlobalTheory_SeeSawFold_theta_sum__20ebe0ea45f5 {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {ι : Type*} (s : Finset ι) (F : ι → WO S T → ℂ)
    (hF : ∀ i ∈ s, IsThetaFunO ψ S T (F i)) : IsThetaFunO ψ S T (fun w => ∑ i ∈ s, F i w) := by sorry

alias «GlobalTheory».«SeeSawFold».«theta_sum'» := P2M_GlobalTheory_SeeSawFold_theta_sum__20ebe0ea45f5
