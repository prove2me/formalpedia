-- Prove2me | Theorems.hex_25.hex_d8.Thm_P2M_GlobalTheory_FinPl_ExtZero_RowSB_inDual_sub__00130cba81a8
-- name    : P2M_GlobalTheory_FinPl_ExtZero_RowSB_inDual_sub__00130cba81a8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T01:32:42.541812+00:00
-- url     : https://prove2.me/theorems/25d8e98e-4283-54f1-995e-02006a7fc9e9
-- title:
--   P2 M Global Theory Fin Pl Ext Zero Row SB in Dual sub  00130cba81a8: P2 M Global Theory Fin Pl Ext Zero Row SB in Dual sub  00130cba81a8
-- statement:
--   The P2 M Global Theory Fin Pl Ext Zero Row SB in Dual sub  00130cba81a8 construction uses the P2 M Global Theory Fin Pl Ext Zero Row SB in Dual sub  00130cba81a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSchwartzBruhatHalfTargetBoxDualIndicator.lean#L59-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSchwartzBruhatHalfTargetBoxDualIndicator.lean#L59-L61

import Mathlib
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatIndLastKerRow
import Definitions.hex_d9.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSchwartzBruhatHalfTargetBoxDualIndicator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer InDual)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.ExtZero
open GlobalTheory.FinPl.ExtZero.RowSB
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {p : SplitPt D k} {n : Type} [Fintype n] [DecidableEq n]

theorem P2M_GlobalTheory_FinPl_ExtZero_RowSB_inDual_sub__00130cba81a8 {Λ : Submodule 𝒪[k] (n → k)} {η ξ : n → k} (h : InDual Λ η) (h' : InDual Λ ξ) :
    InDual Λ (η - ξ) := by sorry

alias «GlobalTheory».«FinPl».«ExtZero».«RowSB».«inDual_sub'» := P2M_GlobalTheory_FinPl_ExtZero_RowSB_inDual_sub__00130cba81a8
