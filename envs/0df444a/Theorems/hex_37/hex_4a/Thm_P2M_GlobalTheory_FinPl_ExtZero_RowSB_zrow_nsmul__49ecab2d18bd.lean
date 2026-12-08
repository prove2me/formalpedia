-- Prove2me | Theorems.hex_37.hex_4a.Thm_P2M_GlobalTheory_FinPl_ExtZero_RowSB_zrow_nsmul__49ecab2d18bd
-- name    : P2M_GlobalTheory_FinPl_ExtZero_RowSB_zrow_nsmul__49ecab2d18bd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T01:31:34.182652+00:00
-- url     : https://prove2.me/theorems/374a32a7-b332-5541-bd19-2df981b4d0e0
-- title:
--   P2 M Global Theory Fin Pl Ext Zero Row SB zrow nsmul  49ecab2d18bd: P2 M Global Theory Fin Pl Ext Zero Row SB zrow nsmul  49ecab2d18bd
-- statement:
--   The P2 M Global Theory Fin Pl Ext Zero Row SB zrow nsmul  49ecab2d18bd construction uses the P2 M Global Theory Fin Pl Ext Zero Row SB zrow nsmul  49ecab2d18bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSchwartzBruhatHalfTargetBoxDualIndicator.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSchwartzBruhatHalfTargetBoxDualIndicator.lean#L51-L53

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

theorem P2M_GlobalTheory_FinPl_ExtZero_RowSB_zrow_nsmul__49ecab2d18bd {T L : HSp D} (β : Frame p T n) (ζ : Fin L.rank → D.host.E) (m : ℕ) (x : WO T L) :
    zrow β ζ (m • x) = m • zrow β ζ x := by sorry

alias «GlobalTheory».«FinPl».«ExtZero».«RowSB».«zrow_nsmul'» := P2M_GlobalTheory_FinPl_ExtZero_RowSB_zrow_nsmul__49ecab2d18bd
