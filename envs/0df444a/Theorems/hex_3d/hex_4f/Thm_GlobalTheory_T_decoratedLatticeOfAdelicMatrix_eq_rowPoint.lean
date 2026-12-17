-- Prove2me | Theorems.hex_3d.hex_4f.Thm_GlobalTheory_T_decoratedLatticeOfAdelicMatrix_eq_rowPoint
-- name    : GlobalTheory.T.decoratedLatticeOfAdelicMatrix_eq_rowPoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:26:55.055403+00:00
-- url     : https://prove2.me/theorems/3d4fcb0a-9156-5568-a9de-b938478cfa5c
-- title:
--   T: decorated Lattice Of Adelic Matrix eq row Point
-- statement:
--   The T construction uses the decorated Lattice Of Adelic Matrix eq row Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DecoratedLatticeOfAdelicMatrixEqRowPointStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DecoratedLatticeOfAdelicMatrixEqRowPointStatement.lean#L9-L10

import Mathlib
import Definitions.hex_2d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DecoratedLatticeOfAdelicMatrixEqRowPoint
import Definitions.hex_7b.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodSingle
import Definitions.hex_d7.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MovedReadingSameMapsBaseReadingAgrees
import Definitions.hex_c3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DecoratedLatticeOfAdelicMatrixEqRowPointStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.MiS GlobalTheory.Fam
open Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.decoratedLatticeOfAdelicMatrix_eq_rowPoint : ∀ {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} (I : GlobalTheory.Mem.Col2.TC B X), I.Ok → ∀ (a : I.ι) (y : GlobalTheory.Mem.Col2.TC.GA B (B.R.N B.R.m - 1)) (p : GlobalTheory.Mem.Col2.XPt (B.primes X) B.R I.sel (I.tup a)), GlobalTheory.Mem.Col2.TC.PtOf y p → GlobalTheory.TopVal.latOf I a y = GlobalTheory.Mem.Col2.toRow I.sel (I.tup a) p := by sorry
