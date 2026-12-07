-- Prove2me | Theorems.hex_33.hex_e8.Thm_GlobalTheory_T_vertexLattice_eqAt_mul_splitSupported
-- name    : GlobalTheory.T.vertexLattice_eqAt_mul_splitSupported
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:17:01.625006+00:00
-- url     : https://prove2.me/theorems/33e8182a-c1fc-5e3a-ae4e-60422366e606
-- title:
--   T: vertex Lattice eq At mul split Supported
-- statement:
--   The T construction uses the vertex Lattice eq At mul split Supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/VertexLatticeEqAtMulSplitSupportedStatement.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/VertexLatticeEqAtMulSplitSupportedStatement.lean#L20-L24

import Mathlib
import Definitions.hex_03.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VertexLatticeEqAtMulSplitSupported
import Mathlib
import Definitions.hex_f2.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitOff
import Definitions.hex_94.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VertexLatticeEqAtMulSplitSupportedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open scoped TensorProduct
open GlobalTheory.MovedDict Formalism.L2.Ker GlobalTheory.SignedHC
open scoped TensorProduct
open GlobalTheory.MovedDict Formalism.L2.Ker GlobalTheory.SignedHC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.vertexLattice_eqAt_mul_splitSupported : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : GlobalTheory.ChiGrid.Consts} {G : GlobalTheory.ChiGrid.GridData L sc} {W : G.Weil}
    (S : GridChoice W Set.univ) (X : Node), DefNode D.R.m X → ∀ (q : ℕ), q.Prime → ∀ e : Formalism.L2.Theta.AE D, IsSplitIdem D e →
    GlobalTheory.MovedKappaEx.OffPrime e q → ∀ g y : FinPt G X, SuppAt e (G.V X) g.1 →
    EqAt D q (GlobalTheory.SumSize.latAt S X (g * y)) (GlobalTheory.SumSize.latAt S X y) := by sorry
