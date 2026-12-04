-- Prove2me | Theorems.hex_26.hex_bd.Thm_GlobalTheory_GridJoin_NodeAgree_nodeMatch_of
-- name    : GlobalTheory.GridJoin.NodeAgree.nodeMatch_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:01:46.4076+00:00
-- url     : https://prove2.me/theorems/26bd85b2-ddbb-54e7-a806-93e866d219a1
-- title:
--   Node Agree: node Match of
-- statement:
--   The Node Agree construction uses the node Match of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOrthogonalSumLatticeSameLatticedSpace.lean#L369-L379
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOrthogonalSumLatticeSameLatticedSpace.lean#L369-L379

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReLatSelf
import Definitions.hex_fc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOrthogonalSumLatticeSameLatticedSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GridJoin
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {sc : GlobalTheory.ChiGrid.Consts}

theorem GlobalTheory.GridJoin.NodeAgree.nodeMatch_of {N : GlobalTheory.Grid.Node D} {G G' : GlobalTheory.ChiGrid.GridData R.toLevCh sc} {W : G.Weil} {W₁ W₂ : G'.Weil}
    (h : SameWeil W W₁) (hc : W₂.cart = W₁.cart) {X : GlobalTheory.ChiGrid.Node}
    (hb : X ≠ .top 0 → ∀ τ, ∃ σ : Equiv.Perm (Fin (G'.V X).rank), W₂.onb X τ = (W₁.onb X τ).submatrix id σ)
    (a : NodeAgree N W₂ X) : NodeMatch N W X := by sorry
