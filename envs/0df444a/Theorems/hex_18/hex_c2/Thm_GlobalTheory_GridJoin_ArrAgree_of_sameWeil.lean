-- Prove2me | Theorems.hex_18.hex_c2.Thm_GlobalTheory_GridJoin_ArrAgree_of_sameWeil
-- name    : GlobalTheory.GridJoin.ArrAgree.of_sameWeil
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:02:00.139941+00:00
-- url     : https://prove2.me/theorems/18c2903a-cded-5522-b7ae-6f141cd743a4
-- title:
--   Arr Agree: of same Weil
-- statement:
--   The Arr Agree construction uses the of same Weil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOrthogonalSumLatticeSameLatticedSpace.lean#L381-L395
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOrthogonalSumLatticeSameLatticedSpace.lean#L381-L395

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

theorem GlobalTheory.GridJoin.ArrAgree.of_sameWeil {G₀ : GlobalTheory.Grid.GridPre R} {G G' : GlobalTheory.ChiGrid.GridData R.toLevCh sc} {W : G.Weil} {W₁ W₂ : G'.Weil}
    (h : SameWeil W W₁) (ho : W₂.om = W₁.om) (hv : W₂.vac = W₁.vac) (hc : W₂.cosVec = W₁.cosVec) (a : ArrAgree G₀ W₂) :
    ArrAgree G₀ W := by sorry
