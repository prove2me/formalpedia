-- Prove2me | Theorems.hex_3a.hex_cb.Thm_GlobalTheory_AdjBlock_lifts_le
-- name    : GlobalTheory.AdjBlock.lifts_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:53:43.100329+00:00
-- url     : https://prove2.me/theorems/3acb8fca-2765-5252-adcb-ca575c8bcf07
-- title:
--   Adj Block: lifts le
-- statement:
--   The Adj Block construction uses the lifts le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftsEquivariant.lean#L167-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftsEquivariant.lean#L167-L181

import Mathlib
import Definitions.hex_8b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapRangeAdjointLeBlockSum
import Definitions.hex_7d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftsEquivariant
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.L2 Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory GlobalTheory.AdjBlock
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
variable {R} {F : Face D A}

theorem GlobalTheory.AdjBlock.lifts_le {s : ℕ} (hC : R.Char F) (hOk : A.fam.Ok s) (hT : HeckeOps R) (hL : HeckeUpLifts R)
    (hG : LiftsEquivariant R) (i : Fin D.R.m) (t : T) :
    (LinearMap.range (LinearMap.adjoint (R.thG i t))).comap (R.jV i t) ≤ (A.fam.L i t).ZHg A.X := by sorry
