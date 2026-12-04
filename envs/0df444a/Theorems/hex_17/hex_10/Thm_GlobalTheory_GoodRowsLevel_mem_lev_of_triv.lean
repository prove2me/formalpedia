-- Prove2me | Theorems.hex_17.hex_10.Thm_GlobalTheory_GoodRowsLevel_mem_lev_of_triv
-- name    : GlobalTheory.GoodRowsLevel.mem_lev_of_triv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:01:37.838494+00:00
-- url     : https://prove2.me/theorems/17102c5a-5ae9-5e81-9a00-7395ea5c4593
-- title:
--   Good Rows Level: mem lev of triv
-- statement:
--   The Good Rows Level construction uses the mem lev of triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GoodRowsLevelSubPrincipalLevelHilbertModel.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GoodRowsLevelSubPrincipalLevelHilbertModel.lean#L12-L22

import Mathlib
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_78.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicativeInnerProductModel
import Definitions.hex_63.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodRowsLevelSubPrincipalLevelHilbertModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult MeasureTheory NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GoodRowsLevel
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.GoodRowsLevel.mem_lev_of_triv (R : RealDat D A Ks) (P : LevelP R.Pg D.R.r ℂ) {x : GL (Fin (Yc D 0).rank) (EAf D)}
    (hx : x ∈ Formalism.L2.DIV.lev D.sp.cm (Yc D 0).gram (R.βY 0) (R.dat0 R.triv)) :
    x ∈ Formalism.L2.DIV.lev D.sp.cm (Yc D 0).gram (R.βY 0) (R.dat0 P) ∧
      levFn (R.βY 0) (R.dat0 P) x = levFn (R.βY 0) (R.dat0 R.triv) x := by sorry
