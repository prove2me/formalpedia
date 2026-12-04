-- Prove2me | Theorems.hex_28.hex_09.Thm_GlobalTheory_RealIndexBound_onto_built
-- name    : GlobalTheory.RealIndexBound.onto_built
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:52:52.734455+00:00
-- url     : https://prove2.me/theorems/2809c966-9ba0-536b-8969-485bbc8475b5
-- title:
--   Real Index Bound: onto built
-- statement:
--   The Real Index Bound construction uses the onto built property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotOntoOfCharAlone.lean#L78-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotOntoOfCharAlone.lean#L78-L94

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_25.hex_16.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_ExistsCharNotOnto
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_3b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotOntoOfCharAlone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.RealIndexBound
open Formalism.BasicNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open GlobalTheory.OntoChain GlobalTheory.RealIndexBoundProbe
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
variable {P : Type} [Group P] [Finite P] {c : OnConst}

theorem GlobalTheory.RealIndexBound.onto_built {s : ℕ} (c : OnConst) (a : ChainArgs D.what₂.LL (Fin D.R.m) R.nW) (C CH : ℝ)
    (hOk : A.fam.Ok s) (hC : R.Char F) (hI : R.LIntegral) (hRk : RankRows ((R.toCx F).data F.cr false))
    (hY : LeafYBound (onOf R F c a))
    (hSp : LeafSpan (onOf R F c a)) (hS : LeafLemmaS (onOf R F c a)) (hT0 : LatticeIndexBoundAtPairs (onOf R F c a))
    (hD : LeafData (onOf R F c a)) (hJ : LeafRankJ (onOf R F c a)) (h2 : LeafTW2 (onOf R F c a))
    (h1 : LeafTW1 (onOf R F c a)) (hSh : LeafShareI (onOf R F c a)) (hBS : LeafBadShare (onOf R F c a))
    (hG : LeafDepthGood (R.num F C CH) (onOf R F c a)) (hR : LeafDepthRam (R.num F C CH) (onOf R F c a))
    (h2p : LeafDepth2 (R.num F C CH) (onOf R F c a)) (hL : LeafDepthLevel (R.num F C CH) (onOf R F c a))
    (hPg : LeafPage (onOf R F c a)) (hSz : LeafSizes (onOf R F c a)) (hX : LeafX (onOf R F c a))
    (hBad : LeafBad (onOf R F c a)) (hJS : LeafJSum (onOf R F c a)) (hJE : LeafJExp (R.num F C CH) (onOf R F c a))
    (hCE : c.CE ≤ C) (tE1 : ErrorConstantMatchesDefinition (R.num F C CH) (onOf R F c a) C) :
    ((withErr R (onOf R F c a).errOn).Char F ∧ (withErr R (onOf R F c a).errOn).LOnto F C CH) ∧
      (TieErr (onOf R F c a) → R.LOnto F C CH) := by sorry
