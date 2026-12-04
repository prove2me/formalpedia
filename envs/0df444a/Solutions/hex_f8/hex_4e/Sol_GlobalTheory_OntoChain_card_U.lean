-- Prove2me | solution 1 for GlobalTheory.OntoChain.card_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:05:42.004504+00:00
-- url     : https://prove2.me/submissions/fdc0dfda-fcb8-4466-805c-617e82de3dc3

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Theorems.hex_45.hex_ca.Thm_GlobalTheory_OntoChain_leafLevelSq
import Theorems.hex_c1.hex_b4.Thm_Formalism_L2_Indef_Tree_card_piU_level
import Theorems.hex_ef.hex_d3.Thm_Formalism_L2_Indef_Tree_mirab_levelGroups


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
open GlobalTheory GlobalTheory.OntoChain
open Formalism.BasicNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
variable (c : OnConst) (a : ChainArgs D.what₂.LL (Fin D.R.m) R.nW)
namespace GlobalTheory.OntoChain
theorem _root_.solution (h : R.grp_record) : Nat.card (onOf R F c a).U =
    D.host.g 0 ^ (D.R.r * (D.R.r - 1) / 2 * D.R.f) * D.host.g 1 ^ (D.R.r * (D.R.r - 1) / 2 * D.R.f) := by
  classical
  obtain ⟨-, -, h3, h4, h5, h6⟩ := leafLevelSq (F := F) c a h
  rw [rank_eq, Nat.add_sub_cancel]
  exact card_piU_level (mirab_levelGroups _ _) _ _ _ h3 h4 h5 h6
end GlobalTheory.OntoChain
