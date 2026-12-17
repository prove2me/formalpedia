-- Prove2me | Theorems.hex_20.hex_88.Thm_P2M_GlobalTheory_InvAlg_Levels_red_eval__ac0865a39140
-- name    : P2M_GlobalTheory_InvAlg_Levels_red_eval__ac0865a39140
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:18:04.114105+00:00
-- url     : https://prove2.me/theorems/2088cbb8-fe0c-5fd2-84a8-189a160948fc
-- title:
--   P2 M Global Theory Inv Alg Levels red eval  ac0865a39140: P2 M Global Theory Inv Alg Levels red eval  ac0865a39140
-- statement:
--   The P2 M Global Theory Inv Alg Levels red eval  ac0865a39140 construction uses the P2 M Global Theory Inv Alg Levels red eval  ac0865a39140 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicCompletionEquivariantEquivOfLevelIsos.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicCompletionEquivariantEquivOfLevelIsos.lean#L28-L31

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_62.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorPowCompAdicCompletionMapToQuotientPow
import Definitions.hex_b1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionEquivariantEquivOfLevelIsos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.InvAlg GlobalTheory.InvAlg.Levels

theorem P2M_GlobalTheory_InvAlg_Levels_red_eval__ac0865a39140 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (I : Ideal A) {k n : ℕ} (h : k ≤ n)
    (x : AdicCompletion I A) :
    red (R := R) I h (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I k x := by sorry

alias «GlobalTheory».«InvAlg».«Levels».«red_evalₐ» := P2M_GlobalTheory_InvAlg_Levels_red_eval__ac0865a39140
