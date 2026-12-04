-- Prove2me | Theorems.hex_3a.hex_75.Thm_GlobalTheory_PDivGroup_frobTwistBaseChange_hom_app
-- name    : GlobalTheory.PDivGroup.frobTwistBaseChange_hom_app
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:10:31.994162+00:00
-- url     : https://prove2.me/theorems/3a753e1f-b257-59c0-b24c-8cafe31dd4b3
-- title:
--   PDiv Group: frob Twist Base Change hom app
-- statement:
--   The PDiv Group construction uses the frob Twist Base Change hom app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobTwistBaseChangeHomApp.lean#L306-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobTwistBaseChangeHomApp.lean#L306-L309

import Mathlib
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBaseChangePtsBijective
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ad.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFrobGBaseChange
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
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
open TensorProduct Coalgebra Bialgebra WithConv CategoryTheory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S] (h : (p : R) = 0)
  (G : PDivGroup p R) {H K : PDivGroup p R}
variable {G}
variable (h' : (p : S) = 0) [Algebra R S] (G)

theorem GlobalTheory.PDivGroup.frobTwistBaseChange_hom_app (n : ℕ) (x : (frobTwist h G).A n) :
    (frobTwistBaseChange h G h').hom.app n (((frobTwist h G).toBase S).app n x) =
      ((G.toBase S).frobTwist h h').app n x := by sorry
