-- Prove2me | Theorems.hex_0e.hex_c5.Thm_GlobalTheory_PDivGroup_dualBaseChange_toBase
-- name    : GlobalTheory.PDivGroup.dualBaseChange_toBase
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:20:46.17226+00:00
-- url     : https://prove2.me/theorems/0ec54028-5284-5a98-bf58-ce87adb18816
-- title:
--   PDiv Group: dual Base Change to Base
-- statement:
--   The PDiv Group construction uses the dual Base Change to Base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobTwistBaseChangeHomApp.lean#L136-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobTwistBaseChangeHomApp.lean#L136-L140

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
variable {p : ℕ} {O O' O'' : Type} [CommRing O] [CommRing O'] [CommRing O''] [Algebra O O']
  {G : PDivGroup p O}
variable [Fact p.Prime]

theorem GlobalTheory.PDivGroup.dualBaseChange_toBase (n : ℕ) (χ : CartierDual O (G.A n)) (a : G.A n) :
    ((PerfdLat.dualBaseChange O' G).hom.app n ((G.dual.toBase O').app n χ)).ofConv
      ((G.toBase O').app n a) = algebraMap O O' (χ a) := by sorry
