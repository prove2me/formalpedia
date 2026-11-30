-- Prove2me | Theorems.hex_1c.hex_a8.Thm_Formalism_MainNotions_DIV_Inh_of_ProvA
-- name    : Formalism.MainNotions.DIV.Inh.of_ProvA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:50:33.782162+00:00
-- url     : https://prove2.me/theorems/1ca8eff6-a515-5faa-a5ed-1aa7201186c8
-- title:
--   Inh: of Prov A
-- statement:
--   The Inh construction uses the of Prov A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/THProvA.lean#L791-L793
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/THProvA.lean#L791-L793

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_06.hex_af.Def_Lemmata_ProductIdentities_ProdInvZpowMulOfProdZpowEqOne
import Definitions.hex_e7.hex_75.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.BasicNotions.TH
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
variable (p q : ℕ)
variable {p q}
variable (p q)

theorem Formalism.MainNotions.DIV.Inh.of_ProvA (X : ProvA) : (∀ p q r s, Nonempty (FockData (X.grp (p * r + q * s) (p * s + q * r)) (X.grp p q) (X.grp r s))) ∧
    ∀ p q, Nonempty (DSRep (X.grp p q)) := by sorry
