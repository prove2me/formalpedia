-- Prove2me | Theorems.hex_0e.hex_15.Thm_GlobalTheory_UnramEmb_nonempty_emb
-- name    : GlobalTheory.UnramEmb.nonempty_emb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:41:54.68288+00:00
-- url     : https://prove2.me/theorems/0e15af4c-aa68-5346-a92e-404b88c4fb1f
-- title:
--   Unram Emb: nonempty emb
-- statement:
--   The Unram Emb construction uses the nonempty emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEmbCompEq.lean#L12-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEmbCompEq.lean#L12-L26

import Mathlib
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_d4.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfInertCore
import Definitions.hex_2f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbCompEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.UnramEmb

theorem GlobalTheory.UnramEmb.nonempty_emb (E : Type) [Field E] [NumberField E] (p : ℕ) [hp : Fact p.Prime]
    (h : ¬ (p : ℤ) ∣ discr E) : Nonempty (E →+* KW p) := by sorry
