-- Prove2me | Theorems.hex_2b.hex_a8.Thm_GlobalTheory_Poinc_bddAct_int_and_cm
-- name    : GlobalTheory.Poinc.bddAct_int_and_cm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T12:38:34.313492+00:00
-- url     : https://prove2.me/theorems/2ba8e146-a721-5a1f-bb34-6233a52e6106
-- title:
--   Poinc: bdd Act int and cm
-- statement:
--   The Poinc construction uses the bdd Act int and cm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SqLeOfForallNonneg.lean#L140-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SqLeOfForallNonneg.lean#L140-L147

import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_80.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SqLeOfForallNonneg
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
open GlobalTheory GlobalTheory.Poinc
open NumberField

theorem GlobalTheory.Poinc.bddAct_int_and_cm : BddAct (id : ℤ → ℤ) ∧ ∀ (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E]
    (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E), BddAct H.bar := by sorry
