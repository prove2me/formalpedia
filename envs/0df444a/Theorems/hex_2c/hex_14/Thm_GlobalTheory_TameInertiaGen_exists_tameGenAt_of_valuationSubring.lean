-- Prove2me | Theorems.hex_2c.hex_14.Thm_GlobalTheory_TameInertiaGen_exists_tameGenAt_of_valuationSubring
-- name    : GlobalTheory.TameInertiaGen.exists_tameGenAt_of_valuationSubring
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:02:31.164792+00:00
-- url     : https://prove2.me/theorems/2c14a9c5-3458-5835-9cb2-bcefb1fe6747
-- title:
--   Tame Inertia Gen: exists tame Gen At of valuation Subring
-- statement:
--   The Tame Inertia Gen construction uses the exists tame Gen At of valuation Subring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTameGenAtOfValuationSubring.lean#L210-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTameGenAtOfValuationSubring.lean#L210-L260

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open GlobalTheory GlobalTheory.TameInertiaGen
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]

theorem GlobalTheory.TameInertiaGen.exists_tameGenAt_of_valuationSubring [IsAlgClosure E Ω] (A : ValuationSubring Ω) :
    ∃ γ : G E Ω, TameGenAt A γ := by sorry
