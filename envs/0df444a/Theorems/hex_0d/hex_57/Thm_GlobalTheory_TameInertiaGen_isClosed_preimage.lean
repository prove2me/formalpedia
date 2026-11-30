-- Prove2me | Theorems.hex_0d.hex_57.Thm_GlobalTheory_TameInertiaGen_isClosed_preimage
-- name    : GlobalTheory.TameInertiaGen.isClosed_preimage
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:08:47.792485+00:00
-- url     : https://prove2.me/theorems/0d57d0d4-d21a-4bcd-a1e9-68d222885197
-- title:
--   Tame Inertia Gen: is Closed preimage
-- statement:
--   The Tame Inertia Gen construction uses the is Closed preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTameGenAtOfValuationSubring.lean#L194-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTameGenAtOfValuationSubring.lean#L194-L208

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

theorem GlobalTheory.TameInertiaGen.isClosed_preimage [IsAlgClosure E Ω] (A : ValuationSubring Ω) {r : Ωˣ} {N p : ℕ} (hN : N ≠ 0)
    (hr : (r : Ω) ^ N = p) (s : Set (Ωˣ ⧸ A.principalUnitGroup)) :
    IsClosed (tameChar (E := E) A hN hr ⁻¹' s) := by sorry
