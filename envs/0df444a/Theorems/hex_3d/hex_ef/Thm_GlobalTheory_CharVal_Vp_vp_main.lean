-- Prove2me | Theorems.hex_3d.hex_ef.Thm_GlobalTheory_CharVal_Vp_vp_main
-- name    : GlobalTheory.CharVal.Vp.vp_main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:03:09.390152+00:00
-- url     : https://prove2.me/theorems/3deffc66-95e4-5e06-8dc9-eea18a32dc57
-- title:
--   Vp: vp main
-- statement:
--   The Vp construction uses the vp main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ConjPConjP.lean#L91-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ConjPConjP.lean#L91-L108

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjPConjP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.CharVal GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
open nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.CharVal GlobalTheory.CharVal.Vp
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.CharVal.Vp.vp_main : ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)), P ≠ conjPrime₂ P → (∃ J : Submodule (𝓞 E) E, (∀ x, x ∈ J ↔ star x ∈ vpIdeal P) ∧ vpIdeal P * J = 1) ∧ MaxV P (vpIdeal P) (WithZero.exp (-1 : ℤ)) ∧ MaxV (conjPrime₂ P) (vpIdeal P) (WithZero.exp (1 : ℤ)) ∧ (∀ Q : HeightOneSpectrum (𝓞 E), Q ≠ P → Q ≠ conjPrime₂ P → MaxV Q (vpIdeal P) 1) ∧ detLat (vpLat P) = vpIdeal P := by sorry
