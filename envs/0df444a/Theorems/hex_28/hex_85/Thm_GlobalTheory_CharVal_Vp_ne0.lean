-- Prove2me | Theorems.hex_28.hex_85.Thm_GlobalTheory_CharVal_Vp_ne0
-- name    : GlobalTheory.CharVal.Vp.ne0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:05:09.526135+00:00
-- url     : https://prove2.me/theorems/28850728-43f2-5b4b-a7df-f89feb3008d7
-- title:
--   Vp: ne0
-- statement:
--   The Vp construction uses the ne0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ConjPConjP.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ConjPConjP.lean#L14-L15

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
omit [StarRing E]

theorem GlobalTheory.CharVal.Vp.ne0 (P : HeightOneSpectrum (𝓞 E)) : (P.asIdeal : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 := by sorry
