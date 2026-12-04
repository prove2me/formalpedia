-- Prove2me | Theorems.hex_0b.hex_fe.Thm_GlobalTheory_ExtChar_avgChar_eq_of_ext
-- name    : GlobalTheory.ExtChar.avgChar_eq_of_ext
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:17:45.17188+00:00
-- url     : https://prove2.me/theorems/0bfeff54-3493-5c7b-ba72-cf61ce507c17
-- title:
--   Ext Char: avg Char eq of ext
-- statement:
--   The Ext Char construction uses the avg Char eq of ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AvgCharEqOfExt.lean#L10-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AvgCharEqOfExt.lean#L10-L39

import Definitions.hex_aa.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetUnitScalarMul
import Definitions.hex_64.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeparableCharpolyConstSmul
import Definitions.hex_95.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AvgCharEqOfExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.OpTrace GlobalTheory.HCChar GlobalTheory.SUChar
open GlobalTheory.Orb (ujMat ujRep CcMat IsCharFn IsRegSS)
open GlobalTheory.DSSU (SUJ SUset Ext)
open GlobalTheory.SqIntSU (scalarMul circleHaar)
open GlobalTheory GlobalTheory.ExtChar

theorem GlobalTheory.ExtChar.avgChar_eq_of_ext : ∀ (n : ℕ) [NeZero n] (ε : Fin n → Bool) (μ' : Measure (SUJ ε)) [μ'.IsHaarMeasure] (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (m : ℤ) (π' π : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)) (h' : IsURepOn (SUset ε) π'), Ext ε m π' π → ∀ Θ' : SUJ ε → ℂ, IsCharFn (suMat ε) μ' (suRep h') Θ' → ∀ g : SUJ ε, IsRegSS (suMat ε g) → GlobalTheory.ExtChar.avgChar ε m Θ' g = Θ' g := by sorry
