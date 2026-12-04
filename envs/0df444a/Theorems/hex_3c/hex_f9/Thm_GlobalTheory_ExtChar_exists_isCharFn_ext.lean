-- Prove2me | Theorems.hex_3c.hex_f9.Thm_GlobalTheory_ExtChar_exists_isCharFn_ext
-- name    : GlobalTheory.ExtChar.exists_isCharFn_ext
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:17:39.380298+00:00
-- url     : https://prove2.me/theorems/3cf95e50-2312-5259-9dd2-399f22a3e313
-- title:
--   Ext Char: exists is Char Fn ext
-- statement:
--   The Ext Char construction uses the exists is Char Fn ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIsCharFnExt.lean#L22-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIsCharFnExt.lean#L22-L43

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacterSUTrivialTwo
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtension
import Definitions.hex_9d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UjMatScalarMul
import Definitions.hex_35.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatCoordScalarMul
import Definitions.hex_aa.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetUnitScalarMul
import Definitions.hex_95.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AvgCharEqOfExt
import Definitions.hex_b6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousAtDetRootOne
import Definitions.hex_10.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AestronglyMeasurableExtChar
import Definitions.hex_28.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyIntegrableExtChar
import Definitions.hex_16.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyIntegrableSnd
import Definitions.hex_16.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCharFnExt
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
noncomputable section
open GlobalTheory GlobalTheory.ExtChar

theorem GlobalTheory.ExtChar.exists_isCharFn_ext : ∀ (n : ℕ), 1 ≤ n → ∀ (ε : Fin n → Bool) (μ : Measure (UJ ε)) [μ.IsHaarMeasure] (μ' : Measure (SUJ ε)) [μ'.IsHaarMeasure] (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (m : ℤ) (π' π : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)) (h' : IsURepOn (SUset ε) π') (h : IsURepOn (UJset ε) π), Ext ε m π' π → ∀ Θ' : SUJ ε → ℂ, IsCharFn (suMat ε) μ' (suRep h') Θ' → ∃ Θ : UJ ε → ℂ, IsCharFn (ujMat ε) μ (ujRep h) Θ ∧ ∀ (z : Circle) (g : SUJ ε), IsRegSS (suMat ε g) → Θ (scalarMul ε (z, g)) = (z : ℂ) ^ m * Θ' g := by sorry
