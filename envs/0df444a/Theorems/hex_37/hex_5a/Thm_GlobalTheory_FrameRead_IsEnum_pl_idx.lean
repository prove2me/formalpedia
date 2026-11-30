-- Prove2me | Theorems.hex_37.hex_5a.Thm_GlobalTheory_FrameRead_IsEnum_pl_idx
-- name    : GlobalTheory.FrameRead.IsEnum.pl_idx
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:54:18.180199+00:00
-- url     : https://prove2.me/theorems/375aae88-2469-47d1-891a-09f2863a24bd
-- title:
--   Is Enum: pl idx
-- statement:
--   The Is Enum construction uses the pl idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/FrameLetterGLActionRepresentationKeepsHarmonic.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/FrameLetterGLActionRepresentationKeepsHarmonic.lean#L20-L21

import Mathlib
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
import Definitions.hex_94.hex_27.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameLetterGLActionRepresentationKeepsHarmonic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.FrameRead
open scoped Classical
open GlobalTheory GlobalTheory.FrameRead
open GlobalTheory.Harm Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  (Dw : Datum H) {n : ℕ} {Ix : Type} [Fintype Ix] {pl : Ix → (E →+* ℂ)}
omit [Fintype Ix]

theorem GlobalTheory.FrameRead.IsEnum.pl_idx (h : IsEnum H pl) (t : {τ : E →+* ℂ // InPsi H τ}) : pl (h.idx t) = t.1 := by sorry
