-- Prove2me | Theorems.hex_00.hex_d0.Thm_GlobalTheory_NetNormExamples_good_conj_iff
-- name    : GlobalTheory.NetNormExamples.good_conj_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:30:53.889176+00:00
-- url     : https://prove2.me/theorems/00d08419-a25b-59cc-bfef-a56bd597de84
-- title:
--   Net Norm Examples: good conj iff
-- statement:
--   The Net Norm Examples construction uses the good conj iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/EqZeroOfPnorm.lean#L33-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/EqZeroOfPnorm.lean#L33-L47

import Mathlib
import Definitions.hex_0f.hex_f0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupNormFromNet
import Definitions.hex_5f.hex_b2.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_EqZeroOfPnorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NetNormExamples
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}

theorem GlobalTheory.NetNormExamples.good_conj_iff (c : Coeff l) (σ : c.F →+* ℂ) : GoodEmb c (ComplexEmbedding.conjugate σ) ↔ ¬ GoodEmb c σ := by sorry
