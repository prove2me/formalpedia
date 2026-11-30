-- Prove2me | Theorems.hex_32.hex_2f.Thm_GlobalTheory_RunDepth_Model_exists_runTie_toy
-- name    : GlobalTheory.RunDepth.Model.exists_runTie_toy
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:58:09.313004+00:00
-- url     : https://prove2.me/theorems/322f3385-89d7-5ebd-af36-df2b9b3390aa
-- title:
--   Model: exists run Tie toy
-- statement:
--   The Model construction uses the exists run Tie toy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/NotRunTiesZeroSteps.lean#L200-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/NotRunTiesZeroSteps.lean#L200-L207

import Mathlib
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_f9.hex_69.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeUniqC
import Definitions.hex_5e.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Jets_NotRunTiesZeroSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunDepth GlobalTheory.RunDepth.Model
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
variable {D : D7} {L : SizeData₂ D} {Pm : ParameterChoice' D L}

theorem GlobalTheory.RunDepth.Model.exists_runTie_toy (T : Core D) (EX : ErrX D) (Tp : ParamsT D L Pm) (hK : DV.KapDef D)
    (v0 : InfinitePlace D.what₂.LL) (Tw0 : Finset (HeightOneSpectrum (𝓞 D.what₂.LL))) (j : ℕ) (hj : InR D j) :
    letI := Formalism.MainNotions.ModuliIntegralCharts.H1.GaugeR.barStar T.Q.H
    letI := (intMap T).toAlgebra
    haveI := intMap_integral T
    letI := (hostMap D).toAlgebra
    ∃ O : OnObj (exampleIndefiniteData D.what₂.LL v0 Tw0 0) Unit exampleC, RunTie T EX Tp hK O fun _ => j := by sorry
