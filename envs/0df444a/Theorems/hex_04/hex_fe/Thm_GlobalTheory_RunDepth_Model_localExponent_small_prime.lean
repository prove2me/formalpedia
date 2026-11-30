-- Prove2me | Theorems.hex_04.hex_fe.Thm_GlobalTheory_RunDepth_Model_localExponent_small_prime
-- name    : GlobalTheory.RunDepth.Model.localExponent_small_prime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:42:32.513133+00:00
-- url     : https://prove2.me/theorems/04fe47e7-78cb-5332-be44-83ae7714bda8
-- title:
--   Model: local Exponent small prime
-- statement:
--   The Model construction uses the local Exponent small prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/NotRunTiesZeroSteps.lean#L153-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/NotRunTiesZeroSteps.lean#L153-L160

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

theorem GlobalTheory.RunDepth.Model.localExponent_small_prime (T : Core D) (EX : ErrX D) (Tp : ParamsT D L Pm) (hK : DV.KapDef D) {j : ℕ} (w : WeightFamilies.Wt D j)
    {p : ℕ} (hp : p ∈ D.host.small) :
    (depOf T EX Tp hK).Q.cP (WeightAlgebra.DF w) p = padicValNat p D.host.QS * c2 D w := by sorry
