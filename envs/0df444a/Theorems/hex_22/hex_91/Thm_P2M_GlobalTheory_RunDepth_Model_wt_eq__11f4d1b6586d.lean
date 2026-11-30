-- Prove2me | Theorems.hex_22.hex_91.Thm_P2M_GlobalTheory_RunDepth_Model_wt_eq__11f4d1b6586d
-- name    : P2M_GlobalTheory_RunDepth_Model_wt_eq__11f4d1b6586d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:20:02.628013+00:00
-- url     : https://prove2.me/theorems/22911029-ae46-5ac5-9b9d-6c8856a071cc
-- title:
--   P2 M Global Theory Run Depth Model wt eq  11f4d1b6586d: P2 M Global Theory Run Depth Model wt eq  11f4d1b6586d
-- statement:
--   The P2 M Global Theory Run Depth Model wt eq  11f4d1b6586d construction uses the P2 M Global Theory Run Depth Model wt eq  11f4d1b6586d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/NotRunTiesZeroSteps.lean#L99-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/NotRunTiesZeroSteps.lean#L99-L100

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
variable (T : Core D) (EX : ErrX D) (Tp : ParamsT D L Pm) (hK : DV.KapDef D) [StarRing (𝓞 D.host.E)]
    {K : Type} [Field K] [NumberField K] [StarRing K] [Algebra (𝓞 T.Q.c.F) (𝓞 K)]
    [Algebra.IsIntegral (𝓞 T.Q.c.F) (𝓞 K)] [Algebra (𝓞 D.host.E) K]
    {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
variable {T EX Tp hK} {O : OnObj S P oc} {ι : Bs.J → ℕ}

theorem P2M_GlobalTheory_RunDepth_Model_wt_eq__11f4d1b6586d (h : RunTie T EX Tp hK O ι) (j : Bs.J) : O.wt j = 2 * O.f * O.b := by sorry

alias «GlobalTheory».«RunDepth».«Model».«wt_eq'» := P2M_GlobalTheory_RunDepth_Model_wt_eq__11f4d1b6586d
