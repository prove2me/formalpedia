-- Prove2me | solution 1 for GlobalTheory.RunDepth.Model.not_runTies_zeroSteps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:18:06.591664+00:00
-- url     : https://prove2.me/submissions/ef3f9a62-2983-4b2b-a1cb-065583edea69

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
namespace GlobalTheory.RunDepth.Model
theorem _root_.solution (h : RunTie T EX Tp hK O ι) :
    ¬ RunTie T EX Tp hK ({ O with T := 0 } : OnObj S P oc) ι := by
  intro h'
  have h0 : (0 : ℝ) = (Tp.TO : ℝ) := h'.T_eq
  have := TO_pos Tp
  have : (0 : ℝ) < (Tp.TO : ℝ) := by exact_mod_cast this
  linarith
end GlobalTheory.RunDepth.Model
