-- Prove2me | Theorems.hex_2d.hex_c1.Thm_GlobalTheory_HoweD_LieFirstD_swapTD_atPl
-- name    : GlobalTheory.HoweD.LieFirstD.swapTD_atPl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:50:51.673845+00:00
-- url     : https://prove2.me/theorems/2dc19bbe-25c2-560e-8045-4d63b65c7c75
-- title:
--   Lie First D: swap TD at Pl
-- statement:
--   The Lie First D construction uses the swap TD at Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstMemberLieActionFockPlusTrace.lean#L23-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstMemberLieActionFockPlusTrace.lean#L23-L38

import Mathlib
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FramedDConst
import Definitions.hex_11.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieFirstOfLieSecond
import Definitions.hex_5e.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweSplittingActsFockActionPlusTraceMultiplesStatement
import Definitions.hex_71.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstMemberLieActionFockPlusTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Classical GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open NumberField MeasureTheory MvPolynomial Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
  GlobalTheory.RealLift GlobalTheory.HoweD
open GlobalTheory GlobalTheory.HoweD GlobalTheory.HoweD.LieFirstD
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ι → ℕ}

theorem GlobalTheory.HoweD.LieFirstD.swapTD_atPl (w : ι) (L' : Module.End ℂ (Formalism.BasicNotions.TH.Pol (R w) (S w) (P w) (Q w)))
    (L : Module.End ℂ (Formalism.BasicNotions.TH.Pol (P w) (Q w) (R w) (S w)))
    (h : ∀ f, GlobalTheory.RealLift.LieFirstPf.swapE (P w) (Q w) (R w) (S w) (L' f) =
      L (GlobalTheory.RealLift.LieFirstPf.swapE (P w) (Q w) (R w) (S w) f))
    (T : ⨂[ℂ] w : ι, Formalism.BasicNotions.TH.Pol (R w) (S w) (P w) (Q w)) :
    swapTD P Q R S (atPl w L' T) = atPl w L (swapTD P Q R S T) := by sorry
