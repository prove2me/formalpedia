-- Prove2me | Theorems.hex_14.hex_ea.Thm_GlobalTheory_HoweD_CCRSig_sum_unitAtS
-- name    : GlobalTheory.HoweD.CCRSig.sum_unitAtS
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:05:12.414484+00:00
-- url     : https://prove2.me/theorems/14ead2bc-10f4-5749-acc0-96419aa66aad
-- title:
--   CCRSig: sum unit At S
-- statement:
--   The CCRSig construction uses the sum unit At S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineSignMulSelf.lean#L18-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineSignMulSelf.lean#L18-L46

import Mathlib
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FramedDConst
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_e2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEval
import Definitions.hex_6b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineSignMulSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Classical GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory.HoweD
noncomputable section
open GlobalTheory GlobalTheory.HoweD GlobalTheory.HoweD.CCRSig
variable {W : Type} [DecidableEq W] {P Q R S : W → ℕ}

theorem GlobalTheory.HoweD.CCRSig.sum_unitAtS [Fintype W] (j k : Σ w : W, Ix (P w) (Q w) × Ix (R w) (S w)) (z z' : ℂ) :
    (∑ w, ∑ a, ∑ b, lineSign a b * unitAtS j z w a b * star (unitAtS k z' w a b)) =
      if j = k then lineSign j.2.1 j.2.2 * z * star z' else 0 := by sorry
