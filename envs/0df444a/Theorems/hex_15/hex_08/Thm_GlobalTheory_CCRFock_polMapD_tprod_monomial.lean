-- Prove2me | Theorems.hex_15.hex_08.Thm_GlobalTheory_CCRFock_polMapD_tprod_monomial
-- name    : GlobalTheory.CCRFock.polMapD_tprod_monomial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:04:14.157718+00:00
-- url     : https://prove2.me/theorems/150831d9-e5f5-5e99-a4dc-7b2462daa18b
-- title:
--   CCRFock: pol Map D tprod monomial
-- statement:
--   The CCRFock construction uses the pol Map D tprod monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PderivProdRenameSigmaOfNotMem.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PderivProdRenameSigmaOfNotMem.lean#L43-L48

import Mathlib
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FramedDConst
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_e2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEval
import Definitions.hex_11.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PderivProdRenameSigmaOfNotMem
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
open GlobalTheory GlobalTheory.CCRFock
open MvPolynomial

theorem GlobalTheory.CCRFock.polMapD_tprod_monomial (W : Type) [Fintype W] [DecidableEq W] (Λ : W → Type) (f : ∀ w, (Λ w →₀ ℕ)) :
    polMapD W Λ (PiTensorProduct.tprod ℂ (fun w => (monomial (f w) (1 : ℂ) : MvPolynomial (Λ w) ℂ))) =
      monomial (∑ w, Finsupp.mapDomain (Sigma.mk w) (f w)) 1 := by sorry
