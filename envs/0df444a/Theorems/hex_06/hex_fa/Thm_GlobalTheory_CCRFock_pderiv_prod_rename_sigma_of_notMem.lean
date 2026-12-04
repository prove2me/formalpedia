-- Prove2me | Theorems.hex_06.hex_fa.Thm_GlobalTheory_CCRFock_pderiv_prod_rename_sigma_of_notMem
-- name    : GlobalTheory.CCRFock.pderiv_prod_rename_sigma_of_notMem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:03:57.614575+00:00
-- url     : https://prove2.me/theorems/06fae370-0de6-5450-8b56-8e98d3692925
-- title:
--   CCRFock: pderiv prod rename sigma of not Mem
-- statement:
--   The CCRFock construction uses the pderiv prod rename sigma of not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PderivProdRenameSigmaOfNotMem.lean#L111-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PderivProdRenameSigmaOfNotMem.lean#L111-L121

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

theorem GlobalTheory.CCRFock.pderiv_prod_rename_sigma_of_notMem {W : Type} {Λ : W → Type} {w : W} (l : Λ w)
    (q : ∀ v, MvPolynomial (Λ v) ℂ) (s : Finset W) (hs : w ∉ s) :
    MvPolynomial.pderiv (⟨w, l⟩ : Σ w, Λ w) (∏ v ∈ s, MvPolynomial.rename (Sigma.mk v) (q v)) = 0 := by sorry
