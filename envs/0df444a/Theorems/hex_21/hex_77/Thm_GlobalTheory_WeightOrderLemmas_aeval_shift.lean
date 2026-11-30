-- Prove2me | Theorems.hex_21.hex_77.Thm_GlobalTheory_WeightOrderLemmas_aeval_shift
-- name    : GlobalTheory.WeightOrderLemmas.aeval_shift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:20:34.462005+00:00
-- url     : https://prove2.me/theorems/2177a047-edb7-57ef-bfee-7429811b1ae3
-- title:
--   Weight Order Lemmas: aeval shift
-- statement:
--   The Weight Order Lemmas construction uses the aeval shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L745-L754
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L745-L754

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
open Formalism.GradedWeylDivisibility GlobalTheory.FrameRead
variable {Ix : Type} {p q n : ℕ} (h : p + q ≤ n)
variable {K : Type} [Field K]
variable [DecidableEq Ix]

theorem GlobalTheory.WeightOrderLemmas.aeval_shift {A : Type} [CommRing A] [Algebra K A] (v : Lt Ix p q n → A) (ρ ρ' : Row Ix p q) (c : K)
    (P : MvPolynomial (Lt Ix p q n) K) :
    aeval v (shift ρ ρ' c P) =
      aeval (fun ℓ => if ℓ.1 = ρ then v ℓ + algebraMap K A c * v (ρ', ℓ.2) else v ℓ) P := by sorry
