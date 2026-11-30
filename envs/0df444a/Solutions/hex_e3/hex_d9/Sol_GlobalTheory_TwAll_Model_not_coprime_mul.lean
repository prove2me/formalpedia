-- Prove2me | solution 1 for GlobalTheory.TwAll.Model.not_coprime_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:31:59.399603+00:00
-- url     : https://prove2.me/submissions/28427c38-12d5-41df-a575-0c8e5443ee9d

import Mathlib
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_25.hex_60.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ReadingAllLemmas
import Definitions.hex_18.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TypePreservedOfAdmissibleIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwAll GlobalTheory.TwAll.Model
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  {Y : NExp D.R D.host D.what₂ D.LL0 N X} {bkP : Formalism.MainNotions.BlochKatoReduction.Gen.BKPh X}
namespace GlobalTheory.TwAll.Model
theorem _root_.solution (i : X.Tw) (n : ℤ) : ¬ IsCoprime (n * (X.l i : ℤ)) (X.l i : ℤ) := by
  intro h
  have h1 : IsUnit (X.l i : ℤ) := isCoprime_self.1 h.of_mul_left_right
  have h2 := (X.lPrime i).out.one_lt
  rw [Int.isUnit_iff] at h1
  omega
end GlobalTheory.TwAll.Model
