-- Prove2me | solution 1 for GlobalTheory.HeisDerivFormula.rInt_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:37:25.320067+00:00
-- url     : https://prove2.me/submissions/9fd68dc6-206c-4c1a-85b6-78051741176a

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ac.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeisenbergDerivativeArchimedeanDirectionStatement
import Definitions.hex_11.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOrigin
import Definitions.hex_8b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergLineDerivativeEqDirectionalAddPhase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open scoped Classical
noncomputable section
open IsDedekindDomain
open GlobalTheory GlobalTheory.HeisDerivFormula
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.HeisDerivFormula
theorem _root_.solution {κ : Type} (z : κ → AF F) (hz : ∀ i, (z i).2 = 0) : rInt F κ z = 1 := by
  unfold rInt
  rw [Set.indicator_of_mem]
  · rfl
  · intro i _ v
    show (z i).2 v ∈ v.adicCompletionIntegers F
    rw [hz i]
    show (0 : FiniteAdeleRing (𝓞 F) F) v ∈ v.adicCompletionIntegers F
    exact zero_mem (v.adicCompletionIntegers F)
end GlobalTheory.HeisDerivFormula
