-- Prove2me | solution 1 for GlobalTheory.T.hermitianModels_conj_unitary_differ_by_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:42:01.083253+00:00
-- url     : https://prove2.me/submissions/8df1315a-8a26-4724-aea5-f1a243237883

import Mathlib
import Definitions.hex_97.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianModelsConjUnitaryDifferByNorm
import Mathlib
import Definitions.hex_31.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjRelEquiv
import Definitions.hex_9d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianModelsConjUnitaryDifferByNormStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_24.hex_da.Thm_GlobalTheory_KapLat_model_conj_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (w : Pl E), ¬ IsSplitAt w → ∀ (K : GlobalTheory.UnitLemma.UQ) (e : K.E ≃+* w.adicCompletion E) (n : ℕ) (Q : (w.adicCompletion E)[X]) (B : GlobalTheory.UnitLemma.InvAlg K) (u x x' : B.A), Q.Separable → Fits w e B Q u → ∀ γ y : GLw n w, y ∈ UL n w → IsModel w e B u x γ → IsModel w e B u x' (y⁻¹ * γ * y) → ∃ c : B.Aˣ, x' = x * ((c : B.A) * B.σ (c : B.A)) := by
  first | exact @GlobalTheory.KapLat.model_conj_norm | exact GlobalTheory.KapLat.model_conj_norm | (intros; apply GlobalTheory.KapLat.model_conj_norm <;> assumption)
end _root_.GlobalTheory.T
