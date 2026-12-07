-- Prove2me | solution 1 for GlobalTheory.T.dividedVariablePower_frobenius_congr_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:24:03.643897+00:00
-- url     : https://prove2.me/submissions/0d235eec-722e-4c9d-a24b-27333409782f

import Mathlib
import Definitions.hex_29.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedVariablePowerFrobeniusCongrPow
import Definitions.hex_06.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffOfW
import Definitions.hex_69.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedVariablePowerFrobeniusCongrPowStatement
import Theorems.hex_83.hex_6a.Thm_GlobalTheory_CrysPrism_GoodX_xFam_mem_GoodSet
import Theorems.hex_b9.hex_eb.Thm_GlobalTheory_ExpImage_Lifts_frob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (O K : Type) [CommRing O] [Algebra ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (t : Wq l a →ₐ[ℤ_[l]] O), ∀ (φ₂ : K⟦X⟧⟦X⟧ →+* K⟦X⟧⟦X⟧), (∀ f : K⟦X⟧, φ₂ (C f) = C (frob K l f)) → φ₂ X = (C X + X) ^ l - C (X ^ l) → (∀ x ∈ QSet t K e, ∀ y ∈ QSet t K e, x * y ∈ QSet t K e) → ∀ i : ℕ, xFam a K i ∈ GoodSet t e φ₂ := by
  first | exact @GlobalTheory.CrysPrism.GoodX.xFam_mem_GoodSet | exact GlobalTheory.CrysPrism.GoodX.xFam_mem_GoodSet | (intros; apply GlobalTheory.CrysPrism.GoodX.xFam_mem_GoodSet <;> assumption)
end _root_.GlobalTheory.T
