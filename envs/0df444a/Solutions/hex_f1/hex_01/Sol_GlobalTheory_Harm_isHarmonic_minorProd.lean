-- Prove2me | solution 1 for GlobalTheory.Harm.isHarmonic_minorProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:37:45.642624+00:00
-- url     : https://prove2.me/submissions/e49a15ac-c63a-4018-8309-8b08196e0caa

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Theorems.hex_11.hex_09.Thm_GlobalTheory_Harm_isHarmonic_of_mem_adjoin_formSet
import Theorems.hex_65.hex_c5.Thm_GlobalTheory_Harm_minorProd_mem_closure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
variable [Fintype κ] {ι ι' : Type*}
namespace GlobalTheory.Harm
theorem _root_.solution [Fintype T] (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
    {ε : T → Fin p → κ → R} {φ : T → Fin q → κ → R} (h : IsPerp ε φ) :
    IsHarmonic (minorProd c c' ε φ) :=
  isHarmonic_of_mem_adjoin_formSet h
    (Subring.closure_le (t := (Algebra.adjoin R (formSet ε φ)).toSubring).2 Algebra.subset_adjoin
      (minorProd_mem_closure c c' ε φ))
end GlobalTheory.Harm
