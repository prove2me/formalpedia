-- Prove2me | solution 1 for GlobalTheory.Harm.IsPerp.exists_minorProd_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:10:34.480884+00:00
-- url     : https://prove2.me/submissions/e89667e4-98b9-4373-a15b-8d4f4e8951a7

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
import Theorems.hex_ce.hex_91.Thm_GlobalTheory_Harm_exists_linearIndependent_perp_flag
import Theorems.hex_76.hex_95.Thm_GlobalTheory_Harm_exists_minorProd_eq_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Module
open GlobalTheory GlobalTheory.Harm
variable {K : Type*} [Field K] {T κ : Type*} [Fintype T] {p q n : ℕ}
namespace GlobalTheory.Harm
namespace IsPerp
theorem _root_.solution [Fintype κ] (hpq : p + q ≤ Fintype.card κ)
    (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ) {ε : T → Fin p → κ → K} {φ : T → Fin q → κ → K}
    (h : IsPerp ε φ) :
    ∃ (r : K) (ε' : T → Fin p → κ → K) (φ' : T → Fin q → κ → K),
      (∀ t, LinearIndependent K (ε' t)) ∧ (∀ t, LinearIndependent K (φ' t)) ∧ IsPerp ε' φ' ∧
      minorProd c c' ε φ = r • minorProd c c' ε' φ' := by
  choose ε' φ' h1 h2 h3 h4 h5 using fun t =>
    exists_linearIndependent_perp_flag hpq (ε t) (φ t) (h t)
  obtain ⟨r, hr⟩ := Harm.exists_minorProd_eq_smul c c' h4 h5
  exact ⟨r, ε', φ', h1, h2, h3, hr⟩
end IsPerp
end GlobalTheory.Harm
