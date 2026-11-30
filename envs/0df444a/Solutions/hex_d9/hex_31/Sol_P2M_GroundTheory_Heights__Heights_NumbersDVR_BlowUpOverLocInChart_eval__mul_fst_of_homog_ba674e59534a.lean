-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_eval__mul_fst_of_homog_ba674e59534a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:27:45.10037+00:00
-- url     : https://prove2.me/submissions/0256126e-8702-4d41-ae1f-a91702007c70

import Mathlib
import Definitions.hex_40.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocFiniteCut
import Definitions.hex_99.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpModel
import Definitions.hex_6d.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingMem
import Definitions.hex_50.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocInChart
import Theorems.hex_b0.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_eval__C_mul_X_fst_of_homog_25accdb7f473

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.BlowUpOverLocInChart
variable {R : Type*} [CommRing R] {κ : Type*} [DecidableEq κ] {E : κ → Type*}
namespace GroundTheory.Heights₂.Heights.NumbersDVR.BlowUpOverLocInChart
theorem _root_.solution [Fintype κ] {B : Type*} [CommRing B] (f : R →+* B)
    (x : (Σ o, E o) → B) (s : κ → B) {p : MvPolynomial (Σ o, E o) R} {b : κ → ℕ}
    (hp : IsWeightedHomogeneous (blockWeight E) p b) :
    eval₂ f (fun v => x v * s v.1) p = eval₂ f x p * ∏ o, s o ^ b o := by
  have h1 : eval₂ f (fun v => x v * s v.1) p =
      eval s (eval₂ (C.comp f) (fun v => C (x v) * X v.1) p) := by
    rw [eval, eval₂_comp_left]
    congr 1
    · ext r
      simp
    · funext v
      simp
  rw [h1, eval₂_C_mul_X_fst_of_homog f x hp, eval_monomial,
    Finsupp.prod_fintype _ _ (fun o => pow_zero _)]
  simp
end GroundTheory.Heights₂.Heights.NumbersDVR.BlowUpOverLocInChart
