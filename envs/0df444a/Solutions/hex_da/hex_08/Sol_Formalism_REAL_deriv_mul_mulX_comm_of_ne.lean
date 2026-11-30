-- Prove2me | solution 1 for Formalism.REAL.deriv_mul_mulX_comm_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T11:34:56.907585+00:00
-- url     : https://prove2.me/submissions/2fb7e590-e533-4e56-bab9-1da988d80e9e

import Definitions.hex_8b.hex_84.Def_Formalism_RealPlaceAnalysis_FockPairGl
import Definitions.hex_09.hex_3b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_SatisfiesGlRelationsBilinearLeft
import Theorems.hex_e2.hex_1a.Thm_Formalism_REAL_deriv_mulX_commutator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.REAL
variable {σ : Type*} [DecidableEq σ]
set_option quotPrecheck false
local notation "D" v => ((pderiv v : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ)).toLinearMap :
  Module.End ℂ (MvPolynomial σ ℂ))
local notation "Mx" v => (LinearMap.mulLeft ℂ (X v : MvPolynomial σ ℂ) : Module.End ℂ (MvPolynomial σ ℂ))
namespace Formalism.REAL
theorem _root_.solution {v w : σ} (h : v ≠ w) : (D v) * (Mx w) = (Mx w) * (D v) := by
  have hs := deriv_mulX_commutator v w
  rw [if_neg h] at hs
  exact sub_eq_zero.mp hs
end Formalism.REAL
