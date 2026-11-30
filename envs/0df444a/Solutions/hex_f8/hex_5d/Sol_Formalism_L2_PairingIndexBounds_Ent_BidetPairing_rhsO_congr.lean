-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.BidetPairing.rhsO_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:26:28.665173+00:00
-- url     : https://prove2.me/submissions/41a2eb78-d7fa-4b05-8be1-9de8a3224a72

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Theorems.hex_dc.hex_96.Thm_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_catM_congr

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
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
open Formalism.L2.PairingIndexBounds.Ent.BidetPairing
namespace Formalism.L2.PairingIndexBounds.Ent.BidetPairing
theorem _root_.solution (A : Type) [CommRing A] (n : ℕ) (μ : Fin n → ℕ) (c : ℕ) (x x' : Fin n → ℕ → A)
    (I : ∀ k : Fin c, Fin (n - colH μ k.val) → Fin n) (hx : ∀ a i, i < n → x a i = x' a i) :
    rhsO A n μ c x I = rhsO A n μ c x' I := by
  unfold rhsO
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [catM_congr _ _ x x' hx]
end Formalism.L2.PairingIndexBounds.Ent.BidetPairing
