-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.BidetPairing.catM_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:28:10.701623+00:00
-- url     : https://prove2.me/submissions/b4b272eb-3ee5-49fa-880d-869fb8caddea

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct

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
theorem _root_.solution {A : Type*} [CommRing A] {n : ℕ} (l : ℕ) (Y : Matrix (Fin n) (Fin n) A) (x x' : Fin n → ℕ → A)
    (hx : ∀ a i, i < n → x a i = x' a i) : catM l Y x = catM l Y x' := by
  ext a t
  have := t.isLt
  unfold catM
  split_ifs
  · rfl
  · exact hx a _ (by omega)
end Formalism.L2.PairingIndexBounds.Ent.BidetPairing
