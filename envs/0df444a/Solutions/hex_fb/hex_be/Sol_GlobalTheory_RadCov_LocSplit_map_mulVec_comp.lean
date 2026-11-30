-- Prove2me | solution 1 for GlobalTheory.RadCov.LocSplit.map_mulVec_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:33:51.448542+00:00
-- url     : https://prove2.me/submissions/2eb2b960-fe95-455b-a963-9f52da22c31d

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_2d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalBlockFrameLocalSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
open GlobalTheory GlobalTheory.RadCov GlobalTheory.RadCov.LocSplit
namespace GlobalTheory.RadCov.LocSplit
theorem _root_.solution {E K : Type} [CommRing E] [CommRing K] {n p : ℕ} (φ : E →+* K)
    (A : Matrix (Fin n) (Fin p) E) (y : Fin p → E) :
    A.map φ *ᵥ (fun l => φ (y l)) = fun l => φ ((A *ᵥ y) l) := by
  ext i
  exact (RingHom.map_mulVec φ A y i).symm
end GlobalTheory.RadCov.LocSplit
