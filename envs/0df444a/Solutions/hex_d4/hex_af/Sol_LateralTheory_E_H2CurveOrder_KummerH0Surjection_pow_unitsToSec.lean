-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.KummerH0Surjection.pow_unitsToSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:37:27.181147+00:00
-- url     : https://prove2.me/submissions/e23e8b44-50fb-4fe4-b621-0da1e13d5b6d

import Definitions.hex_16.hex_5d.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSeqPf
import Definitions.hex_19.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_KummerH0Surjection

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumSeqPf
open CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.KummerH0Surjection
namespace LateralTheory.E.H2CurveOrder.KummerH0Surjection
theorem _root_.solution (q : ℕ) (U : Scheme.{0}) (x : Additive (Γ(U, ⊤))ˣ) :
    Sec.map (powGm q) (unitsToSec U x) = unitsToSec U (q • x) := by
  have h := toSheafify_naturality Scheme.etaleTopology (Functor.whiskerLeft Scheme.Γ (powNat q))
  have h2 := congrArg (fun η => (η.app (op U)).hom (⟨x⟩ : ULift (Additive (Γ(U, ⊤))ˣ))) h
  exact h2.symm
end LateralTheory.E.H2CurveOrder.KummerH0Surjection
