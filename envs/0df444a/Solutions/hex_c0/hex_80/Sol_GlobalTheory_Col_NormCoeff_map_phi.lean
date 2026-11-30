-- Prove2me | solution 1 for GlobalTheory.Col.NormCoeff.map_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:40:19.094225+00:00
-- url     : https://prove2.me/submissions/712796df-d4ca-4814-a167-dcb1eab37f8b

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_20.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColemanNormOperatorPowerSeriesCoeffAutMapComm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.Col GlobalTheory.Col.NormCoeff
variable {R : Type} [CommRing R]
namespace GlobalTheory.Col.NormCoeff
theorem _root_.solution (p : ℕ) (hp : 0 < p) (f : R →+* R) (h : PowerSeries R) :
    PowerSeries.map f (phi (R := R) p hp h) = phi (R := R) p hp (PowerSeries.map f h) := by
  unfold phi
  rw [PowerSeries.coe_substAlgHom]
  have key := PowerSeries.map_subst (hasSubst_om (R := R) p hp) (h := f) h
  have e : (MvPowerSeries.map f) (((1 + PowerSeries.X : PowerSeries R) ^ p) - 1)
      = ((1 + PowerSeries.X : PowerSeries R) ^ p) - 1 := by
    change PowerSeries.map f _ = _
    simp
  rw [e] at key
  exact key
end GlobalTheory.Col.NormCoeff
