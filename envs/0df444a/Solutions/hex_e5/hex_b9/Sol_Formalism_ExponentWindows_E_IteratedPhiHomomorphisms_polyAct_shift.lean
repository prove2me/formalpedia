-- Prove2me | solution 1 for Formalism.ExponentWindows.E.IteratedPhiHomomorphisms.polyAct_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:37:37.391116+00:00
-- url     : https://prove2.me/submissions/fda4abfb-30d1-4031-85ee-b5155b8f2f86

import Mathlib
import Definitions.hex_61.hex_ac.Def_Formalism_DistinguishedUnitIdeals_ArcLiftOfLocalizationData
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
open PowerSeries
variable {O : Type} [CommRing O]
variable {V V' : Type} [AddCommGroup V] [Module (PowerSeries O) V] [AddCommGroup V']
  [Module (PowerSeries O) V']
namespace Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
theorem _root_.solution (γ : V →+ V) (U : Submodule (PowerSeries O) V) (hU : ∀ u ∈ U, γ u ∈ U)
    (P : Polynomial O) {w : V} (hw : γ w - w ∈ U) :
    polyAct P γ w - C (P.eval 1) • w ∈ U := by
  have hit : ∀ k : ℕ, (⇑γ)^[k] w - w ∈ U := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have : γ ((⇑γ)^[k] w) - w = γ ((⇑γ)^[k] w - w) + (γ w - w) := by
        rw [map_sub]; abel
      rw [this]
      exact U.add_mem (hU _ ih) hw
  unfold polyAct
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def, map_sum, Finset.sum_smul,
    ← Finset.sum_sub_distrib]
  refine U.sum_mem fun k _ => ?_
  rw [one_pow, mul_one, ← smul_sub]
  exact U.smul_mem _ (hit k)
end Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
