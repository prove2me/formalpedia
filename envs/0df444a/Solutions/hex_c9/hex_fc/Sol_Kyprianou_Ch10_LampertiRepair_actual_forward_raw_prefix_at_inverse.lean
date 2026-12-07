-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_forward_raw_prefix_at_inverse
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:20:23.278265+00:00
-- url     : https://prove2.me/submissions/96bd7ea4-eeb7-4266-a3ed-4d229890342a

import Theorems.hex_bf.hex_16.Thm_Kyprianou_Ch10_LampertiRepair_actual_finite_stopped_state_measurable
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.Probability.Process.Stopping

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (F : Filtration Time m)
    (hStop : ∀ a : Time, IsStoppingTime F
      (fun w => Clock.inverse (Clock.reciprocal X.path w) (a : Mass)))
    (hCap : ∀ a r : Time, Measurable[F r] (fun w =>
      X.path (min (Clock.inverse (Clock.reciprocal X.path w) (a : Mass)) (r : Mass)).toNNReal w))
    (kill : Ω → Mass) (s : Time) :
    let θ (a : Time) (w : Ω) := Clock.inverse (Clock.reciprocal X.path w) (a : Mass)
    let H := fun w (b : {a : Time // a ≤ s}) =>
      ENNReal.ofReal (if θ b.1 w = ⊤ then 0 else X.path (θ b.1 w).toNNReal w)
    Measurable[(hStop s).measurableSpace] H ∧
      ∀ w, θ s w ≠ ⊤ → θ s w < kill w → θ s w < Levy.firstStrictNegative X.path w →
        ∀ b : {a : Time // a ≤ s}, H w b = lampertiForward X kill w b.1 := by
  let θ (a : Time) (w : Ω) := Clock.inverse (Clock.reciprocal X.path w) (a : Mass)
  let Z (a : Time) := fun w => if θ a w = ⊤ then 0 else X.path (θ a w).toNNReal w
  have hm (w : Ω) : Monotone (fun a : Time => θ a w) := by
    intro a b hab
    apply sInf_le_sInf
    intro k hk
    exact ⟨hk.1,(ENNReal.coe_le_coe.mpr hab).trans_lt hk.2⟩
  have hz (a : Time) : Measurable[(hStop a).measurableSpace] (Z a) :=
    measurable_snd.comp (Kyprianou.Ch10.LampertiRepair.actual_finite_stopped_state_measurable (θ a) (hStop a) X.path 0 (hCap a))
  refine ⟨?_,?_⟩
  · refine @measurable_pi_lambda Ω _ (fun _ => Mass) (hStop s).measurableSpace _ _ (fun b => ?_)
    exact ((hz b.1).mono ((hStop b.1).measurableSpace_mono (hStop s) (fun w => hm w b.2)) le_rfl).ennreal_ofReal
  · intro w hf hk hn b
    have hb := hm w b.2
    have hbF : θ b.1 w ≠ ⊤ := ne_top_of_le_ne_top hf hb
    have hbK : ¬ (kill w ≠ ⊤ ∧ kill w ≤ θ b.1 w) := fun H => (hb.trans_lt hk).not_ge H.2
    have hbN : ¬ (Levy.firstStrictNegative X.path w ≠ ⊤ ∧ Levy.firstStrictNegative X.path w ≤ θ b.1 w) :=
      fun H => (hb.trans_lt hn).not_ge H.2
    change ENNReal.ofReal (if θ b.1 w = ⊤ then 0 else X.path (θ b.1 w).toNNReal w) =
      (if kill w ≠ ⊤ ∧ kill w ≤ θ b.1 w then ⊤
        else if Levy.firstStrictNegative X.path w ≠ ⊤ ∧ Levy.firstStrictNegative X.path w ≤ θ b.1 w then 0
        else if θ b.1 w = ⊤ then ⊤ else ENNReal.ofReal (X.path (θ b.1 w).toNNReal w))
    simp [hbF,hbK,hbN]
