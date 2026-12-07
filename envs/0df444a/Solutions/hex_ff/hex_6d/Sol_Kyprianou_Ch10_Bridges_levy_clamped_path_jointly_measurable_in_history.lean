-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.levy_clamped_path_jointly_measurable_in_history
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T22:18:45.989911+00:00
-- url     : https://prove2.me/submissions/09915f42-002e-43d5-acab-06cd97e0829f

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Bridges_levy_real_natural_history_is_increasing
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
set_option maxHeartbeats 550000
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

private theorem measurable_clamped_path_of_prefix
    {Ω : Type*} [MeasurableSpace Ω] (f : Time → Ω → ℝ)
    (r : Time) (hM : ∀ t, t ≤ r → Measurable (f t))
    (hRc : ∀ w t, Tendsto (fun a => f a w) (nhdsWithin t (Ici t)) (nhds (f t w))) :
    Measurable (fun p : Time × Ω => f (min p.1 r) p.2) := by
  let J (n : ℕ) (t : Time) : ℕ := Nat.ceil ((t : ℝ) * (2 : ℝ)^n)
  let d (n k : ℕ) : Time := (k : Time) / (2 : Time)^n
  let F (n : ℕ) (p : Time × Ω) := f (min (d n (J n p.1)) r) p.2
  have hF (n : ℕ) : Measurable (F n) := by
    have hJ : Measurable (fun p : Time × Ω => J n p.1) :=
      Nat.measurable_ceil.comp ((NNReal.continuous_coe.measurable.comp measurable_fst).mul_const _)
    have hD : Measurable (fun p : ℕ × Ω => f (min (d n p.1) r) p.2) :=
      measurable_from_prod_countable_right (fun k => by
        change Measurable (f (min (d n k) r))
        exact hM (min (d n k) r) (min_le_right _ _))
    have hPair : Measurable (fun p : Time × Ω => (J n p.1,p.2)) :=
      hJ.prodMk measurable_snd
    change Measurable ((fun p : ℕ × Ω => f (min (d n p.1) r) p.2) ∘
      (fun p : Time × Ω => (J n p.1,p.2)))
    exact hD.comp hPair
  have hLim (p : Time × Ω) : Tendsto (fun n => F n p) atTop (nhds (f (min p.1 r) p.2)) := by
    have hd : Tendsto (fun n => d n (J n p.1)) atTop (nhds p.1) :=
      AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto p.1
    have hge (n : ℕ) : p.1 ≤ d n (J n p.1) :=
      AvramDividend.Classical.dyadic_ceiling_time_ge_nnreal p.1 n
    have hm : Tendsto (fun n => min (d n (J n p.1)) r) atTop (nhdsWithin (min p.1 r) (Ici (min p.1 r))) :=
      tendsto_nhdsWithin_iff.mpr ⟨hd.min tendsto_const_nhds,
        Eventually.of_forall (fun n => min_le_min_right r (hge n))⟩
    exact (hRc p.2 (min p.1 r)).comp hm
  have hj : Measurable (fun p : Time × Ω => f (min p.1 r) p.2) :=
    measurable_of_tendsto_metrizable hF (tendsto_pi_nhds.2 hLim)
  exact hj

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (r : Time) :
    @Measurable (Time × Ω) ℝ
      (@MeasurableSpace.prod Time Ω inferInstance (levyNaturalPast X r))
      inferInstance (fun p => X.path (min p.1 r) p.2) := by
  exact @measurable_clamped_path_of_prefix Ω (levyNaturalPast X r)
    X.path r (fun s hs =>
      (Kyprianou.Ch10.Bridges.levy_real_natural_history_is_increasing X).2.2 s r hs) hX.1
