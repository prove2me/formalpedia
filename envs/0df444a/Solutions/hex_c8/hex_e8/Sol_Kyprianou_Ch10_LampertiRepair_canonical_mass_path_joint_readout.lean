-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.canonical_mass_path_joint_readout
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T14:22:08.104519+00:00
-- url     : https://prove2.me/submissions/ddda25c5-611a-41b4-9583-5c3962e828cd

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution :
    ∃ R : Time × (Time → Mass) → Mass, Measurable R ∧
      ∀ p : Time → Mass, (∀ t, ContinuousWithinAt p (Ici t) t) →
        ∀ t, R (t,p) = p t := by
  let d (n k : ℕ) : Time := (k : Time) / (2 : Time)^n
  let J (n : ℕ) (t : Time) : ℕ := Nat.ceil ((t : ℝ) * (2 : ℝ)^n)
  let F (n : ℕ) (z : Time × (Time → Mass)) := z.2 (d n (J n z.1))
  let R (z : Time × (Time → Mass)) : Mass := limsup (fun n => F n z) atTop
  have hm (n : ℕ) : Measurable (F n) := by
    have hJ : Measurable (fun z : Time × (Time → Mass) => J n z.1) :=
      Nat.measurable_ceil.comp ((NNReal.continuous_coe.measurable.comp measurable_fst).mul_const _)
    have hD : Measurable (fun z : ℕ × (Time → Mass) => z.2 (d n z.1)) :=
      measurable_from_prod_countable_right (fun k => measurable_pi_apply (d n k))
    exact hD.comp (hJ.prodMk measurable_snd)
  refine ⟨R,Measurable.limsup hm,?_⟩
  intro p hR t
  have hD : Tendsto (fun n => d n (J n t)) atTop (𝓝 t) :=
    AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto t
  have hGe (n : ℕ) : t ≤ d n (J n t) :=
    AvramDividend.Classical.dyadic_ceiling_time_ge_nnreal t n
  have hD' : Tendsto (fun n => d n (J n t)) atTop (𝓝[Ici t] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hD,Eventually.of_forall hGe⟩
  exact ((hR t).tendsto.comp hD').limsup_eq
