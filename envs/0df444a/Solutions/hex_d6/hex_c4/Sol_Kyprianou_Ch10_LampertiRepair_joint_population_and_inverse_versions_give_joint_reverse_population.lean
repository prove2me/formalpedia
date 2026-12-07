-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.joint_population_and_inverse_versions_give_joint_reverse_population
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:57:03.385755+00:00
-- url     : https://prove2.me/submissions/04ce46c3-15c4-4007-a864-5c16860e8707

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Time → Ω → Mass) (H : Time × Ω → Mass) (hH : Measurable H)
    (hExact : ∀ᵐ w ∂P, ∀ t : Time, H (t,w) = Y t w)
    (T : Time × Ω → Mass) (hT : Measurable T)
    (hClock : ∀ᵐ w ∂P, ∀ s : Time, T (s,w) = Clock.inverse (Clock.occupation Y w) (s : Mass)) :
    ∃ V : Time × Ω → Mass, Measurable V ∧
      ∀ᵐ w ∂P, ∀ s : Time,
        let θ := Clock.inverse (Clock.occupation Y w) (s : Mass)
        V (s,w) = if θ = ⊤ then 0 else Y θ.toNNReal w := by
  let V (v : Time × Ω) :=
    if T v = ⊤ then 0 else H ((T v).toNNReal,v.2)
  have hc : Measurable (fun v : Time × Ω => ((T v).toNNReal,v.2)) :=
    hT.ennreal_toNNReal.prodMk measurable_snd
  have hTop : MeasurableSet {v : Time × Ω | T v = ⊤} :=
    hT (measurableSet_singleton ⊤)
  refine ⟨V,measurable_const.piecewise hTop (hH.comp hc),?_⟩
  filter_upwards [hExact,hClock] with w hw ht
  intro s
  change V (s,w) = _
  dsimp only [V]
  rw [ht s,hw]
