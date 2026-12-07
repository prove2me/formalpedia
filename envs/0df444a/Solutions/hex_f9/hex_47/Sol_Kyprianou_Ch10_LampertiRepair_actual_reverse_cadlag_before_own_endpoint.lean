-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_reverse_cadlag_before_own_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:50:29.985336+00:00
-- url     : https://prove2.me/submissions/311889b7-8de8-4ef8-8a4e-7e6c8f93fb2d

import Theorems.hex_6d.hex_53.Thm_Kyprianou_Ch10_LampertiRepair_actual_source_reverse_endpoint_geometry
import Theorems.hex_21.hex_3e.Thm_Kyprianou_Ch10_LampertiRepair_original_csbp_has_no_negative_physical_jumps
import Theorems.hex_b1.hex_8f.Thm_Kyprianou_Ch10_LampertiRepair_original_csbp_cannot_jump_away_from_zero_left_limit
import Theorems.hex_34.hex_fe.Thm_Kyprianou_Ch10_LampertiRepair_positive_finite_population_before_endpoints_has_compact_band
import Theorems.hex_9a.hex_81.Thm_Kyprianou_Ch10_LampertiRepair_positive_band_after_live_operational_inverse
import Theorems.hex_e6.hex_9f.Thm_Kyprianou_Ch10_LampertiRepair_clock_local_band_left_geometry
import Theorems.hex_64.hex_e7.Thm_Kyprianou_Ch10_LampertiRepair_finite_reverse_interior_preserves_one_sided_limits
import Theorems.hex_43.hex_d9.Thm_Kyprianou_Ch10_Grey_joint_population_version
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hY : HasCadlagPaths Y)
    (T : Mechanism.Parameters) (hID : HasIdentifiedMechanism Y T)
    (x : Time) (hx : 0 < x)
    (hAbs : ∀ᵐ w ∂Y.law x, ∀ s t : Time, s ≤ t →
      (Y.process s w = 0 ∨ Y.process s w = ⊤) → Y.process t w = Y.process s w) :
    let A (w : Ω) := Clock.occupation Y.process w
    let e (w : Ω) := sInf {t : Mass | t ≠ ⊤ ∧ (Y.process t.toNNReal w = 0 ∨ Y.process t.toNNReal w = ⊤)}
    let L (w : Ω) := if e w = ⊤ then Progeny.total Y.process w else A w (e w).toNNReal
    ∀ᵐ w ∂Y.law x,
      let V (t : Time) := (Y.process (Clock.inverse (A w) (t : Mass)).toNNReal w).toReal
      (∀ t : Time, (t : Mass) < L w → ContinuousWithinAt V (Ici t) t) ∧
        ∃ Vleft : Time → ℝ,
          ∀ t : Time, 0 < t → (t : Mass) < L w →
            Tendsto V (𝓝[<] t) (𝓝 (Vleft t)) ∧ Vleft t ≤ V t := by
  classical
  let A (w : Ω) := Clock.occupation Y.process w
  let e (w : Ω) : Mass := sInf {t : Mass | t ≠ ⊤ ∧ (Y.process t.toNNReal w = 0 ∨ Y.process t.toNNReal w = ⊤)}
  let L (w : Ω) : Mass := if e w = ⊤ then Progeny.total Y.process w else A w (e w).toNNReal
  let θ (w : Ω) (u : Time) := Clock.inverse (A w) (u : Mass)
  have hGeom := Kyprianou.Ch10.LampertiRepair.actual_source_reverse_endpoint_geometry Y hB hM hY T hID x hx
  have hJump := Kyprianou.Ch10.LampertiRepair.original_csbp_has_no_negative_physical_jumps Y hM hY T hID x
  have hNZ := Kyprianou.Ch10.LampertiRepair.original_csbp_cannot_jump_away_from_zero_left_limit Y hB hM hY T hID x
  obtain ⟨H,hHm,hHex⟩ := Kyprianou.Ch10.Grey.joint_population_version Y hY
  dsimp only
  filter_upwards [hGeom,hAbs,hY x,hJump,hNZ,hHex x] with w hG hAbsW hYW hJW hNZW hExact
  let f (t : Time) := Y.process t w
  have hf : Measurable f := by
    have H := hHm.comp (measurable_id.prodMk (measurable_const (a := w)))
    simpa only [Function.comp_def,id_eq,hExact] using H
  let ℓ (t : Time) := if ht : 0 < t then Classical.choose (hYW.2 t ht) else 0
  have hL (t : Time) (ht : 0 < t) : Tendsto f (𝓝[<] t) (𝓝 (ℓ t)) := by
    simpa only [ℓ,dif_pos ht] using Classical.choose_spec (hYW.2 t ht)
  let V (t : Time) := (f (θ w t).toNNReal).toReal
  let Vl (t : Time) := (ℓ (θ w t).toNNReal).toReal
  have hMono : Monotone (A w) := fun _ _ ht =>
    lintegral_mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))
  have hLive (t : Time) (ht : (t : Mass) < L w) : θ w t ≠ ⊤ ∧ f (θ w t).toNNReal ∈ Ioo (0 : Mass) ⊤ := by
    have H : (if θ w t = ⊤ then 0 else f (θ w t).toNNReal) ≠ 0 ∧
        (if θ w t = ⊤ then 0 else f (θ w t).toNNReal) ≠ ⊤ := hG.2.1 t ht
    have hn : θ w t ≠ ⊤ := fun he => H.1 (if_pos he)
    rw [if_neg hn] at H
    exact ⟨hn,bot_lt_iff_ne_bot.mpr H.1,lt_top_iff_ne_top.mpr H.2⟩
  have hCompact (b : Time) (hB : ∀ r ≤ b, f r ∈ Ioo (0 : Mass) ⊤) :
      ∃ d D : Time, 0 < d ∧ d ≤ D ∧ ∀ r ≤ b, (d : Mass) ≤ f r ∧ f r ≤ (D : Mass) := by
    obtain ⟨d,D,hd,hBounds⟩ := Kyprianou.Ch10.LampertiRepair.positive_finite_population_before_endpoints_has_compact_band
      f b (fun r hr => hB r hr.2) hYW.1 hYW.2 hJW hNZW
    have h0 := hBounds 0 ⟨le_rfl,zero_le⟩
    exact ⟨d,D,hd,(ENNReal.coe_lt_coe.mp (h0.1.trans h0.2)).le,
      fun r hr => let H := hBounds r ⟨zero_le,hr⟩; ⟨H.1.le,H.2.le⟩⟩
  have hLocal (t : Time) (hPos : 0 < t) (ht : (t : Mass) < L w) :
      0 < (θ w t).toNNReal ∧ (∀ r < (θ w t).toNNReal, A w r < (t : Mass)) ∧
        Tendsto (A w) (𝓝[<] (θ w t).toNNReal) (𝓝 (t : Mass)) := by
    obtain ⟨b,d,D,hub,hd,hdD,hB⟩ := Kyprianou.Ch10.LampertiRepair.positive_band_after_live_operational_inverse f (A w) t
      hYW.1 hAbsW hCompact (hLive t ht).1 (hLive t ht).2
    obtain ⟨ha,_,_,hb,hc⟩ := Kyprianou.Ch10.LampertiRepair.clock_local_band_left_geometry Y.process w hf b d D hd hdD hB t hPos hub
    exact ⟨ha,hb,hc⟩
  have ⟨hRight,hLeft⟩ := Kyprianou.Ch10.LampertiRepair.finite_reverse_interior_preserves_one_sided_limits f ℓ (A w) (L w)
    hMono hYW.1 hL (fun t ht => hJW t ht _ (hL t ht))
      (fun t ht => ⟨(hLive t ht).1,(hLive t ht).2.2.ne⟩) hLocal
  exact ⟨hRight,Vl,hLeft⟩
