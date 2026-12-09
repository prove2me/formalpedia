-- Prove2me | solution 1 for Noba2021.Bridges.measurableEverywhereCompactPathSup
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:51:51.01571+00:00
-- url     : https://prove2.me/submissions/12fd2481-7547-41c9-9282-3192b41705e2

import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hm : ∀ t, Measurable (Y t))
    (hr : ∀ ω t, ContinuousWithinAt (fun s => Y s ω) (Ici t) t)
    (hb : ∀ ω, BddAbove ((fun s => |Y s ω|) '' Icc 0 T)) :
    Measurable (fun ω => LevyExtrema.SBA.runSup (fun s => |Y s ω|) T) := by
  let Q (q : ℚ) : ℝ≥0 := min T (Real.toNNReal (q : ℝ))
  let G (ω : Ω) : ℝ≥0∞ := ⨆ q : ℚ, ENNReal.ofReal (|Y (Q q) ω|)
  have hG : Measurable G :=
    Measurable.iSup fun q => ENNReal.measurable_ofReal.comp (hm (Q q)).abs
  have hh : (fun ω => (G ω).toReal) = fun ω => LevyExtrema.SBA.runSup (fun s => |Y s ω|) T := by
    funext ω
    have hrω := hr ω
    have hbω := hb ω
    let S := (fun s => |Y s ω|) '' Icc 0 T
    let d := sSup S
    have hQ (q : ℚ) : Q q ∈ Icc 0 T := ⟨bot_le,min_le_left _ _⟩
    have hd : 0 ≤ d := (abs_nonneg _).trans (le_csSup hbω ⟨0,⟨bot_le,bot_le⟩,rfl⟩)
    have hle : G ω ≤ ENNReal.ofReal d := by
      exact iSup_le (fun q => ENNReal.ofReal_le_ofReal (le_csSup hbω ⟨Q q,hQ q,rfl⟩))
    have hf : G ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    have hqle (q : ℚ) : |Y (Q q) ω| ≤ (G ω).toReal := by
      simpa [abs_nonneg] using ENNReal.toReal_mono hf
        (le_iSup (fun q : ℚ => ENNReal.ofReal (|Y (Q q) ω|)) q)
    have hdle : d ≤ (G ω).toReal := by
      refine csSup_le ⟨_,⟨0,⟨bot_le,bot_le⟩,rfl⟩⟩ ?_
      rintro z ⟨s,hs,rfl⟩
      by_cases hst : s = T
      · obtain ⟨n,hn⟩ := exists_nat_ge (T : ℝ)
        have hqt : Q (n : ℚ) = T := by
          apply min_eq_left
          apply NNReal.coe_le_coe.mp
          simpa [Real.coe_toNNReal _ (show (0:ℝ) ≤ (n:ℚ) by positivity)] using hn
        simpa only [hqt,hst] using hqle (n : ℚ)
      · have hlt : s < T := hs.2.lt_of_ne hst
        by_contra! h
        have hh : ∀ᶠ u in 𝓝[Ici s] s, (G ω).toReal < |Y u ω| :=
          (hrω s).abs.tendsto.eventually (lt_mem_nhds h)
        obtain ⟨e,he,hball⟩ := Metric.mem_nhdsWithin_iff.mp hh
        have hltr : (s : ℝ) < min (s+e) (T : ℝ) :=
          lt_min (lt_add_of_pos_right _ he) (by exact_mod_cast hlt)
        obtain ⟨q,hlo,hhi⟩ := exists_rat_btwn hltr
        have hq0 : 0 ≤ (q : ℝ) := s.coe_nonneg.trans hlo.le
        have hqt : (Q q : ℝ) = (q : ℝ) := by
          rw [show Q q = Real.toNNReal (q : ℝ) from min_eq_right (by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]
            exact hhi.le.trans (min_le_right _ _))]
          exact Real.coe_toNNReal _ hq0
        have hqs : s ≤ Q q := by rw [← NNReal.coe_le_coe,hqt]; exact hlo.le
        have hdist : dist (Q q) s < e := by
          rw [NNReal.dist_eq,hqt,abs_of_nonneg (sub_nonneg.mpr hlo.le)]
          have hm := hhi.trans_le (min_le_left _ _)
          linarith
        exact (not_lt_of_ge (hqle q)) (hball ⟨hdist,hqs⟩)
    have hu : (G ω).toReal ≤ d := by
      simpa [hd] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    exact le_antisymm hu hdle
  rw [← hh]
  exact ENNReal.measurable_toReal.comp hG
