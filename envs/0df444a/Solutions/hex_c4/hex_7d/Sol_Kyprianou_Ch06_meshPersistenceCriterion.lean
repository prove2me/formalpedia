-- Prove2me | solution 1 for Kyprianou.Ch06.meshPersistenceCriterion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:47:06.277069+00:00
-- url     : https://prove2.me/submissions/6281a9fe-aa36-43ae-b38d-2ece1aa8d01e

import Theorems.hex_01.hex_37.Thm_Kyprianou_Ch06_entranceZeroAndPositivePersistence
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Use fixed-horizon persistence bounds to obtain a uniform small-mesh
upper bound in the open regular case and a positive lower bound in the
irregular case, for either entrance set. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (B : Set Real)
    (T : NNReal → ENNReal)
    (hBounds : ∀ h d : NNReal, 0<h → 0<d →
      let A : Set Omega := {w | ∀ j : Nat, 0<j → (j:NNReal)*h<d → X ((j:NNReal)*h) w∉B}
      P A * ENNReal.ofReal (1-Real.exp (-(d:Real))) ≤ T h ∧
      T h ≤ P A + ENNReal.ofReal (1-Real.exp (-(d:Real)-(h:Real)))) :
    ((∀ d : NNReal, 0<d →
      Tendsto (fun h : NNReal => P {w | ∀ j : Nat, 0<j → (j:NNReal)*h<d → X ((j:NNReal)*h) w∉B})
        (𝓝[>] (0:NNReal)) (𝓝 0)) →
      ∀ e : Real, 0<e → ∃ δ : Real, 0<δ ∧
        ∀ h : Real, 0<h → h<δ → T h.toNNReal≤ENNReal.ofReal e) ∧
    (¬ IsRegularFor P X 0 B →
      ∃ c : ENNReal, 0<c ∧ c<⊤ ∧ ∃ δ : Real, 0<δ ∧
        ∀ h : Real, 0<h → h<δ → c≤T h.toNNReal) := by
  constructor
  · intro ht e he
    let d : NNReal := (e/4).toNNReal
    have hd : 0<d := Real.toNNReal_pos.mpr (by positivity)
    have hdR : (d:Real)=e/4 := Real.coe_toNNReal _ (by positivity)
    let A (h : NNReal) : Set Omega :=
      {w | ∀ j : Nat, 0<j → (j:NNReal)*h<d → X ((j:NNReal)*h) w∉B}
    have hlim : Tendsto (fun h => P (A h)) (𝓝[>] (0:NNReal)) (𝓝 0) := ht d hd
    have hpos : 0<ENNReal.ofReal (e/2) := ENNReal.ofReal_pos.mpr (by positivity)
    have hev : {h : NNReal | P (A h)<ENNReal.ofReal (e/2)} ∈ 𝓝[>] (0:NNReal) :=
      hlim (Iio_mem_nhds hpos)
    obtain ⟨u,hu,hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (show (0:NNReal)<1 by norm_num)).mp hev
    let δ : NNReal := min d u
    have hδ : 0<δ := lt_min hd hu
    refine ⟨δ,by exact_mod_cast hδ,fun h hh hhδ => ?_⟩
    let k := h.toNNReal
    have hk : 0<k := Real.toNNReal_pos.mpr hh
    have hkR : (k:Real)=h := Real.coe_toNNReal _ hh.le
    have hkδ : k<δ := by exact_mod_cast (show (k:Real)<(δ:Real) by rwa [hkR])
    have hkU : k<u := hkδ.trans_le (min_le_right _ _)
    have hkD : k<d := hkδ.trans_le (min_le_left _ _)
    have hA : P (A k)≤ENNReal.ofReal (e/2) := (hsub ⟨hk,hkU⟩).le
    have hExp : 1-Real.exp (-(d:Real)-(k:Real))≤e/2 := by
      have h := Real.add_one_le_exp (-(d:Real)-(k:Real))
      have hkd : (k:Real)<(d:Real) := by exact_mod_cast hkD
      linarith
    calc
      T k ≤ P (A k)+ENNReal.ofReal (1-Real.exp (-(d:Real)-(k:Real))) :=
        (hBounds k d hk hd).2
      _ ≤ ENNReal.ofReal (e/2)+ENNReal.ofReal (e/2) := add_le_add hA (ENNReal.ofReal_le_ofReal hExp)
      _ = ENNReal.ofReal e := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  · intro hn
    obtain ⟨d,hd,hp⟩ := (entranceZeroAndPositivePersistence P X B).2 hn
    let E : Set Omega := {w | ∀ t : NNReal, 0<t → t<d → X t w∉B}
    let c := P E * ENNReal.ofReal (1-Real.exp (-(d:Real)))
    have hc : 0<c := ENNReal.mul_pos (ne_of_gt hp) (ne_of_gt (ENNReal.ofReal_pos.mpr
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by exact_mod_cast hd))))))
    have hct : c<⊤ := ENNReal.mul_lt_top
      (lt_of_le_of_lt prob_le_one ENNReal.one_lt_top) ENNReal.ofReal_lt_top
    refine ⟨c,hc,hct,1,zero_lt_one,fun h hh _ => ?_⟩
    let k := h.toNNReal
    have hk : 0<k := Real.toNNReal_pos.mpr hh
    let A : Set Omega := {w | ∀ j : Nat, 0<j → (j:NNReal)*k<d → X ((j:NNReal)*k) w∉B}
    have he : E ⊆ A := by
      intro w hw j hj hjd
      exact hw _ (mul_pos (by exact_mod_cast hj) hk) hjd
    exact (mul_le_mul_left (measure_mono he) _).trans (hBounds k d hk hd).1
