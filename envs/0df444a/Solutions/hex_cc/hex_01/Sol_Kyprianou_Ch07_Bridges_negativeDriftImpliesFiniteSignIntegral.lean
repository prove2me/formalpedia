-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.negativeDriftImpliesFiniteSignIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:08:28.354737+00:00
-- url     : https://prove2.me/submissions/07c8b591-ff85-4548-9e64-a008ead3bf71

import Theorems.hex_c0.hex_19.Thm_Kyprianou_Ch06_levySignProbabilityMeasurable
import Theorems.hex_be.hex_65.Thm_Kyprianou_Ch06_levyUniformMeshIIDIncrements
import Theorems.hex_4c.hex_e2.Thm_Kyprianou_Ch07_Bridges_harmonicWeakSignSeriesPersistence
import Theorems.hex_7a.hex_14.Thm_Kyprianou_Ch07_Bridges_uniformLargeTimeMeshImpliesFiniteIntegral
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_a9.hex_ac.Def_Kyprianou_Ch07_DriftOscillationObservables
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hDrift : Kyprianou.Ch07.DriftsToNegInfinity P X) :
    Kyprianou.Ch07.nonnegativeSignIntegral P X<⊤ := by
  let f (t : Real) := P {w | 0≤X t.toNNReal w}
  have hf : Measurable f :=
    Kyprianou.Ch06.levySignProbabilityMeasurable P X hX.1
      (hX.2.2.2.2.mono fun w hw t => (hw t).1) (Ici 0) measurableSet_Ici
  let A (N : Nat) : Set Omega := {w | ∀ t : NNReal, (N:NNReal)≤t → X t w≤ -1}
  have hU : (1:ENNReal)≤P (⋃ N : Nat,A N) := by
    calc
      (1:ENNReal)=P univ := measure_univ.symm
      _≤_ := by
        apply measure_mono_ae
        filter_upwards [hDrift] with w hw _
        obtain ⟨T,hT⟩ := eventually_atTop.1 (tendsto_atBot.1 hw (-1))
        obtain ⟨N,hN⟩ := exists_nat_ge (T:Real)
        exact mem_iUnion.2 ⟨N,fun t ht => hT t ((show T≤(N:NNReal) by exact_mod_cast hN).trans ht)⟩
  obtain ⟨N,hN⟩ : ∃ N : Nat, 0<P (A N) := by
    by_contra! hn
    have hz (n : Nat) : P (A n)=0 := le_antisymm (hn n) bot_le
    have hh := measure_iUnion_le (μ:=P) A
    simp_rw [hz,tsum_zero] at hh
    exact (by norm_num : ¬ (1:ENNReal)≤0) (hU.trans hh)
  let a : Real := (N:Real)+2
  have ha : 1<a := by dsimp [a]; linarith [Nat.cast_nonneg (α:=Real) N]
  let c := P (A N)
  have hc : 0<c := hN
  have hcR : 0<c.toReal := ENNReal.toReal_pos hc.ne' (measure_ne_top _ _)
  apply Kyprianou.Ch07.Bridges.uniformLargeTimeMeshImpliesFiniteIntegral f hf
    (fun t => by
      calc
        f t ≤ P univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ)
    a ha (ENNReal.ofReal (-Real.log c.toReal)) ENNReal.ofReal_lt_top
  intro h hh
  have hh0 : 0<h := by linarith [hh.1]
  let h' := Real.toNNReal h
  have hh' : 0<h' := Real.toNNReal_pos.mpr (by linarith)
  let S (n : Nat) := X ((n:NNReal)*h')
  obtain ⟨hm,hZero,hRect⟩ := Kyprianou.Ch06.levyUniformMeshIIDIncrements P X hX h' hh'
  have hConv (n : Nat) : Real.toNNReal ((n+1:Real)*h)=((n+1:Nat):NNReal)*h' := by
    rw [Real.toNNReal_mul (by positivity : 0≤(n+1:Real))]
    congr 1
    push_cast
    norm_num
  have hEquiv := Kyprianou.Ch07.Bridges.harmonicWeakSignSeriesPersistence P S hm hZero hRect
  let C : Set Omega := {w | ∀ j : Nat, 0<j → S j w<0}
  have hC : c≤P C := by
    apply measure_mono
    intro w hw j hj
    have h1 : (N:NNReal)≤(j:NNReal)*h' := by
      have hj' : (1:NNReal)≤(j:NNReal) := by exact_mod_cast hj
      have hhN : (N:NNReal)≤h' := by
        have hhN' : (N:Real)≤h := by dsimp [a] at hh; linarith [hh.1]
        exact_mod_cast (show (N:Real)≤(h':Real) by simpa [h',Real.coe_toNNReal _ hh0.le] using hhN')
      calc
        (N:NNReal) ≤ h' := hhN
        _ = 1*h' := by simp
        _ ≤ (j:NNReal)*h' := by gcongr
    have hh' := hw _ h1
    change S j w<0
    dsimp [S]
    linarith
  have hCp : 0<P C := hc.trans_le hC
  have hB := hEquiv.2 hCp
  have hlog : -Real.log (P C).toReal≤ -Real.log c.toReal :=
    neg_le_neg (Real.log_le_log hcR (ENNReal.toReal_mono (measure_ne_top _ _) hC))
  have hle := hB.trans (ENNReal.ofReal_le_ofReal hlog)
  have he : (∑' n : Nat, ENNReal.ofReal (1/(n+1:Real))*f ((n+1:Real)*h)) =
      (∑' n : Nat, ENNReal.ofReal (1/(n+1:Real))*P {w | 0≤S (n+1) w}) := by
    apply tsum_congr
    intro n
    dsimp [f,S]
    rw [hConv]
  exact he ▸ hle
