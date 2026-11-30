-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.boundedAboveWalkWithNegativeStepDrifts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:56:51.247343+00:00
-- url     : https://prove2.me/submissions/579eec01-c690-4ef0-a140-5551a1f7d75d

import Theorems.hex_e8.hex_9e.Thm_Kyprianou_Ch07_Bridges_negativeStepMarginPositiveProbability
import Theorems.hex_32.hex_09.Thm_Kyprianou_Ch07_Bridges_walkShiftedIncrementTailMeasurable
import Theorems.hex_58.hex_0b.Thm_Kyprianou_Ch07_Bridges_independentTailEventsRecur
import Theorems.hex_79.hex_8d.Thm_Kyprianou_Ch07_Bridges_recurringUniformDownwardDrops
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution {Omega : Type} [m0 : MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (hm : ∀ n, Measurable (S n))
    (hZero : ∀ᵐ w ∂P, S 0 w=0)
    (hi : iIndepFun (fun i w => S (i+1) w-S i w) P)
    (hId : ∀ i, P.map (fun w => S (i+1) w-S i w) =
      P.map (fun w => S 1 w-S 0 w))
    (hShift : ∀ n, P.map (fun (w : Omega) (k : Nat) => S (n+k) w-S n w) =
      P.map (fun (w : Omega) (k : Nat) => S k w))
    (hNeg : 0<P {w | S 1 w-S 0 w<0})
    (hBdd : 0<P {w | BddAbove (range (fun k : Nat => S k w))}) :
    ∀ᵐ w ∂P, Tendsto (fun n : Nat => S n w) atTop atBot := by
  classical
  let D (i : Nat) (w : Omega) := S (i+1) w-S i w
  let m (i : Nat) := MeasurableSpace.comap (D i) (inferInstance : MeasurableSpace Real)
  have hDm (i : Nat) : Measurable (D i) := (hm (i+1)).sub (hm i)
  have hmle (i : Nat) : m i≤m0 := (hDm i).comap_le
  obtain ⟨d,hd,hp⟩ := Kyprianou.Ch07.Bridges.negativeStepMarginPositiveProbability P (D 0) hNeg
  let B (R : Nat) : Set Omega := {w | ∀ k : Nat, S k w≤(R:Real)}
  have hU : {w | BddAbove (range (fun k : Nat => S k w))} = ⋃ R : Nat, B R := by
    ext w
    simp only [mem_ofPred_eq,mem_iUnion]
    constructor
    · rintro ⟨b,hb⟩
      obtain ⟨R,hR⟩ := exists_nat_ge b
      exact ⟨R,fun k => (hb (mem_range_self k)).trans hR⟩
    · rintro ⟨R,hR⟩
      exact ⟨(R:Real),fun x hx => by obtain ⟨k,rfl⟩:=hx; exact hR k⟩
  obtain ⟨R,hR⟩ : ∃ R : Nat, 0<P (B R) := by
    by_contra! h
    have hz (n : Nat) : P (B n)=0 := le_antisymm (h n) bot_le
    rw [hU] at hBdd
    have hh := measure_iUnion_le (μ:=P) B
    simp_rw [hz,tsum_zero] at hh
    exact hBdd.not_ge hh
  obtain ⟨L,hL⟩ := exists_nat_ge (((R:Real)+d)/d)
  let N := L+1
  have hNd : (R:Real)+d ≤ (N:Real)*d := by
    have hh := (div_le_iff₀ hd).1 hL
    dsimp [N]
    push_cast
    linarith
  let A : Set Omega := {w | ∀ i<N, D i w≤ -d}
  let C : Set Omega := {w | ∀ k : Nat, S (N+k) w-S N w≤(R:Real)}
  have hA : MeasurableSet[⨆ i ∈ Iio N, m i] A := by
    rw [show A=⋂ i : Nat, if i<N then {w | D i w≤ -d} else univ by ext w; simp [A]]
    apply MeasurableSet.iInter
    intro i
    split_ifs with h
    · have hm' : Measurable[⨆ j ∈ Iio N, m j] (D i) :=
        Measurable.of_comap_le (le_iSup_of_le i (le_iSup_of_le h le_rfl))
      exact measurableSet_le hm' measurable_const
    · exact MeasurableSet.univ
  have hC : MeasurableSet[⨆ i ∈ Ici N, m i] C := by
    rw [show C=⋂ k : Nat, {w | S (N+k) w-S N w≤(R:Real)} by ext w; simp [C]]
    exact MeasurableSet.iInter fun k => measurableSet_le
      (Kyprianou.Ch07.Bridges.walkShiftedIncrementTailMeasurable S N k) measurable_const
  have hAp : 0<P A := by
    have he : A=⋂ i ∈ Finset.range N, D i ⁻¹' Iic (-d) := by ext w; simp [A]
    rw [he,hi.measure_inter_preimage_eq_mul (Finset.range N) (fun i _ => measurableSet_Iic)]
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi'
    have he' : P (D i ⁻¹' Iic (-d))=P (D 0 ⁻¹' Iic (-d)) := by
      rw [← Measure.map_apply (hDm i) measurableSet_Iic,hId i,
        Measure.map_apply (hDm 0) measurableSet_Iic]
    rw [he']
    exact hp.ne'
  have hCp : 0<P C := by
    let V : Set (Nat → Real) := {f | ∀ k : Nat, f k≤(R:Real)}
    have hV : MeasurableSet V := by
      rw [show V=⋂ k : Nat, {f | f k≤(R:Real)} by ext f; simp [V]]
      exact MeasurableSet.iInter fun k => measurableSet_le (measurable_pi_apply k) measurable_const
    have h1 : P C=P (B R) := by
      change P ((fun w (k : Nat) => S (N+k) w-S N w) ⁻¹' V) =
        P ((fun w (k : Nat) => S k w) ⁻¹' V)
      have hM : Measurable (fun (w : Omega) (k : Nat) => S (N+k) w-S N w) :=
        measurable_pi_lambda _ fun k => (hm (N+k)).sub (hm N)
      rw [← Measure.map_apply hM hV,hShift N,Measure.map_apply (measurable_pi_lambda _ hm) hV]
    rwa [h1]
  have hInd : Indep (⨆ i ∈ Iio N, m i) (⨆ i ∈ Ici N, m i) P :=
    indep_iSup_of_disjoint hmle hi.iIndep (by
      apply Set.disjoint_left.2
      intro i h1 h2
      have hh1 : i < N := h1
      have hh2 : N ≤ i := h2
      exact (not_lt_of_ge hh2) hh1)
  have hAC : 0<P (A∩C) := by
    rw [(hInd.indepSet_of_measurableSet hA hC).measure_inter_eq_mul]
    exact ENNReal.mul_pos hAp.ne' hCp.ne'
  let E (n : Nat) : Set Omega := {w | ∀ k : Nat, 0<k → S (n+k) w-S n w≤ -d}
  have hPref (w : Omega) (hw : w∈A) :
      ∀ k : Nat, k≤N → S k w-S 0 w≤ -(k:Real)*d := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hw k (by omega)
      change S (k+1) w-S k w≤ -d at h2
      push_cast
      linarith
  have hSub : A∩C ⊆ E 0 := by
    intro w hw k hk
    simp only [zero_add]
    by_cases h : k≤N
    · have hh := hPref w hw.1 k h
      have hk' : (1:Real)≤(k:Real) := by exact_mod_cast hk
      nlinarith
    · have hNk : N≤k := le_of_not_ge h
      have h1 := hPref w hw.1 N le_rfl
      have h2 := hw.2 (k-N)
      rw [Nat.add_sub_of_le hNk] at h2
      linarith
  have hE0 : 0<P (E 0) := hAC.trans_le (measure_mono hSub)
  have hE (n : Nat) : MeasurableSet[⨆ i ≥ n, m i] (E n) := by
    rw [show E n=⋂ k : Nat, if 0<k then {w | S (n+k) w-S n w≤ -d} else univ by
      ext w; simp [E]]
    apply MeasurableSet.iInter
    intro k
    split_ifs
    · exact measurableSet_le (Kyprianou.Ch07.Bridges.walkShiftedIncrementTailMeasurable S n k) measurable_const
    · exact MeasurableSet.univ
  have hLaw (n : Nat) : P (E n)=P (E 0) := by
    let V : Set (Nat→Real) := {f | ∀ k : Nat, 0<k → f k≤ -d}
    have hV : MeasurableSet V := by
      rw [show V=⋂ k : Nat, if 0<k then {f | f k≤ -d} else univ by ext f; simp [V]]
      apply MeasurableSet.iInter
      intro k
      split_ifs
      · exact measurableSet_le (measurable_pi_apply k) measurable_const
      · exact MeasurableSet.univ
    change P ((fun w (k : Nat) => S (n+k) w-S n w) ⁻¹' V) =
      P ((fun w (k : Nat) => S (0+k) w-S 0 w) ⁻¹' V)
    have hM (j : Nat) : Measurable (fun (w : Omega) (k : Nat) => S (j+k) w-S j w) :=
      measurable_pi_lambda _ fun k => (hm (j+k)).sub (hm j)
    rw [← Measure.map_apply (hM n) hV,← Measure.map_apply (hM 0) hV,hShift n,hShift 0]
  have hRec := Kyprianou.Ch07.Bridges.independentTailEventsRecur P m hmle hi.iIndep E hE
    (P (E 0)) hE0 (fun n => (hLaw n).ge)
  filter_upwards [hRec] with w hw
  apply Kyprianou.Ch07.Bridges.recurringUniformDownwardDrops (fun n => S n w) d hd
  intro L
  obtain ⟨n,hn,hEn⟩ := hw L
  refine ⟨n,hn,fun k hk => ?_⟩
  have hh := hEn (k-n) (Nat.sub_pos_of_lt hk)
  rw [Nat.add_sub_of_le hk.le] at hh
  linarith
