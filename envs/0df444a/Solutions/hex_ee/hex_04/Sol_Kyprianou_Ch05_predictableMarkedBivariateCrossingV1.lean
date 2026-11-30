-- Prove2me | solution 1 for Kyprianou.Ch05.predictableMarkedBivariateCrossingV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:26:35.584436+00:00
-- url     : https://prove2.me/submissions/c2a58c23-c57c-4b36-a1db-af986de04080

import Mathlib
import Theorems.hex_a3.hex_31.Thm_Kyprianou_Ch05_predictableTimeCoordinateV1
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega] (F : Filtration NNReal inferInstance)
    (V W : NNReal → Omega → ℝ)
    (hV : Measurable[F.predictable] (Function.uncurry V))
    (hW : Measurable[F.predictable] (Function.uncurry W))
    (eta x : ℝ) (T S B A : Set ℝ)
    (hT : MeasurableSet T) (hS : MeasurableSet S)
    (hB : MeasurableSet B) (hA : MeasurableSet A) :
    let psi := fun (s : ℝ) (z : ℝ × ℝ) (w : Omega) =>
      if 0 < s ∧ z.1 ∈ T ∧ V s.toNNReal w ∈ S ∧
        x - W s.toNNReal w ∈ B ∧
        W s.toNNReal w + z.2 - x ∈ A ∧
        W s.toNNReal w ≤ x ∧ x < W s.toNNReal w + z.2
      then ENNReal.ofReal (Real.exp (-eta*s)) else 0
    Measurable[F.predictable.prod inferInstance]
      (fun p : (NNReal × Omega) × (ℝ × ℝ) => psi (p.1.1 : ℝ) p.2 p.1.2) := by
  classical
  dsimp only
  let m := F.predictable.prod (inferInstance : MeasurableSpace (ℝ × ℝ))
  have ht : Measurable[m] (fun p : (NNReal × Omega) × (ℝ × ℝ) => (p.1.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp ((predictableTimeCoordinateV1 F).comp measurable_fst)
  have hv : Measurable[m] (fun p : (NNReal × Omega) × (ℝ × ℝ) => V p.1.1 p.1.2) :=
    hV.comp measurable_fst
  have hw : Measurable[m] (fun p : (NNReal × Omega) × (ℝ × ℝ) => W p.1.1 p.1.2) :=
    hW.comp measurable_fst
  have hz1 : Measurable[m] (fun p : (NNReal × Omega) × (ℝ × ℝ) => p.2.1) :=
    measurable_fst.comp measurable_snd
  have hz2 : Measurable[m] (fun p : (NNReal × Omega) × (ℝ × ℝ) => p.2.2) :=
    measurable_snd.comp measurable_snd
  have hb := hw.const_sub x
  have hc := hw.add hz2
  have ha := hc.sub_const x
  have hset : MeasurableSet[m] {p : (NNReal × Omega) × (ℝ × ℝ) |
      0 < (p.1.1 : ℝ) ∧ p.2.1 ∈ T ∧ V p.1.1 p.1.2 ∈ S ∧
      x - W p.1.1 p.1.2 ∈ B ∧ W p.1.1 p.1.2 + p.2.2 - x ∈ A ∧
      W p.1.1 p.1.2 ≤ x ∧ x < W p.1.1 p.1.2 + p.2.2} :=
    (measurableSet_lt measurable_const ht).inter
      ((hT.preimage hz1).inter ((hS.preimage hv).inter ((hB.preimage hb).inter
        ((hA.preimage ha).inter ((measurableSet_le hw measurable_const).inter
          (measurableSet_lt measurable_const hc))))))
  have hdisc := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (ht.const_mul (-eta)))
  simp only [Real.toNNReal_coe]
  exact Measurable.ite hset hdisc measurable_const

