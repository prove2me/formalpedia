-- Prove2me | solution 1 for Kyprianou.Ch10.Lamperti.encodeKilled_lampertiReverse_measurable_of_right_continuous
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T20:24:24.061554+00:00
-- url     : https://prove2.me/submissions/71893b58-a397-49f2-b081-ecfab2e55fe7

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_a6.hex_38.Thm_Kyprianou_Ch10_Lamperti_process_joint_measurable_of_right_continuous
import Theorems.hex_af.hex_88.Thm_Kyprianou_Ch10_Lamperti_occupation_measurable_of_joint
import Theorems.hex_c0.hex_43.Thm_Kyprianou_Ch10_Lamperti_inverse_occupation_measurable_of_joint
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

/-- Node M2.4 (headline): measurability of the killed Lamperti-reverse
encoding, in exactly the form consumed by the reverse direction of
Theorem 10.2 and by clause 2 of Theorem 10.14. Hypothesis package:
coordinate measurability (a `CSBPRaw` field) plus right-continuity of
every path. The a.e.-per-law packages `HasCadlagPaths` /
`HasAlmostSureCadlag` do NOT suffice for this measure-free statement
(see the M2 falsify record: a law-null spike factor carries a
nonmeasurable graph). -/
theorem solution :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω),
      (∀ (ω : Ω) (t : Kyprianou.Ch10.Time),
        Tendsto (fun s : Kyprianou.Ch10.Time => Y.process s ω)
          (nhdsWithin t (Set.Ici t)) (nhds (Y.process t ω))) →
      Measurable (fun ω : Ω => fun t : Kyprianou.Ch10.Time =>
        Kyprianou.Ch10.encodeKilled (Kyprianou.Ch10.lampertiReverse Y ω t)) := by
  intro Ω _ Y hrc
  have hjoint : Measurable (fun p : Kyprianou.Ch10.Time × Ω => Y.process p.1 p.2) :=
    Kyprianou.Ch10.Lamperti.process_joint_measurable_of_right_continuous Y hrc
  apply measurable_pi_lambda
  intro t
  -- the inverse occupation clock at level t, as a measurable random time
  have hphi : Measurable (fun ω : Ω =>
      Kyprianou.Ch10.Clock.inverse (Kyprianou.Ch10.Clock.occupation Y.process ω)
        (t : Kyprianou.Ch10.Mass)) :=
    Kyprianou.Ch10.Lamperti.inverse_occupation_measurable_of_joint Y hjoint _
  -- evaluation of the jointly measurable process at the random time
  have heval : Measurable (fun ω : Ω => Y.process
      (Kyprianou.Ch10.Clock.inverse (Kyprianou.Ch10.Clock.occupation Y.process ω)
        (t : Kyprianou.Ch10.Mass)).toNNReal ω) :=
    hjoint.comp ((ENNReal.measurable_toNNReal.comp hphi).prodMk measurable_id)
  -- the two components of the encoding
  have hset1 : MeasurableSet {ω : Ω |
      Kyprianou.Ch10.Clock.inverse (Kyprianou.Ch10.Clock.occupation Y.process ω)
        (t : Kyprianou.Ch10.Mass) = ⊤} :=
    hphi (measurableSet_singleton ⊤)
  have hset2 : MeasurableSet {ω : Ω |
      Kyprianou.Ch10.Clock.inverse (Kyprianou.Ch10.Clock.occupation Y.process ω)
          (t : Kyprianou.Ch10.Mass) = ⊤ ∨
        Y.process (Kyprianou.Ch10.Clock.inverse
          (Kyprianou.Ch10.Clock.occupation Y.process ω)
          (t : Kyprianou.Ch10.Mass)).toNNReal ω = ⊤} :=
    hset1.union (heval (measurableSet_singleton ⊤))
  have hc1 : Measurable (fun ω : Ω =>
      if Kyprianou.Ch10.Clock.inverse (Kyprianou.Ch10.Clock.occupation Y.process ω)
          (t : Kyprianou.Ch10.Mass) = ⊤ then (0 : ℝ)
      else (Y.process (Kyprianou.Ch10.Clock.inverse
        (Kyprianou.Ch10.Clock.occupation Y.process ω)
        (t : Kyprianou.Ch10.Mass)).toNNReal ω).toReal) :=
    measurable_const.piecewise hset1 (ENNReal.measurable_toReal.comp heval)
  have hc2 : Measurable (fun ω : Ω =>
      if Kyprianou.Ch10.Clock.inverse (Kyprianou.Ch10.Clock.occupation Y.process ω)
          (t : Kyprianou.Ch10.Mass) = ⊤ ∨
        Y.process (Kyprianou.Ch10.Clock.inverse
          (Kyprianou.Ch10.Clock.occupation Y.process ω)
          (t : Kyprianou.Ch10.Mass)).toNNReal ω = ⊤ then (1 : ℝ) else 0) :=
    measurable_const.piecewise hset2 measurable_const
  have hpair : Measurable (fun ω : Ω =>
      (if Kyprianou.Ch10.Clock.inverse (Kyprianou.Ch10.Clock.occupation Y.process ω)
          (t : Kyprianou.Ch10.Mass) = ⊤ then (0 : ℝ)
       else (Y.process (Kyprianou.Ch10.Clock.inverse
         (Kyprianou.Ch10.Clock.occupation Y.process ω)
         (t : Kyprianou.Ch10.Mass)).toNNReal ω).toReal,
       if Kyprianou.Ch10.Clock.inverse (Kyprianou.Ch10.Clock.occupation Y.process ω)
          (t : Kyprianou.Ch10.Mass) = ⊤ ∨
        Y.process (Kyprianou.Ch10.Clock.inverse
          (Kyprianou.Ch10.Clock.occupation Y.process ω)
          (t : Kyprianou.Ch10.Mass)).toNNReal ω = ⊤ then (1 : ℝ) else 0)) :=
    hc1.prodMk hc2
  have hfun : (fun ω : Ω => Kyprianou.Ch10.encodeKilled (Kyprianou.Ch10.lampertiReverse Y ω t)) =
      (fun ω : Ω =>
      (if Kyprianou.Ch10.Clock.inverse (Kyprianou.Ch10.Clock.occupation Y.process ω)
          (t : Kyprianou.Ch10.Mass) = ⊤ then (0 : ℝ)
       else (Y.process (Kyprianou.Ch10.Clock.inverse
         (Kyprianou.Ch10.Clock.occupation Y.process ω)
         (t : Kyprianou.Ch10.Mass)).toNNReal ω).toReal,
       if Kyprianou.Ch10.Clock.inverse (Kyprianou.Ch10.Clock.occupation Y.process ω)
          (t : Kyprianou.Ch10.Mass) = ⊤ ∨
        Y.process (Kyprianou.Ch10.Clock.inverse
          (Kyprianou.Ch10.Clock.occupation Y.process ω)
          (t : Kyprianou.Ch10.Mass)).toNNReal ω = ⊤ then (1 : ℝ) else 0)) := by
    funext ω
    by_cases h1 : Kyprianou.Ch10.Clock.inverse
        (Kyprianou.Ch10.Clock.occupation Y.process ω) (t : Kyprianou.Ch10.Mass) = ⊤
    · simp [Kyprianou.Ch10.lampertiReverse, Kyprianou.Ch10.encodeKilled, h1]
    · by_cases h2 : Y.process (Kyprianou.Ch10.Clock.inverse
          (Kyprianou.Ch10.Clock.occupation Y.process ω)
          (t : Kyprianou.Ch10.Mass)).toNNReal ω = ⊤
      · simp [Kyprianou.Ch10.lampertiReverse, Kyprianou.Ch10.encodeKilled, h1, h2]
      · simp [Kyprianou.Ch10.lampertiReverse, Kyprianou.Ch10.encodeKilled, h1, h2]
  rw [hfun]
  exact hpair
