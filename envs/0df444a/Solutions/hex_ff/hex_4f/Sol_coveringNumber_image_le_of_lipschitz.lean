-- Prove2me | solution 1 for coveringNumber_image_le_of_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:03:29.679167+00:00
-- url     : https://prove2.me/submissions/2b5193da-f68e-4f91-91ec-ec727befc491

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Nat.WithBot
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Normed.Lp.PiLp
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Theorems.hex_6c.hex_0c.Thm_IsENet_image_of_lipschitz

set_option autoImplicit false
variable {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
theorem _root_.solution [DecidableEq B] {L : ℝ} (hL : 0 < L) {f : A → B}
    (hf : ∀ x y : A, dist (f x) (f y) ≤ L * dist x y)
    {eps : ℝ} {s : Set A} :
    coveringNumber (L * eps) (f '' s) ≤ coveringNumber eps s := by
  -- If coveringNumber eps s = ⊤, the inequality is trivial
  by_cases h : coveringNumber eps s = ⊤
  · simp [h]
  -- Otherwise, there exists a finite ε-net for s
  · push Not at h
    -- Extract the covering number as a natural number
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h
    -- The set of ε-net sizes is nonempty (since coveringNumber < ⊤)
    have hne : {m : WithTop ℕ | ∃ t : Finset A, IsENet t eps s ∧ ↑t.card = m}.Nonempty := by
      by_contra hemp
      have hemp' : {m : WithTop ℕ | ∃ t : Finset A, IsENet t eps s ∧ ↑t.card = m} = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hemp
      have : coveringNumber eps s = ⊤ := by
        unfold coveringNumber
        simp only [hemp', WithTop.sInf_empty]
      exact h this
    -- Get a finite ε-net achieving the infimum
    have hmem := csInf_mem hne
    obtain ⟨t, ht_net, ht_card⟩ := hmem
    have hnet_image := IsENet.image_of_lipschitz (le_of_lt hL) hf ht_net
    have hcard_le : (t.image f).card ≤ t.card := Finset.card_image_le
    calc coveringNumber (L * eps) (f '' s)
      _ ≤ (t.image f).card := coveringNumber_le_card hnet_image
      _ ≤ t.card := by exact_mod_cast hcard_le
      _ = coveringNumber eps s := ht_card
