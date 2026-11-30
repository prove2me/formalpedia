-- Prove2me | solution 1 for exists_enet_subset_from_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:53:16.216019+00:00
-- url     : https://prove2.me/submissions/0814ea83-b359-4d73-8dca-0bcc9c08b001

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
import Theorems.hex_e7.hex_df.Thm_exists_optimal_enet

set_option autoImplicit false
noncomputable section
open Set Metric
open scoped BigOperators
open Classical
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {eps : ℝ} {s : Set A}
    (heps : 0 < eps) (hs : TotallyBounded s) (hsne : s.Nonempty) :
    ∃ t : Finset A, IsENet t eps s ∧ (t : Set A) ⊆ s ∧
      (t.card : WithTop ℕ) ≤ coveringNumber (eps / 2) s := by
  have heps2 : 0 < eps / 2 := by linarith
  -- Get an optimal (eps/2)-net (which may have points outside s)
  obtain ⟨net, hnet_isNet, hnet_card⟩ := exists_optimal_enet heps2 hs
  -- hnet_card : net.card = coveringNumber(eps/2, s)
  obtain ⟨s₀, hs₀⟩ := hsne
  -- Define the projection: for x, if closedBall(x, eps/2) ∩ s is nonempty, pick an element
  -- Otherwise use s₀ (this case won't affect the covering property)
  let proj : A → A := fun x =>
    if h : (s ∩ closedBall x (eps / 2)).Nonempty then h.some else s₀
  -- Project the net to s
  let t' := net.image proj
  refine ⟨t', ?_, ?_, ?_⟩
  -- 1. t' is an eps-net for s
  · intro y hy
    -- y ∈ s, so by hnet_isNet, ∃ x ∈ net with y ∈ closedBall(x, eps/2)
    have hy_covered := hnet_isNet hy
    rw [mem_iUnion₂] at hy_covered
    obtain ⟨x, hx_mem, hy_ball⟩ := hy_covered
    have hdist_yx : dist y x ≤ eps / 2 := mem_closedBall.mp hy_ball
    -- proj x is in s ∩ closedBall(x, eps/2)
    have hproj_spec : (s ∩ closedBall x (eps / 2)).Nonempty := ⟨y, hy, hy_ball⟩
    have hproj_in : proj x ∈ s ∩ closedBall x (eps / 2) := by
      simp only [proj, dif_pos hproj_spec]
      exact hproj_spec.some_mem
    have hdist_proj_x : dist (proj x) x ≤ eps / 2 := mem_closedBall.mp hproj_in.2
    -- By triangle inequality: dist(y, proj x) ≤ dist(y, x) + dist(x, proj x) ≤ eps
    have hdist_y_proj : dist y (proj x) ≤ eps := by
      calc dist y (proj x) ≤ dist y x + dist x (proj x) := dist_triangle y x (proj x)
        _ ≤ eps / 2 + eps / 2 := add_le_add hdist_yx (by rw [dist_comm]; exact hdist_proj_x)
        _ = eps := by ring
    have hproj_in_t' : proj x ∈ t' := Finset.mem_image.mpr ⟨x, hx_mem, rfl⟩
    exact mem_iUnion₂.mpr ⟨proj x, hproj_in_t', mem_closedBall.mpr hdist_y_proj⟩
  -- 2. t' ⊆ s
  · intro z hz
    rw [Finset.mem_coe, Finset.mem_image] at hz
    obtain ⟨x, _, rfl⟩ := hz
    by_cases h : (s ∩ closedBall x (eps / 2)).Nonempty
    · simp only [proj, dif_pos h]; exact h.some_mem.1
    · simp only [proj, dif_neg h]; exact hs₀
  -- 3. |t'| ≤ coveringNumber(eps/2, s)
  · have h_card_le : t'.card ≤ net.card := Finset.card_image_le
    calc (t'.card : WithTop ℕ) ≤ net.card := by exact_mod_cast h_card_le
      _ = coveringNumber (eps / 2) s := hnet_card
