-- Prove2me | solution 1 for OAI.Geometry.Hirsch.finiteScale
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T20:47:54.394693+00:00
-- url     : https://prove2.me/submissions/41f582b0-6aec-4370-901d-e6ac897e1407

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Definitions.hex_75.hex_ed.Def_OAIHirschPolytopes
import Definitions.hex_16.hex_f6.Def_OAIQ553HIB000
import Theorems.hex_62.hex_07.Thm_OAI_Geometry_Hirsch_scheduler

section
-- module Solutions.OAIQ553HI.Hirsch_Admissibility
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module

namespace OAI.Geometry.Hirsch

variable {Coord Row : Type}

namespace Blocking

variable (block : Blocking Coord Row)

variable {viable : Set Coord → Prop} {limit : ℕ}

theorem thin_admissible [Finite Coord] (hv : viable univ) :
    block.thin limit ⊆ block.admissible viable limit := by
  rintro pt ⟨hp, hd⟩
  exact ⟨hp, univ, hv, fun _ _ => subset_univ _, (Submodule.finrank_mono inf_le_right).trans hd⟩

end Blocking
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Asymptotics
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Filter

namespace OAI.Geometry.Hirsch

theorem eventually_power {exp : ℝ} (hp : 0 < exp) (bound : ℝ) :
    ∀ᶠ n : ℕ in atTop, bound ≤ (n : ℝ) ^ exp :=
  ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop bound)

theorem eventually_dominate {lo hi : ℝ} (hh : lo < hi) (factor : ℝ) :
    ∀ᶠ n : ℕ in atTop, factor * (n : ℝ) ^ lo ≤ (n : ℝ) ^ hi := by
  filter_upwards [eventually_power (sub_pos.mpr hh) factor, eventually_gt_atTop 0] with n hn hp
  calc
    _ ≤ (n : ℝ) ^ (hi - lo) * (n : ℝ) ^ lo := by gcongr
    _ = _ := by rw [← Real.rpow_add (by positivity), sub_add_cancel]

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Traversals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

variable {a b lo hi : ℝ} {read : ℝ → ℝ}

theorem breaks_split (cuts : Finset ℝ) {u : ℝ} (hu : u ∈ Icc a b) :
    breaks cuts a u + breaks cuts u b ≤ breaks cuts a b := by
  unfold breaks
  rw [← Finset.card_union_of_disjoint]
  · apply Finset.card_le_card
    simp only [Finset.subset_iff, Finset.mem_union, Finset.mem_filter, mem_Ioo]
    grind
  · simp only [Finset.disjoint_left, Finset.mem_filter, mem_Ioo]
    grind

theorem count_traversals (cuts : Finset ℝ) (hc : Continuous read) (cost : ℕ)
    {count : ℕ} (left right : Fin count → ℝ) (hw : ∀ idx, left idx < right idx)
    (ho : ∀ first last, first < last → right first ≤ left last)
    (hab : a ≤ b) (hs : ∀ idx, Spans (read a) (read b) (left idx) (right idx))
    (hb : ∀ idx s t, a ≤ s → s ≤ t → t ≤ b →
      Spans (read s) (read t) (left idx) (right idx) → cost ≤ breaks cuts s t) :
    count * cost ≤ breaks cuts a b := by
  induction count generalizing a b with
  | zero => simp
  | succ count ih =>
    have hzero := hs 0
    have hwidth := hw 0
    have htail : ∀ idx : Fin count, right 0 ≤ left idx.succ := fun idx => ho _ _ (Fin.succ_pos idx)
    have hrest := fun first last (hh : first < last) =>
      ho (Fin.succ first) (Fin.succ last) (Fin.succ_lt_succ_iff.mpr hh)
    rcases le_total (read a) (read b) with hle | hle
    · obtain ⟨u, hu, he⟩ := intermediate_value_Icc hab hc.continuousOn
        (show right 0 ∈ Icc (read a) (read b) by unfold Spans at hzero; grind)
      have hf := hb 0 a u le_rfl hu.1 hu.2 (by unfold Spans at *; grind)
      have hl := ih (left ∘ Fin.succ) (right ∘ Fin.succ) (fun idx => hw _) hrest hu.2
        (by intro idx; have := hs idx.succ; have := htail idx; unfold Spans at *; simp only [Function.comp_apply]; grind)
        (fun idx s t hh => hb idx.succ s t (hu.1.trans hh))
      rw [Nat.succ_mul]
      have := breaks_split cuts hu
      omega
    · obtain ⟨u, hu, he⟩ := intermediate_value_Icc' hab hc.continuousOn
        (show right 0 ∈ Icc (read b) (read a) by unfold Spans at hzero; grind)
      have hf := hb 0 u b hu.1 hu.2 le_rfl (by unfold Spans at *; grind)
      have hl := ih (left ∘ Fin.succ) (right ∘ Fin.succ) (fun idx => hw _) hrest hu.1
        (by intro idx; have := hs idx.succ; have := htail idx; unfold Spans at *; simp only [Function.comp_apply]; grind)
        (fun idx s t hh hh' hh'' => hb idx.succ s t hh hh' (hh''.trans hu.2))
      rw [Nat.succ_mul]
      have := breaks_split cuts hu
      omega

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Paths
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

variable {Space : Type} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
  {region : Set Space} {a b : ℝ} {cuts : Finset ℝ} {path : ℝ → Space}

theorem Broken.restrict (hp : Broken region path cuts a b) {s t : ℝ} (hs : a ≤ s) (ht : t ≤ b) :
    Broken region path cuts s t :=
  ⟨hp.continuous, fun _ hh => hp.inside ⟨hs.trans hh.1, hh.2.trans ht⟩,
    fun u v hu huv hv => hp.chord u v (hs.trans hu) huv (hv.trans ht)⟩

theorem Broken.segment_subset (hp : Broken region path cuts a b) (hab : a ≤ b) (hz : breaks cuts a b = 0) :
    segment ℝ (path a) (path b) ⊆ region :=
  (hp.chord a b le_rfl hab le_rfl hz).trans hp.inside.image_subset

theorem line_start (first last : Space) (stop : ℝ) : line first last stop (stop - 1) = first := by
  simp [line]

theorem line_stop (first last : Space) (stop : ℝ) : line first last stop stop = last := by simp [line]

theorem broken_line {first last : Space} (hs : segment ℝ first last ⊆ region) (stop : ℝ) :
    Broken region (line first last stop) ∅ (stop - 1) stop := by
  constructor
  · unfold line; fun_prop
  · rintro t ⟨hl, hu⟩
    apply hs
    refine ⟨stop - t, 1 - (stop - t), by linarith, by linarith, by ring, ?_⟩
    unfold line
    module
  · rintro s t _ hst _ _ _ ⟨u, v, hu, hv, he, rfl⟩
    have hh : u • s + v • t ∈ Icc s t :=
      convex_Icc _ _ (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hu hv he
    refine ⟨_, hh, ?_⟩
    rw [show u = 1 - v by linarith]
    unfold line
    simp only [smul_eq_mul]
    module

theorem Broken.prepend (hp : Broken region path cuts a b) (hab : a ≤ b)
    {first : Space} (hs : segment ℝ first (path a) ⊆ region) :
    ∃ next, Broken region next (insert a cuts) (a - 1) b ∧ next (a - 1) = first ∧ next b = path b := by
  let head := line first (path a) a
  have hh := broken_line hs a
  let next := fun t => if t ≤ a then head t else path t
  have hl : ∀ t ≤ a, next t = head t := fun t ht => by simp [next, ht]
  have hr : ∀ t, a ≤ t → next t = path t := by
    intro t ht
    rcases ht.eq_or_lt with rfl | hlt
    · simp [next, head, line_stop]
    · simp [next, hlt.not_ge]
  refine ⟨next, ?_, (hl _ (by linarith)).trans (line_start _ _ _), hr _ hab⟩
  constructor
  · exact hh.continuous.if_le hp.continuous continuous_id continuous_const
      (fun t ht => by subst t; exact line_stop _ _ _)
  · rintro t ⟨ht, ht'⟩
    rcases le_total t a with he | he
    · rw [hl _ he]; exact hh.inside ⟨ht, he⟩
    · rw [hr _ he]; exact hp.inside ⟨he, ht'⟩
  · intro s t hstart hst hend hz
    have hempty : ∀ u ∈ insert a cuts, u ∉ Ioo s t := by
      simpa [breaks, Finset.filter_eq_empty_iff] using hz
    by_cases ht : t ≤ a
    · rw [hl _ (hst.trans ht), hl _ ht]
      rintro pt hpt
      obtain ⟨u, hu, he⟩ := hh.chord s t hstart hst ht (by simp [breaks]) hpt
      exact ⟨u, hu, (hl _ (hu.2.trans ht)).trans he⟩
    · have hs' : a ≤ s := by have := hempty a (Finset.mem_insert_self ..); grind
      have hz' : breaks cuts s t = 0 := by
        simp only [breaks, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun u hu => hempty u (Finset.mem_insert_of_mem hu)
      rw [hr _ hs', hr _ (hs'.trans hst)]
      rintro pt hpt
      obtain ⟨u, hu, he⟩ := hp.chord s t hs' hst hend hz' hpt
      exact ⟨u, hu, (hr _ (hs'.trans hu.1)).trans he⟩

theorem Segments.broken {len : ℕ} {pts : Fin (len + 1) → Space}
    (hs : Segments region pts) (hp : 0 < len) :
    ∃ path cuts a b, a ≤ b ∧ Broken region path cuts a b ∧
      path a = pts 0 ∧ path b = pts (Fin.last len) ∧ cuts.card < len := by
  induction len with
  | zero => omega
  | succ len ih =>
    have hf : segment ℝ (pts 0) (pts (Fin.succ 0)) ⊆ region := hs 0
    by_cases hz : len = 0
    · subst len
      exact ⟨_, ∅, 0 - 1, 0, by norm_num, broken_line hf 0,
        line_start _ _ _, line_stop _ _ _, by simp⟩
    have hh : Segments region (Fin.tail pts) := fun idx => hs idx.succ
    obtain ⟨path, cuts, a, b, hab, hb, hl, hr, hc⟩ := ih hh (by omega)
    obtain ⟨next, hn, hl', hr'⟩ := hb.prepend hab (first := pts 0) (by rw [hl]; exact hf)
    exact ⟨_, _, _, _, by linarith, hn, hl', hr'.trans hr,
      lt_of_le_of_lt (Finset.card_insert_le _ _) (Nat.succ_lt_succ hc)⟩

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Episode
attribute [-simp] _root_.OAI.Geometry.Hirsch.Tuned.line_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

variable {Coord : Type} [Fintype Coord] {region : Set (Timed Coord)}
  {path : ℝ → Timed Coord} {cuts : Finset ℝ} {a b lo hi : ℝ} {cost : ℕ}

theorem CrossingBound.breaks (hc : CrossingBound region lo hi (cost + 1))
    (hp : Broken region path cuts a b) (hab : a ≤ b) (hs : Spans (path a).1 (path b).1 lo hi) :
    cost ≤ OAI.Geometry.Hirsch.breaks cuts a b := by
  obtain ⟨len, hl, hh⟩ := links_of_breaks 1 hab (fun s t hs hst ht hz =>
    ⟨1, le_rfl, Links.cons ((hp.restrict hs ht).segment_subset hst hz) (Links.nil _)⟩)
  have he := hc.links hh hs
  omega

theorem crossing_of_breaks (hw : lo < hi)
    (hc : ∀ path cuts a b, Broken region path cuts a b → a ≤ b →
      Spans (path a).1 (path b).1 lo hi → cost ≤ breaks cuts a b) :
    CrossingBound region lo hi (cost + 1) := by
  intro len pts hs hspan
  have hpos : 0 < len := by
    by_contra! hn
    have he : Fin.last len = 0 := Fin.ext (by simpa using Nat.eq_zero_of_le_zero hn)
    simp [Spans, he] at hspan
    linarith
  obtain ⟨path, cuts, a, b, hab, hp, hl, hr, hn⟩ := hs.broken hpos
  have hh := hc path cuts a b hp hab (by rwa [hl, hr])
  have ht : breaks cuts a b ≤ cuts.card := Finset.card_filter_le _ _
  omega

theorem episodes_crossing {count : ℕ} (episodes : Episodes count)
    (hc : ∀ idx, CrossingBound region (episodes.left idx) (episodes.right idx) (cost + 1)) :
    CrossingBound region 0 1 (count * cost + 1) := by
  apply crossing_of_breaks zero_lt_one
  intro path cuts a b hp hab hs
  apply count_traversals cuts hp.continuous.fst cost episodes.left episodes.right episodes.width
    (fun _ _ hh => (episodes.ordered hh).le) hab
  · exact fun idx => ⟨hs.1.trans (episodes.positive idx).le, (episodes.interior idx).le.trans hs.2⟩
  · exact fun idx _ _ hl hle hr hh => (hc idx).breaks (hp.restrict hl hr) hle hh

theorem Phases.alternative (ph : Phases) (time : ℝ → ℝ) (a b : ℝ) :
    MapsTo time (Icc a b) (Iic ph.earlyEnd) ∨ MapsTo time (Icc a b) (Ici ph.lateStart) ∨
    MapsTo time (Icc a b) (Icc ph.bandLeft ph.bandRight) ∨
    ∃ side u v, a ≤ u ∧ u ≤ v ∧ v ≤ b ∧
      Spans (time u) (time v) (ph.overlapLeft side) (ph.overlapRight side) := by
  have aux : ∀ side s t, s ∈ Icc a b → t ∈ Icc a b →
      time s ≤ ph.overlapLeft side → ph.overlapRight side ≤ time t →
      ∃ side u v, a ≤ u ∧ u ≤ v ∧ v ≤ b ∧
        Spans (time u) (time v) (ph.overlapLeft side) (ph.overlapRight side) := by
    intro side s t hs ht hl hr
    rcases le_total s t with hle | hle
    · exact ⟨side, s, t, hs.1, hle, ht.2, (min_le_left _ _).trans hl, hr.trans (le_max_right _ _)⟩
    · exact ⟨side, t, s, ht.1, hle, hs.2, (min_le_right _ _).trans hl, hr.trans (le_max_left _ _)⟩
  by_cases he : MapsTo time (Icc a b) (Iic ph.earlyEnd)
  · exact Or.inl he
  by_cases hl : MapsTo time (Icc a b) (Ici ph.lateStart)
  · exact Or.inr (Or.inl hl)
  by_cases hb : MapsTo time (Icc a b) (Icc ph.bandLeft ph.bandRight)
  · exact Or.inr (Or.inr (Or.inl hb))
  right; right; right
  simp only [MapsTo, mem_Iic, mem_Ici, mem_Icc, not_forall, not_le, not_and_or] at he hl hb
  obtain ⟨s, hs, hh | hh⟩ := hb
  · obtain ⟨t, ht, hv⟩ := he
    exact aux false s t hs ht hh.le hv.le
  · obtain ⟨t, ht, hv⟩ := hl
    exact aux true t s ht hs hv.le hh.le

theorem Driver.crossing {buckets windows inner : ℕ} (driver : Driver region lo hi buckets windows cost)
    (hw : lo < hi) (overlaps : ∀ bucket side, CrossingBound region
      ((driver.phase bucket).overlapLeft side) ((driver.phase bucket).overlapRight side) (inner + 1)) :
    CrossingBound region lo hi (windows * min cost inner + 1) := by
  apply crossing_of_breaks hw
  intro path cuts a b hp hab hs
  obtain ⟨s, t, hs, hst, ht, hor, hm⟩ := trim hp.continuous.fst hab hw hs
  have sub := hp.restrict hs ht
  have hf := sub.inside (left_mem_Icc.mpr hst.le)
  have hl := sub.inside (right_mem_Icc.mpr hst.le)
  have hex : ∃ bucket, ∀ idx, Spans (driver.read bucket (path s)) (driver.read bucket (path t))
      (driver.work.left idx) (driver.work.right idx) := by
    rcases hor with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact driver.anchors _ hf _ hl hx hy
    · obtain ⟨bucket, hh⟩ := driver.anchors _ hl _ hf hy hx
      exact ⟨bucket, fun idx => by simpa [Spans, min_comm, max_comm] using hh idx⟩
  obtain ⟨bucket, hh⟩ := hex
  apply le_trans _ (breaks_mono cuts hs ht)
  apply count_traversals cuts ((driver.continuous bucket).comp hp.continuous) _ _ _
    driver.work.width (fun _ _ h => (driver.work.ordered h).le) hst.le hh
  intro idx u v hu huv hv hspan
  have small := sub.restrict hu hv
  have time := hm.mono_left (Icc_subset_Icc hu hv)
  rcases (driver.phase bucket).alternative (fun t => (path t).1) u v with he | hl | hb | ho
  · exact (min_le_left _ _).trans (driver.early bucket idx _ _ _ _ small huv
      (fun _ h => ⟨(time h).1, he h⟩) hspan)
  · exact (min_le_left _ _).trans (driver.late bucket idx _ _ _ _ small huv
      (fun _ h => ⟨hl h, (time h).2⟩) hspan)
  · exact (min_le_left _ _).trans (driver.band bucket idx _ _ _ _ small huv hb hspan)
  · obtain ⟨side, x, y, hx, hxy, hy, he⟩ := ho
    exact (min_le_right _ _).trans (((overlaps bucket side).breaks (small.restrict hx hy) hxy he).trans
      (breaks_mono cuts hx hy))

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Tracer
attribute [-simp] _root_.OAI.Geometry.Hirsch.Tuned.line_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

theorem hits_mark {len : ℕ} (time : Fin (len + 1) → ℝ) {mark : ℝ}
    (hspan : mark ∈ Ioo (min (time 0) (time (Fin.last len))) (max (time 0) (time (Fin.last len))))
    (hstep : ∀ idx : Fin len,
      mark ∉ Ioo (min (time idx.castSucc) (time idx.succ)) (max (time idx.castSucc) (time idx.succ))) :
    mark ∈ (Finset.Ioo 0 (Fin.last len)).image time := by
  have hex : ∃ idx, time idx = mark := by
    by_contra! hn
    have hh : ∀ idx, time idx < mark ↔ time 0 < mark := by
      intro idx
      induction idx using Fin.induction with
      | zero => rfl
      | succ idx ih =>
        rw [← ih]
        have hs := hstep idx
        have hf := hn idx.castSucc
        have hl := hn idx.succ
        grind
    specialize hh (Fin.last len)
    grind
  obtain ⟨idx, hi⟩ := hex
  refine Finset.mem_image.mpr ⟨idx, Finset.mem_Ioo.mpr ⟨?_, ?_⟩, hi⟩
  · apply lt_of_le_of_ne (Fin.zero_le idx)
    intro he
    rw [← he] at hi
    grind
  · apply lt_of_le_of_ne (Fin.le_last idx)
    intro he
    rw [he] at hi
    grind

namespace Tracer

variable (marks : Finset ℝ) (Coord : Type)

theorem height_le (piece : Piece marks) (time : ℝ) : height marks piece time ≤ floor marks time := by
  have hc : cut marks piece ⊆ marks := by
    rcases piece with _ | ⟨mark, _ | _⟩ <;> simp [cut]
  exact (Finset.sum_le_sum fun _ _ => le_max_right _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hc (fun _ _ _ => le_max_left _ _))

theorem height_left (mark : marks) : height marks (some (mark, false)) mark = floor marks mark := by
  unfold height floor cut
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro other _
  split <;> grind

theorem height_right (mark : marks) (time : ℝ) :
    height marks (some (mark, true)) time =
      time - mark + height marks (some (mark, false)) time := by
  have he : cut marks (some (mark, true)) = insert mark.val (cut marks (some (mark, false))) := by
    ext other
    simp only [cut, Finset.mem_filter, Finset.mem_insert]
    grind [mark.property]
  unfold height
  rw [he, Finset.sum_insert (by simp [cut])]

variable {Coord}

theorem rhs (time : ℝ) (idx : Coord) (piece : Piece marks) :
    ((block marks Coord).slice time).rhs (idx, piece) = height marks piece time := by
  unfold height
  rw [Finset.sum_sub_distrib (fun _ => time) (fun mark : ℝ => mark)]
  simp [Blocking.slice, block, sub_eq_add_neg]

theorem active_iff (pt : Timed Coord) (idx : Coord) (piece : Piece marks) :
    (idx, piece) ∈ (block marks Coord).system.active pt ↔ pt.2 idx = height marks piece pt.1 := by
  rw [← Blocking.active_slice]
  change pt.2 idx = _ ↔ _
  rw [rhs]

theorem no_straddle [Finite Coord] {viable : Set Coord → Prop} {limit : ℕ}
    (hv : ∀ usable, viable usable → limit < usable.ncard) (mark : marks)
    {first last : Timed Coord}
    (hseg : segment ℝ first last ⊆ (block marks Coord).admissible viable limit) :
    mark.val ∉ Ioo (min first.1 last.1) (max first.1 last.1) := by
  intro hm
  have hn : first.1 ≠ last.1 := by grind
  let proj := (LinearMap.fst ℝ ℝ (Vec Coord)).toAffineMap
  have hh : mark.val ∈ proj '' openSegment ℝ first last := by
    rw [image_openSegment]
    exact (openSegment_eq_Ioo' hn).symm ▸ hm
  obtain ⟨pt, hp, he⟩ := hh
  change pt.1 = mark.val at he
  have hf := hseg (left_mem_segment ℝ first last)
  have hl := hseg (right_mem_segment ℝ first last)
  have ha := hseg (openSegment_subset_segment _ _ _ hp)
  obtain ⟨⟨idx, piece⟩, hr⟩ := (block marks Coord).exists_tight hv ha
  have hle := ((block marks Coord).mem_slice pt).mpr ha.1 (idx, some (mark, false))
  rw [rhs, he, height_left] at hle
  have heq : pt.2 idx = floor marks mark := le_antisymm
    (((active_iff marks pt idx piece).mp hr).trans_le (he ▸ height_le marks piece mark.val)) hle
  have ht : ∀ side : Bool, first.2 idx = height marks (some (mark, side)) first.1 := by
    intro side
    apply (active_iff marks first idx _).mp
    have hmid : (idx, some (mark, side)) ∈ (block marks Coord).system.active pt := by
      rw [active_iff, he, heq]
      cases side <;> simp [height_right, height_left]
    rw [System.active_openSegment hf.1 hl.1 hp] at hmid
    exact hmid.1
  have eqn := height_right marks mark first.1
  rw [← ht true, ← ht false] at eqn
  have he' : first.1 = mark.val := by linarith
  grind

theorem crossing [Finite Coord] {viable : Set Coord → Prop} {limit : ℕ}
    (hv : ∀ usable, viable usable → limit < usable.ncard) {left right : ℝ} (hw : left < right) :
    CrossingBound ((block marks Coord).admissible viable limit) left right
      ((marks.filter (· ∈ Ioo left right)).card + 1) := by
  intro len pts hseg hspan
  let time := fun idx => (pts idx).1
  have hpos : 0 < len := by
    by_contra! hn
    have he : Fin.last len = 0 := Fin.ext (by simpa using Nat.eq_zero_of_le_zero hn)
    simp [Spans, he] at hspan
    linarith
  have hsub : marks.filter (· ∈ Ioo left right) ⊆ (Finset.Ioo 0 (Fin.last len)).image time := by
    intro mark hm
    obtain ⟨hm, hl, hr⟩ := Finset.mem_filter.mp hm
    exact hits_mark time ⟨hspan.1.trans_lt hl, hr.trans_le hspan.2⟩
      (fun idx => no_straddle marks hv ⟨mark, hm⟩ (hseg idx))
  have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
  simp only [Fin.card_Ioo, Fin.val_last, Fin.val_zero, Nat.sub_zero] at hc
  omega

end Tracer
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Programs
attribute [-instance] _root_.OAI.Geometry.Hirsch.Coloring.instFintypeElemRowGroup _root_.OAI.Geometry.Hirsch.Coloring.instFintypePick _root_.OAI.Geometry.Hirsch.Coloring.instNonemptyElemRowGroup _root_.OAI.Geometry.Hirsch.Forest.Word.instFinite _root_.OAI.Geometry.Hirsch.Forest.Word.instFintypeOfFinite _root_.OAI.Geometry.Hirsch.Layer.Bundles.instFintypeChain _root_.OAI.Geometry.Hirsch.Layer.instFintypePlayer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set Module

namespace OAI.Geometry.Hirsch

namespace Program

theorem subset_closure (prog : Program) (support : Set prog.Coord) : support ⊆ prog.closure support :=
  fun idx hi => mem_iUnion₂.mpr ⟨idx, hi, prog.self_mem idx⟩

variable {Index : Type} [Fintype Index] (seq : Index → Program)

theorem join_large {limit : ℕ} (idx : Index) (hl : (seq idx).Large limit) :
    (join seq).Large limit := by
  intro usable hv
  apply (hl _ (hv idx)).trans_le
  rw [← ncard_image_of_injective _ (sigma_mk_injective (β := fun i => (seq i).Coord) (i := idx))]
  exact ncard_le_ncard (image_preimage_subset _ _)

theorem join_closure (idx : Index) (support : Set (seq idx).Coord) :
    (join seq).closure (@Sigma.mk _ (fun i => (seq i).Coord) idx '' support) =
      @Sigma.mk _ (fun i => (seq i).Coord) idx '' (seq idx).closure support := by
  ext coord
  simp only [closure, mem_iUnion, mem_image]
  constructor
  · rintro ⟨_, ⟨src, hs, rfl⟩, anc, ha, rfl⟩
    exact ⟨anc, ⟨src, hs, ha⟩, rfl⟩
  · rintro ⟨anc, ⟨src, hs, ha⟩, rfl⟩
    exact ⟨_, ⟨src, hs, rfl⟩, anc, ha, rfl⟩

end Program

namespace Package

variable {Index : Type} [Fintype Index] (seq : Index → Package)

theorem join_size : (join seq).size = ∑ idx, (seq idx).size := Fintype.card_sigma
theorem join_rows : (join seq).rows = ∑ idx, (seq idx).rows := Fintype.card_sigma

theorem join_span (idx : Index) (row : (seq idx).Row) :
    (join seq).span ⟨idx, row⟩ = (seq idx).span row := by
  unfold span join
  dsimp only
  rw [support_combined, Program.join_closure, ncard_image_of_injective _ sigma_mk_injective]

end Package
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Overlay
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

namespace Placement

variable {Index Coord Row : Type} (place : Placement Index)

theorem dominated {idx : Index} {time : ℝ} (ht : time ∉ place.influence idx) :
    ∃ side, place.tangent (place.center idx) time + 1 ≤ place.tangent (place.gap idx side) time := by
  change ¬ |place.axis time - place.center idx| < 1 at ht
  rcases le_abs.mp (le_of_not_gt ht) with hh | hh
  · exact ⟨true, by simp only [tangent, gap, ↓reduceIte] <;> linarith⟩
  · exact ⟨false, by simp only [tangent, gap, Bool.false_eq_true, ↓reduceIte] <;> linarith⟩

variable (block : Blocking Coord Row)

variable [Nonempty Index]

theorem unit (hu : block.UnitWeights) (bound : ℝ) : (place.overlay block bound).UnitWeights := by
  rintro (pair | triple)
  · exact hu _
  · rfl

variable {bound cap : ℝ} {pt : Timed Coord} {idx : Index}

theorem copy_influence (hu : block.UnitWeights) (hb : 0 < bound) (hm : place.Bounded block cap bound)
    (ht : |pt.1| ≤ cap) (hp : pt ∈ (place.overlay block bound).system.body) {row : Row}
    (ha : Sum.inl (idx, row) ∈ (place.overlay block bound).system.active pt) :
    pt.1 ∈ place.influence idx := by
  by_contra hn
  obtain ⟨side, hs⟩ := place.dominated hn
  have hh := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 8 * bound)
  have hl : ∀ coord, 8 * bound * place.tangent (place.gap idx side) pt.1 ≤ pt.2 coord := by
    intro coord
    have hv := ((place.overlay block bound).feasible _).mp hp (.inr (idx, side, coord))
    rwa [blank_slack, sub_nonneg] at hv
  have he := ((place.overlay block bound).tight _ _).mp ha
  simp only [Blocking.slack, overlay, affine] at he
  change block.coeff row pt.2 - (place.raw block idx row pt.1 +
    8 * bound * place.tangent (place.center idx) pt.1) = 0 at he
  linarith [hu.lower row hl, (abs_le.mp (hm idx row _ ht)).2]

end Placement
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Clock
attribute [-instance] _root_.OAI.Geometry.Hirsch.Layer.instNonemptyPlayer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

variable {Coord Row : Type}

theorem tune [Finite Row] {block : Blocking Coord Row} (hu : block.UnitWeights) (cap : ℝ) :
    ∃ eps > 0, ∀ rho : ℝ, 0 < rho → rho ≤ eps → Tuned block cap rho := by
  obtain ⟨bound, hb⟩ := Finite.bddAbove_range
    (fun row => |block.slope row| * (1 + |cap|) + |block.offset row|)
  let val := max 1 bound
  have hv : 0 < val := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hh : ∀ row, |block.slope row| * (1 + |cap|) + |block.offset row| ≤ val :=
    fun row => (hb (mem_range_self row)).trans (le_max_right _ _)
  refine ⟨(1/32) / val, by positivity, fun rho hp hle => ⟨hu, hp, ?_, ?_⟩⟩
  · intro row
    have ht : |block.slope row| ≤ val := by
      nlinarith [hh row, abs_nonneg (block.offset row), abs_nonneg (block.slope row), abs_nonneg cap]
    rw [abs_mul, abs_of_pos hp]
    linarith [mul_le_mul_of_nonneg_left ht hp.le, (le_div_iff₀ hv).mp hle]
  · intro row time ht
    have hr : |(block.slice time).rhs row| ≤ val := calc
      _ ≤ |block.slope row * time| + |block.offset row| := abs_add_le _ _
      _ ≤ |block.slope row| * (1 + |cap|) + |block.offset row| := by
        rw [abs_mul]
        gcongr
        linarith [le_abs_self cap]
      _ ≤ _ := hh row
    rw [abs_mul, abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left hr hp.le).trans ((le_div_iff₀ hv).mp hle)

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Completion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.System

variable {Space Row : Type} [AddCommGroup Space] [Module ℝ Space] [Finite Row]
  {sys : System Space Row} {pt dir : Space}

theorem deletion (used : Set Row) (hu : sys.used ⊆ used) (hne : sys.body.Nonempty)
    (hp : ∀ row ∈ used, sys.rhs row ≤ sys.normal row pt) : pt ∈ sys.body := by
  by_contra hn
  simp only [body, mem_ofPred_eq, not_forall, not_le] at hn
  obtain ⟨bad, hb⟩ := hn
  obtain ⟨base, hf⟩ := hne
  have hh : sys.normal bad (pt - base) < 0 := by rw [map_sub]; linarith [hf bad]
  obtain ⟨scale, _, hm, pivot, ht, hl⟩ := first_contact hf ⟨bad, hh⟩
  have hs : scale < 1 := by
    have he := hm bad
    rw [map_add, map_smul, smul_eq_mul, map_sub] at he
    nlinarith [hf bad]
  have he := hp pivot (hu ⟨_, hm, ht⟩)
  change sys.normal pivot _ = _ at ht
  rw [map_add, map_smul, smul_eq_mul] at ht
  have hlt := mul_lt_mul_of_neg_right hs hl
  rw [map_sub] at ht hlt
  linarith

end OAI.Geometry.Hirsch.System
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Nesting
attribute [-instance] _root_.OAI.Geometry.Hirsch.Coloring.instFintypeElemRowGroup _root_.OAI.Geometry.Hirsch.Coloring.instFintypePick _root_.OAI.Geometry.Hirsch.Coloring.instNonemptyElemRowGroup _root_.OAI.Geometry.Hirsch.Forest.Word.instFintypeOfFinite _root_.OAI.Geometry.Hirsch.Layer.Bundles.instFintypeChain _root_.OAI.Geometry.Hirsch.Layer.instFintypePlayer
attribute [-simp] _root_.OAI.Geometry.Hirsch.Coloring.vary_all
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

variable {Coord Inner : Type} [Fintype Coord] [Fintype Inner]
  {region : Set (Timed Coord)} {inner : Set (Timed Inner)} {lo hi : ℝ} {cost : ℕ}

omit [Fintype Coord] in
theorem CrossingBound.mono {small : ℕ} (hc : CrossingBound region lo hi cost) (hs : small ≤ cost) :
    CrossingBound region lo hi small := fun len pts hp hh => hs.trans (hc len pts hp hh)

omit [Fintype Coord] in
theorem CrossingBound.subset {sub : Set (Timed Coord)} (hc : CrossingBound region lo hi cost)
    (hs : sub ⊆ region) : CrossingBound sub lo hi cost :=
  fun len pts hp => hc len pts (fun idx => (hp idx).trans hs)

namespace Projection

variable (proj : Projection region inner)

omit [Fintype Coord] [Fintype Inner] in
include proj in
theorem bound (hc : CrossingBound inner lo hi cost) : CrossingBound region lo hi cost := by
  intro len pts hp hs
  apply hc len (proj.lin ∘ pts)
  · intro idx
    change segment ℝ (proj.lin.toAffineMap _) (proj.lin.toAffineMap _) ⊆ _
    rw [← image_segment]
    exact (image_mono (hp idx)).trans proj.maps.image_subset
  · simpa only [Function.comp_apply, proj.preserves] using hs

end Projection

theorem Package.Fits.mono {pkg bank size rows span size' rows' span'}
    (hf : Package.Fits pkg bank size rows span) (hs : size ≤ size') (hr : rows ≤ rows')
    (ht : span ≤ span') : pkg.Fits bank size' rows' span' :=
  ⟨hf.1, hf.2.1.trans hs, hf.2.2.1.trans hr, fun row => (hf.2.2.2 row).trans ht⟩

theorem Package.join_fits {Index : Type} [Fintype Index] {seq : Index → Package}
    {bank size rows span} (hf : ∀ idx, (seq idx).Fits bank size rows span) :
    (Package.join seq).Fits bank (Fintype.card Index * size) (Fintype.card Index * rows) span := by
  refine ⟨bank.join _ (fun idx => (hf idx).1), ?_, ?_, ?_⟩
  · rw [join_size]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun idx _ => (hf idx).2.1)
  · rw [join_rows]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun idx _ => (hf idx).2.2.1)
  · rintro ⟨idx, row⟩
    rw [join_span]
    exact (hf idx).2.2.2 row

variable {count buckets windows : ℕ}

theorem nestCost_lower (windows cost mult depth : ℕ) (hw : 1 ≤ windows) :
    min (windows * cost) (mult * windows ^ depth) ≤ nestCost windows cost mult depth := by
  induction depth with
  | zero => simp [nestCost]
  | succ depth ih =>
    rw [nestCost, mul_min, pow_succ']
    refine le_min (min_le_left _ _) (le_trans ?_ (Nat.mul_le_mul_left windows ih))
    rw [mul_min, mul_left_comm windows mult]
    exact min_le_min (Nat.le_mul_of_pos_left _ hw) le_rfl

theorem nest {bank : Bank} {size rows span limit mult : ℕ} (hb : 0 < buckets)
    (terminal : ∀ episodes : Episodes count, ∃ pkg : Package,
      pkg.Fits bank size rows span ∧ pkg.Hard limit episodes mult)
    (drive : ∀ episodes : Episodes count, ∃ pkg : Package,
      pkg.Fits bank size rows span ∧ Nonempty (Drivers (pkg.region limit) episodes buckets windows cost))
    (depth : ℕ) (episodes : Episodes count) :
    ∃ pkg : Package, pkg.Fits bank ((2*buckets+1)^depth * size) ((2*buckets+1)^depth * rows) span ∧
      pkg.Hard limit episodes (nestCost windows cost mult depth) := by
  classical
  induction depth generalizing episodes with
  | zero => simpa [nestCost] using terminal episodes
  | succ depth ih =>
    obtain ⟨root, hf, ⟨dr⟩⟩ := drive episodes
    choose child hfit hhard using fun letter => ih (childEpisodes dr letter)
    let seq : Option (Fin buckets × Bool) → Package := fun opt => opt.elim root child
    have hall : ∀ idx, (seq idx).Fits bank ((2*buckets+1)^depth * size)
        ((2*buckets+1)^depth * rows) span := by
      rintro (_ | letter)
      · exact hf.mono (Nat.le_mul_of_pos_left _ (by positivity))
          (Nat.le_mul_of_pos_left _ (by positivity)) le_rfl
      · exact hfit letter
    let letter : Fin buckets × Bool := (⟨0, hb⟩, false)
    refine ⟨Package.join seq, ?_, Program.join_large _ (some letter) (hhard letter).1, ?_⟩
    · simpa [pow_succ', mul_assoc, Nat.mul_comm buckets 2] using Package.join_fits hall
    intro idx
    let lift := (Package.projection seq limit none).driver (dr idx)
    refine lift.crossing (episodes.width idx) (fun bucket side => ?_)
    exact (Package.projection seq limit (some (bucket, side))).bound ((hhard (bucket, side)).2 idx)

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Iteration
attribute [-instance] _root_.OAI.Geometry.Hirsch.Coloring.instFintypeElemRowGroup _root_.OAI.Geometry.Hirsch.Coloring.instFintypePick _root_.OAI.Geometry.Hirsch.Coloring.instNonemptyElemRowGroup _root_.OAI.Geometry.Hirsch.Forest.Word.instFinite _root_.OAI.Geometry.Hirsch.Forest.Word.instFintypeOfFinite _root_.OAI.Geometry.Hirsch.Layer.Bundles.instFintypeChain _root_.OAI.Geometry.Hirsch.Layer.instFintypePlayer
attribute [-simp] _root_.OAI.Geometry.Hirsch.Coloring.vary_all _root_.OAI.Geometry.Hirsch.Tuned.line_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

theorem Episodes.marks {count : ℕ} (episodes : Episodes count) (mult : ℕ) :
    ∃ marks : Finset ℝ, marks.card ≤ count * mult ∧
      ∀ idx, mult ≤ (marks.filter (· ∈ Ioo (episodes.left idx) (episodes.right idx))).card := by
  choose part hsub hcard using fun idx => (Ioo_infinite (episodes.width idx)).exists_subset_card_eq mult
  refine ⟨Finset.univ.biUnion part, Finset.card_biUnion_le.trans ?_, fun idx => ?_⟩
  · simp [hcard]
  · rw [← hcard idx]
    apply Finset.card_le_card
    intro mark hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _, hm⟩, hsub idx hm⟩

theorem Tracer.support (marks : Finset ℝ) (Coord : Type) (row : Coord × Piece marks) :
    (block marks Coord).support row = {row.1} := by
  classical
  ext idx
  simp [Blocking.support, block, Pi.single_apply, eq_comm]

theorem Bank.Tracer.terminal {bank : Bank} {limit size span count : ℕ}
    (ht : bank.Tracer limit size span) (episodes : Episodes count) (mult : ℕ) :
    ∃ pkg : Package, pkg.Fits bank size (size * (2 * (count * mult) + 1)) span ∧
      pkg.Hard limit episodes mult := by
  obtain ⟨prog, ha, hl, hs, hspan⟩ := ht
  obtain ⟨marks, hm, hh⟩ := episodes.marks mult
  let pkg : Package := ⟨prog, _, OAI.Geometry.Hirsch.Tracer.block marks prog.Coord⟩
  refine ⟨pkg, ⟨ha, hs, ?_, ?_⟩, hl, fun idx => ?_⟩
  · change Fintype.card (prog.Coord × OAI.Geometry.Hirsch.Tracer.Piece marks) ≤ _
    simp only [OAI.Geometry.Hirsch.Tracer.Piece, Fintype.card_prod, Fintype.card_bool, Fintype.card_option,
      Fintype.card_coe]
    exact Nat.mul_le_mul hs (by omega)
  · intro row
    change (prog.closure ((OAI.Geometry.Hirsch.Tracer.block marks prog.Coord).support row)).ncard ≤ span
    rw [OAI.Geometry.Hirsch.Tracer.support]
    simpa [Program.closure] using hspan row.1
  · exact (OAI.Geometry.Hirsch.Tracer.crossing marks hl (episodes.width idx)).mono (Nat.add_le_add_right (hh idx) 1)

theorem Package.Hard.mono {pkg : Package} {limit count cost small : ℕ} {episodes : Episodes count}
    (hh : pkg.Hard limit episodes cost) (hle : small ≤ cost) : pkg.Hard limit episodes small :=
  ⟨hh.1, fun idx => (hh.2 idx).mono (Nat.add_le_add_right hle 1)⟩

theorem Bank.amplify {bank client : Bank}
    {limit count size rows span outSize outRows outSpan cost mult buckets windows depth : ℕ}
    (hb : 0 < buckets) (hw : 4 ≤ windows) (hc : 2 ≤ count * cost)
    (hdepth : count * cost ≤ mult * windows ^ depth)
    (ht : bank.Hard limit count outSize outRows outSpan mult)
    (hf : bank.Hard limit count size rows span cost) (hr : client.Hard limit count size rows span cost)
    (drive : bank.Drives client count limit buckets windows size rows span outSize outRows outSpan) :
    bank.Hard limit count ((2*buckets+1)^depth * outSize) ((2*buckets+1)^depth * outRows)
      outSpan (count * cost) := by
  intro episodes
  obtain ⟨clock, hclock, hcl, hcc⟩ := hf episodes
  obtain ⟨resource, hres, hrl, hrc⟩ := hr episodes
  let inner := count * cost / 2
  have hsmall : 2 * inner + 1 ≤ count * cost + 1 := by omega
  have hdr := drive clock resource hclock hres hcl hrl inner
    ((episodes_crossing episodes hcc).mono hsmall) ((episodes_crossing episodes hrc).mono hsmall)
  obtain ⟨pkg, hp, hh⟩ := nest hb ht hdr depth episodes
  refine ⟨pkg, hp, hh.mono ((le_min ?_ hdepth).trans (nestCost_lower _ _ _ _ (by omega)))⟩
  exact le_trans (by omega : count * cost ≤ 4 * inner) (Nat.mul_le_mul_right _ hw)

theorem Bank.Hard.mono {bank : Bank} {limit count size rows span cost size' rows' span' : ℕ}
    (hh : bank.Hard limit count size rows span cost) (hs : size ≤ size') (hr : rows ≤ rows')
    (ht : span ≤ span') : bank.Hard limit count size' rows' span' cost := by
  intro episodes
  obtain ⟨pkg, hf, hp⟩ := hh episodes
  exact ⟨pkg, hf.mono hs hr ht, hp⟩

theorem Bank.Hard.seed {bank : Bank} {degree scale mult size rows span : ℕ} {eta gamma : ℝ}
    (hdeg : 1 ≤ degree) (hs : (size + 1 : ℕ) ≤ (scale : ℝ) ^ eta)
    (hr : (rows + 3 : ℕ) ≤ mult * (scale : ℝ) ^ (1 + eta))
    (hh : bank.Hard (⌊(scale : ℝ) ^ gamma⌋₊ + 1) scale size rows span (mult * scale ^ (degree - 1)))
    (episodes : Episodes scale) : CrossingSeed degree scale mult eta gamma episodes := by
  obtain ⟨pkg, hf, _, hp⟩ := hh episodes
  have ht := pkg.block.thin_admissible (limit := ⌊(scale : ℝ) ^ gamma⌋₊ + 1) pkg.prog.allViable
  refine ⟨_, _, pkg.prog.finite, pkg.finiteRow, pkg.block,
    (Nat.cast_le.mpr (Nat.add_le_add_right hf.2.1 1)).trans hs,
    (Nat.cast_le.mpr (Nat.add_le_add_right hf.2.2.1 3)).trans hr,
    ((episodes_crossing episodes hp).subset ht).mono ?_, fun idx => (hp idx).subset ht⟩
  rw [mul_left_comm scale mult, ← pow_succ', Nat.sub_add_cancel hdeg]
  omega

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Budgets
attribute [-instance] _root_.OAI.Geometry.Hirsch.Coloring.instFintypeElemRowGroup _root_.OAI.Geometry.Hirsch.Coloring.instFintypePick _root_.OAI.Geometry.Hirsch.Coloring.instNonemptyElemRowGroup
attribute [-simp] _root_.OAI.Geometry.Hirsch.Coloring.vary_all
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Filter

namespace OAI.Geometry.Hirsch

theorem exponent_pos (depth stage : ℕ) : 0 < exponent depth stage := by
  unfold exponent
  positivity

theorem exponent_mono (depth : ℕ) : Monotone (exponent depth) := by
  intro first last hh
  unfold exponent
  gcongr
  omega

theorem volume_mono {root : ℕ} (hr : 0 < root) (depth : ℕ) : Monotone (volume root depth) :=
  fun _ _ hh => Nat.pow_le_pow_right hr (exponent_mono depth hh)

theorem volume_succ (root depth stage : ℕ) :
    volume root depth (stage + 1) = volume root depth stage ^ (4 * (depth + 1)) := by
  unfold volume exponent
  rw [pow_succ, ← mul_assoc, pow_mul]

theorem Supply.iterate {degree scale depth root mult : ℕ} (supply : Supply degree scale depth root)
    (hr : 4 ≤ root) (hs : 2 ≤ scale) (hm : 1 ≤ mult)
    (hd : scale ^ degree ≤ volume root depth degree ^ depth) :
    ∀ stage idx, stage + idx ≤ degree →
      (supply.bank idx).Hard root scale (volume root depth stage)
        (rowBudget (volume root depth degree) mult scale stage) (supply.span stage)
        (mult * scale ^ stage) := by
  let size := volume root depth
  let windows := size degree
  let rows := rowBudget windows mult scale
  have mono : Monotone size := volume_mono (by omega) depth
  have hsize : ∀ stage, 4 ≤ size stage := fun stage =>
    hr.trans (Nat.le_self_pow (exponent_pos depth stage).ne' root)
  have hw : 4 ≤ windows := hsize degree
  have hbase : size 0 * (2 * (scale * mult) + 1) ≤ rows 0 := by
    have hl : 2 * (scale * mult) + 1 ≤ windows * (mult * scale) := by
      have hh := Nat.mul_le_mul_right (mult * scale) hw
      have hp : 0 < mult * scale := by positivity
      rw [mul_comm scale mult]
      omega
    calc
      _ ≤ windows * (windows * (mult * scale)) := Nat.mul_le_mul (mono (Nat.zero_le _)) hl
      _ = windows ^ 2 * (mult * scale) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 33))
  have hrows : Monotone rows := by
    intro first last hle
    unfold rows rowBudget
    gcongr
    omega
  have hmin : ∀ stage, scale ≤ rows stage := by
    intro stage
    exact (Nat.le_mul_of_pos_left scale hm).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have ht : ∀ idx ≤ degree, (supply.bank idx).Hard root scale (size 0) (rows 0) (supply.span 0) mult := by
    intro idx hi ep
    obtain ⟨pkg, hf, hh⟩ := (supply.tracer idx hi).terminal ep mult
    exact ⟨pkg, hf.mono le_rfl hbase le_rfl, hh⟩
  intro stage
  induction stage with
  | zero => simpa [size, windows, rows] using ht
  | succ stage ih =>
    intro idx hi
    let vol := size stage
    let tree := (2 * vol ^ 2 + 1) ^ depth
    have hv : 4 ≤ vol := hsize stage
    have htree : tree * vol ^ 4 ≤ size (stage + 1) := by
      change _ ≤ volume root depth (stage + 1)
      rw [volume_succ, mul_add, mul_one, pow_add, pow_mul]
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_left
      have hp : 4 ≤ vol ^ 2 := hv.trans (Nat.le_self_pow (by decide) _)
      change 2 * vol ^ 2 + 1 ≤ vol ^ 4
      nlinarith
    have htw : tree ≤ windows := (Nat.le_mul_of_pos_right tree (by positivity)).trans
      (htree.trans (mono (by omega)))
    have hrow : tree * (windows ^ 32 * rows stage) ≤ rows (stage + 1) := calc
      _ ≤ windows * (windows ^ 32 * rows stage) := Nat.mul_le_mul_right _ htw
      _ = _ := by
        unfold rows rowBudget
        rw [show 33 * (stage + 1 + 1) = 33 + 33 * (stage + 1) by omega, pow_add]
        rw [show windows ^ 33 = windows * windows ^ 32 from pow_succ' _ _]
        simp only [mul_assoc]
    have hter := (ht idx (by omega)).mono
      ((mono (Nat.zero_le stage)).trans (Nat.le_self_pow (by decide : 4 ≠ 0) vol))
      ((hrows (Nat.zero_le stage)).trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < windows ^ 32)))
      (supply.monotone (Nat.zero_le (stage + 1)))
    have hcost : scale * (mult * scale ^ stage) = mult * scale ^ (stage + 1) := by
      rw [pow_succ', mul_left_comm]
    have hl : 2 ≤ scale * (mult * scale ^ stage) :=
      hs.trans (Nat.le_mul_of_pos_right _ (by positivity))
    have hu : scale * (mult * scale ^ stage) ≤ mult * windows ^ depth := by
      rw [hcost]
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by omega) (by omega)).trans hd)
    have hh := Bank.amplify (by positivity : 0 < vol ^ 2) hw hl hu hter
      (ih idx (by omega)) (ih (idx + 1) (by omega)) (supply.drive stage idx (by omega) _ (hmin stage))
    rw [hcost] at hh
    exact hh.mono htree hrow le_rfl

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Scales
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Filter

namespace OAI.Geometry.Hirsch

theorem Supply.seed {degree scale depth mult : ℕ} {gamma eta : ℝ}
    (supply : Supply degree scale depth (⌊(scale : ℝ)^gamma⌋₊ + 1))
    (hd : 2 ≤ degree) (hs : 2 ≤ scale) (hm : 1 ≤ mult) (hbig : 4 ≤ (scale : ℝ)^gamma)
    (hdepth : degree ≤ gamma * exponent depth degree * depth)
    (hbudget : 2 * gamma * exponent depth degree * (33 * degree + 1 : ℕ) ≤ eta)
    (episodes : Episodes scale) : CrossingSeed degree scale mult eta gamma episodes := by
  let root := ⌊(scale : ℝ)^gamma⌋₊ + 1
  let windows := volume root depth degree
  have hs' : (1 : ℝ) ≤ scale := by exact_mod_cast (show 1 ≤ scale by omega)
  have hp : (0 : ℝ) < scale := by positivity
  have hl : (scale : ℝ)^gamma ≤ root := by simpa [root] using (Nat.lt_floor_add_one ((scale : ℝ)^gamma)).le
  have hr : 4 ≤ root := by exact_mod_cast hbig.trans hl
  have hw : 4 ≤ windows := hr.trans (Nat.le_self_pow (exponent_pos depth degree).ne' root)
  have hu : (root : ℝ) ≤ (scale : ℝ)^(2 * gamma) := by
    have he := Nat.floor_le (show 0 ≤ (scale : ℝ)^gamma by positivity)
    rw [two_mul, Real.rpow_add hp]
    simp only [root, Nat.cast_add, Nat.cast_one]
    nlinarith
  have heq : ∀ (exp : ℝ) (power : ℕ),
      (scale : ℝ)^(exp * exponent depth degree * power) =
        (((scale : ℝ)^exp)^(exponent depth degree))^power := by
    intro exp power
    rw [Real.rpow_mul hp.le, Real.rpow_mul hp.le, Real.rpow_natCast, Real.rpow_natCast]
  have hdeep : scale ^ degree ≤ windows ^ depth := by
    have hh := Real.rpow_le_rpow_of_exponent_le hs' hdepth
    rw [Real.rpow_natCast, heq] at hh
    apply (Nat.cast_le (α := ℝ)).mp
    simp only [windows, volume, Nat.cast_pow]
    exact hh.trans (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hl _) _)
  let overhead := windows ^ (33 * degree + 1)
  have hov : (overhead : ℝ) ≤ (scale : ℝ)^eta := by
    have hh := Real.rpow_le_rpow_of_exponent_le hs' hbudget
    rw [heq] at hh
    simp only [overhead, windows, volume, Nat.cast_pow]
    exact (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hu _) _).trans hh
  have hsize : volume root depth (degree - 1) + 1 ≤ overhead := by
    have hv : volume root depth (degree - 1) ≤ windows := volume_mono (by omega) _ (by omega)
    have hw' : windows ^ 2 ≤ overhead := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  let rows := rowBudget windows mult scale (degree - 1)
  have hrow : rows + 3 ≤ overhead * (mult * scale) := by
    have hh : 0 < rows := by unfold rows rowBudget; positivity
    have he : overhead * (mult * scale) = windows * rows := by
      unfold overhead rows rowBudget
      rw [Nat.sub_add_cancel (by omega : 1 ≤ degree), pow_succ', mul_assoc]
    rw [he]
    nlinarith
  have hr' : (rows + 3 : ℕ) ≤ mult * (scale : ℝ) ^ (1 + eta) := by
    rw [Real.rpow_add hp, Real.rpow_one]
    calc
      _ ≤ ((overhead * (mult * scale) : ℕ) : ℝ) := Nat.cast_le.mpr hrow
      _ = mult * ((scale : ℝ) * overhead) := by push_cast <;> ring
      _ ≤ _ := by gcongr
  exact (supply.iterate hr hs hm hdeep (degree - 1) 0 (by omega)).seed (by omega)
    ((Nat.cast_le.mpr hsize).trans hov) hr' episodes

theorem finiteScale_of_supplies (supply : Supplies) : FiniteScale := by
  intro degree hd eta he _
  obtain ⟨den, hden⟩ := exists_nat_gt (2 * (33 * degree + 1 : ℕ) / eta)
  have hpos : (0 : ℝ) < den := lt_of_le_of_lt (by positivity) hden
  let depth := degree * den
  let gamma := 1 / ((den : ℝ) * exponent depth degree)
  have hx : (0 : ℝ) < exponent depth degree := by exact_mod_cast exponent_pos depth degree
  have hg : 0 < gamma := by unfold gamma; positivity
  have hh : gamma * exponent depth degree = 1 / (den : ℝ) := by
    unfold gamma
    field_simp
  have hdeep : (degree : ℝ) ≤ gamma * exponent depth degree * depth := by
    rw [hh, show (depth : ℝ) = degree * den by simp [depth]]
    field_simp
    exact le_rfl
  have hbudget : 2 * gamma * exponent depth degree * (33 * degree + 1 : ℕ) ≤ eta := by
    rw [mul_assoc 2 gamma, hh]
    have := (div_lt_iff₀ he).mp hden
    apply le_of_lt
    rw [show 2 * (1 / (den : ℝ)) * (33 * degree + 1 : ℕ) = 2 * (33 * degree + 1 : ℕ) / den by ring]
    exact (div_lt_iff₀ hpos).mpr (by linarith)
  obtain ⟨base, hb, hs⟩ := supply degree depth gamma hg
  have ht : Tendsto (fun height : ℕ => base ^ height) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by omega)
  refine ⟨base, hb, gamma, hg, ?_⟩
  filter_upwards [hs, ht.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_power hg 4)] with height hsup hscale hbig mult hm episodes
  exact hsup.some.seed hd hscale hm hbig hdeep hbudget episodes

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_RedSlacks
attribute [-instance] _root_.OAI.Geometry.Hirsch.Forest.Word.instFintypeOfFinite _root_.OAI.Geometry.Hirsch.Layer.Bundles.instFintypeChain _root_.OAI.Geometry.Hirsch.Layer.instFintypePlayer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

namespace Coloring

variable {pkg : Package} {client : Program} {buckets : ℕ}
  (paint : Coloring pkg client buckets) (bucket : Fin buckets)

theorem card_pick (coords : Set client.Coord) {bound : ℕ}
    (hb : ∀ idx, (paint.group bucket idx).ncard ≤ bound) :
    Fintype.card (paint.Pick bucket coords) ≤ bound ^ coords.ncard := by
  classical
  unfold Pick
  rw [Fintype.card_pi]
  simpa only [fintypeCard_eq_ncard, Finset.prod_const, Finset.card_univ] using
    Finset.prod_le_prod' (s := Finset.univ) (fun idx : coords => fun _ => hb idx)

end Coloring
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Windows
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

namespace Windows

variable {count : ℕ} (hc : 0 < count)

theorem disjoint {kind other : Kind} {idx pos : Fin count} {time : ℝ}
    (hf : time ∈ (place hc kind).influence idx) (hl : time ∈ (place hc other).influence pos) :
    (kind, idx) = (other, pos) := by
  by_contra hn
  have he := separated hn
  change |32 * (count : ℝ) * (time - 1/4) - center kind idx| < 1 at hf
  change |32 * (count : ℝ) * (time - 1/4) - center other pos| < 1 at hl
  rw [abs_lt] at hf hl
  rcases le_abs.mp he <;> linarith

end Windows
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Straightening
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

namespace Overlay

variable {pkg : Package} {count : ℕ} {kind : Kind} {cap : ℝ}

variable (over : Overlay pkg count kind cap)

theorem unit : over.block.UnitWeights := by
  let : Nonempty (Fin count) := Fin.pos_iff_nonempty.mp over.countPos
  exact Placement.unit _ _ pkg.block.unit_normalize _

theorem influence {pt : Timed pkg.prog.Coord} (ht : |pt.1| ≤ cap)
    (hp : pt ∈ over.block.system.body) {idx row} (ha : Sum.inl (idx, row) ∈ over.block.system.active pt) :
    pt.1 ∈ (Windows.place over.countPos kind).influence idx := by
  let : Nonempty (Fin count) := Fin.pos_iff_nonempty.mp over.countPos
  exact Placement.copy_influence _ _ pkg.block.unit_normalize over.positive over.bounded ht hp ha

end Overlay
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Floors
attribute [-instance] _root_.OAI.Geometry.Hirsch.Forest.Word.instFinite _root_.OAI.Geometry.Hirsch.Forest.Word.instFintypeOfFinite _root_.OAI.Geometry.Hirsch.Layer.Bundles.instFintypeChain _root_.OAI.Geometry.Hirsch.Layer.instFintypePlayer _root_.OAI.Geometry.Hirsch.Layer.instNonemptyPlayer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

namespace Episodes

variable {count : ℕ} (ep : Episodes count)

theorem gap_scale : ∃ scale > 0, ∀ first last, first < last →
    2 ≤ scale * (ep.left last - ep.right first) := by
  obtain ⟨val, hv⟩ := Finite.bddAbove_range
    (fun pair : Fin count × Fin count => 2 / (ep.left pair.2 - ep.right pair.1))
  exact ⟨max 1 val, zero_lt_one.trans_le (le_max_left ..), fun first last hh =>
    (div_le_iff₀ (sub_pos.mpr (ep.ordered hh))).mp
      ((hv (mem_range_self (first, last))).trans (le_max_right ..))⟩

end Episodes

variable {count buckets : ℕ} [NeZero count]

namespace Floors

variable {ep : Episodes count} {phase : Fin count → Fin buckets → Phases}

omit [NeZero count] in
theorem exists_floors (ep : Episodes count) (phase : Fin count → Fin buckets → Phases) :
    Nonempty (Floors ep phase) := by
  obtain ⟨scale, hs, hg⟩ := ep.gap_scale
  obtain ⟨val, hv⟩ := Finite.bddAbove_range (fun pair : Fin count × Fin buckets =>
    (phase pair.1 pair.2).ramp false 1)
  refine ⟨⟨scale, hs, hg, max 1 val, zero_lt_one.trans_le (le_max_left ..), ?_⟩⟩
  intro idx bucket side time ht
  apply le_trans _ ((hv (mem_range_self (idx, bucket))).trans (le_max_right ..))
  have hh := div_le_div_of_nonneg_right (sub_le_sub_right ht.2 (phase idx bucket).earlyEnd)
    (sub_nonneg.mpr (phase idx bucket).ordered.le)
  cases side <;> simp [Phases.ramp] <;> linarith

variable (floors : Floors ep phase)

theorem upper : ∃ cap ≥ 1, ∀ bucket side time, time ∈ Icc (0 : ℝ) 1 → floors.value bucket side time ≤ cap := by
  have hh : ∀ pair : Fin buckets × Bool, ∃ val, ∀ time ∈ Icc (0 : ℝ) 1,
      floors.value pair.1 pair.2 time ≤ val := by
    intro pair
    have hc : Continuous (floors.value pair.1 pair.2) := by
      apply continuous_peak
      intro pos
      have he := funext (floors.affine pair.1 pair.2 pos)
      rw [← he]
      fun_prop
    obtain ⟨val, hv⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hc).bddAbove
    exact ⟨val, fun _ ht => hv (mem_image_of_mem _ ht)⟩
  choose val hv using hh
  obtain ⟨cap, hb⟩ := Finite.bddAbove_range val
  exact ⟨max 1 cap, le_max_left .., fun bucket side time ht =>
    ((hv (bucket, side) time ht).trans (hb (mem_range_self _))).trans (le_max_right ..)⟩

end Floors
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Assembly
attribute [-instance] _root_.OAI.Geometry.Hirsch.Forest.Word.instFinite _root_.OAI.Geometry.Hirsch.Forest.Word.instFintypeOfFinite _root_.OAI.Geometry.Hirsch.Layer.Bundles.instFintypeChain _root_.OAI.Geometry.Hirsch.Layer.instFintypePlayer
attribute [-simp] _root_.OAI.Geometry.Hirsch.Coloring.vary_all
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

namespace Assembly

variable {clock res : Package} {count buckets labels windows : ℕ} [NeZero count]
  {ep : Episodes count} {sch : Schedule res.prog ep buckets labels}

theorem exists_assembly (clock res : Package) (sch : Schedule res.prog ep buckets labels)
    (hw : 0 < windows) : Nonempty (Assembly clock res sch windows) := by
  obtain ⟨floors⟩ := Floors.exists_floors ep sch.phase
  obtain ⟨cap, hc, hb⟩ := floors.upper
  let upper := fun side => Overlay.make clock hw (some side) cap
  let lower := Overlay.make res hw none cap
  choose eps he ht using fun side => tune (upper side).unit cap
  obtain ⟨delta, hd, hl⟩ := tune lower.unit cap
  let rho := min delta (min (eps false) (eps true))
  have hp : 0 < rho := lt_min hd (lt_min (he _) (he _))
  exact ⟨⟨floors, cap, hc, hb, upper, lower, rho, fun side => ht side _ hp (by
    cases side <;> simp [rho]), hl _ hp (min_le_left ..)⟩⟩

end Assembly
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Pruning
attribute [-instance] _root_.OAI.Geometry.Hirsch.Forest.Word.instFinite _root_.OAI.Geometry.Hirsch.Forest.Word.instFintypeOfFinite _root_.OAI.Geometry.Hirsch.Layer.Bundles.instFintypeChain _root_.OAI.Geometry.Hirsch.Layer.instFintypePlayer _root_.OAI.Geometry.Hirsch.Layer.instNonemptyPlayer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

namespace Blocking

variable {Coord Row : Type} (block : Blocking Coord Row)

theorem slice_nonempty [Finite Row] (time : ℝ) : (block.slice time).body.Nonempty := by
  obtain ⟨val, hv⟩ := Finite.bddAbove_range (fun row => (block.slice time).rhs row / block.coeff row 1)
  refine ⟨val • 1, fun row => ?_⟩
  rw [map_smul, smul_eq_mul]
  exact (div_le_iff₀ (block.positive row)).mp (hv (mem_range_self row))

theorem unprune [Finite Coord] [Finite Row] {keep : Set Row} (hc : block.Covers keep)
    {pt : Timed Coord} {viable limit} (hu : (block.slice pt.1).used ⊆ keep)
    (hp : pt ∈ (block.prune keep hc).admissible viable limit) : pt ∈ block.admissible viable limit := by
  have hm := ((block.prune keep hc).mem_slice pt).mpr hp.1
  have hf := System.deletion keep hu (block.slice_nonempty pt.1) (fun row hr => hm ⟨row, hr⟩)
  apply block.admissible_of_tight hp ((block.mem_slice pt).mp hf)
  ext normal
  constructor
  · rintro ⟨row, hr, rfl⟩
    have hh := hu ⟨pt.2, hf, (block.active_slice pt).symm.subset hr⟩
    exact ⟨⟨row, hh⟩, hr, rfl⟩
  · rintro ⟨row, hr, rfl⟩
    exact ⟨row.val, hr, rfl⟩

end Blocking

namespace Assembly

variable {clock res : Package} {count buckets labels windows : ℕ} [NeZero count]
  {ep : Episodes count} {sch : Schedule res.prog ep buckets labels}
  (asm : Assembly clock res sch windows)

theorem tight_sparse {pt : asm.machine.Point} (hp : pt ∈ asm.machine.block.system.body)
    (hx : pt.1 ∈ Icc (0 : ℝ) 1) {act : asm.machine.Action} (ht : asm.machine.Tight pt act) :
    asm.sparse act.2.1 := by
  have ha := (asm.machine.of_tight hp ht).1
  have hb := asm.machine.time_bound asm.floor_bounds hp hx act.1
  have hit : ∀ kind, asm.copy act.2.1 kind → ∃ idx,
      asm.machine.reading act.1 pt ∈ (Windows.place asm.lower.countPos kind).influence idx := by
    rintro (_ | side) ⟨idx, row, he⟩
    · have hr := ha.2
      rw [he] at hr
      exact ⟨idx, asm.lower.influence (pt := asm.machine.resource act.1 pt)
        hb (asm.machine.feasible_resource hp _) hr⟩
    · have hr := ha.1 side
      rw [he, Coupler.clock_tight] at hr
      exact ⟨idx, (asm.upper side).influence (pt := asm.machine.clockImage act.1 side pt)
        hb ((asm.tuneUpper side).image_feasible _ _) hr⟩
  intro first hf last hl
  obtain ⟨idx, hi⟩ := hit first hf
  obtain ⟨pos, hj⟩ := hit last hl
  exact (Prod.mk.inj (Windows.disjoint _ hi hj)).1

theorem used {time : ℝ} (ht : time ∈ Icc (0 : ℝ) 1) : (asm.machine.block.slice time).used ⊆ asm.keep := by
  rintro (row | row | act) ⟨vec, hv, ha⟩
  · trivial
  · trivial
  · exact asm.tight_sparse ((asm.machine.block.mem_slice (time, vec)).mp hv) ht
      ((asm.machine.block.active_slice (time, vec)).subset ha)

theorem drivers {limit cost : ℕ} (hc : clock.prog.Large limit) (hr : res.prog.Large limit)
    (hb : 4 * labels * res.size < buckets)
    (bc : CrossingBound (clock.region limit) 0 1 (2 * cost + 1))
    (br : CrossingBound (res.region limit) 0 1 (2 * cost + 1)) :
    Nonempty (Drivers (asm.package.region limit) ep buckets windows cost) := by
  refine ⟨fun idx => (asm.driver idx hc hr hb bc br).restrict (ep.width idx).le ?_⟩
  intro pt hp ht
  exact asm.machine.block.unprune asm.covers
    (asm.used (Icc_subset_Icc (ep.positive idx).le (ep.interior idx).le ht)) hp

end Assembly
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Span
attribute [-instance] _root_.OAI.Geometry.Hirsch.Forest.Word.instFinite _root_.OAI.Geometry.Hirsch.Forest.Word.instFintypeOfFinite _root_.OAI.Geometry.Hirsch.Layer.Bundles.instFintypeChain _root_.OAI.Geometry.Hirsch.Layer.instFintypePlayer
attribute [-simp] _root_.OAI.Geometry.Hirsch.Coloring.vary_all
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

theorem Program.closure_mono (prog : Program) : Monotone prog.closure :=
  fun _ _ hh _ hx => by
    obtain ⟨idx, hi, ha⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨idx, hh hi, ha⟩

theorem Program.closure_union (prog : Program) (first last : Set prog.Coord) :
    prog.closure (first ∪ last) = prog.closure first ∪ prog.closure last := by
  ext idx
  simp only [closure, mem_iUnion, mem_union]
  aesop

theorem Package.singleton_span (pkg : Package) {span : ℕ} (hs : ∀ row, pkg.span row ≤ span)
    (idx : pkg.prog.Coord) : (pkg.prog.closure {idx}).ncard ≤ span := by
  obtain ⟨row, weight, hw, he⟩ := pkg.block.individual idx
  rw [← pkg.block.support_proj hw.ne' he]
  exact hs row

theorem Overlay.span {pkg : Package} {count kind cap} (over : Overlay pkg count kind cap)
    {bound : ℕ} (hh : ∀ row, pkg.span row ≤ bound) (row : Rows pkg count) :
    (pkg.prog.closure (over.block.support row)).ncard ≤ bound := by
  rcases row with ⟨idx, row⟩ | ⟨idx, side, coord⟩
  · change (pkg.prog.closure (pkg.block.normalize.support row)).ncard ≤ _
    rw [Blocking.support_normalize]
    exact hh row
  · rw [over.block.support_proj one_ne_zero (idx := coord) (one_smul _ _).symm]
    exact pkg.singleton_span hh coord

namespace Machine

variable (mach : Machine)

theorem span_image (slot : mach.Slot) (src : Set (mach.parts slot).prog.Coord) :
    (mach.prog.closure (mach.insertCoord slot '' src)).ncard =
      ((mach.parts slot).prog.closure src).ncard := by
  unfold prog insertCoord
  rw [Program.join_closure, ncard_image_of_injective _ sigma_mk_injective]

theorem action_span (act : mach.Action) :
    (mach.prog.closure (mach.block.support (.inr (.inr act)))).ncard ≤
      (mach.sched.prog.closure (mach.schedSupport act)).ncard +
      (mach.clock.prog.closure (mach.clockSupport act false)).ncard +
      (mach.clock.prog.closure (mach.clockSupport act true)).ncard := by
  let sched := mach.insertCoord none '' mach.schedSupport act
  let clock := fun side => mach.insertCoord (some (act.1, side)) '' mach.clockSupport act side
  have hsub : mach.block.support (.inr (.inr act)) ⊆ sched ∪ clock false ∪ clock true := by
    rintro ⟨_ | ⟨bucket, side⟩, idx⟩ hi
    · obtain ⟨coord, hc, hr⟩ := (mach.support_sched act idx).mp hi
      exact Or.inl (Or.inl ⟨idx, mem_iUnion₂.mpr ⟨coord, hc, hr⟩, rfl⟩)
    · obtain ⟨rfl, row, he, hh⟩ := (mach.support_clock act bucket side idx).mp hi
      have hm : mach.insertCoord (some (act.1, side)) idx ∈ clock side := by
        refine ⟨idx, ?_, rfl⟩
        simpa [clockSupport, he] using hh
      cases side
      · exact Or.inl (Or.inr hm)
      · exact Or.inr hm
  apply (ncard_le_ncard (mach.prog.closure_mono hsub)).trans
  rw [Program.closure_union, Program.closure_union]
  apply (ncard_union_le _ _).trans
  apply (Nat.add_le_add_right (ncard_union_le _ _) _).trans
  unfold sched clock
  rw [span_image, span_image, span_image]

end Machine

namespace Assembly

variable {clock res : Package} {count buckets labels windows : ℕ} [NeZero count]
  {ep : Episodes count} {sch : Schedule res.prog ep buckets labels}
  (asm : Assembly clock res sch windows)

theorem package_size : asm.package.size = sch.pkg.size + buckets * 2 * clock.size := by
  change (Package.join asm.machine.parts).size = _
  rw [Package.join_size, Fintype.sum_option]
  change sch.pkg.size + ∑ _ : Fin buckets × Bool, clock.size = _
  simp

theorem package_accepts {bank : Bank} (hs : bank.accepts sch.pkg.prog) (hc : bank.accepts clock.prog) :
    bank.accepts asm.package.prog := by
  apply bank.join
  rintro (_ | pair) <;> assumption

theorem package_span {span bound : ℕ} (hs : ∀ row, sch.pkg.span row ≤ bound)
    (hc : ∀ row, clock.span row ≤ span) (hr : ∀ row, res.span row ≤ span)
    (row : asm.package.Row) : asm.package.span row ≤ max bound (7 * span) := by
  change (asm.machine.prog.closure (asm.machine.block.support row.val)).ncard ≤ _
  rcases row.val with src | ⟨bucket, side, piece, idx⟩ | act
  · exact (Package.join_span asm.machine.parts none src.val).le.trans
      ((hs src.val).trans (le_max_left ..))
  · let slot := some (bucket, side)
    rw [asm.machine.block.support_proj (idx := asm.machine.insertCoord slot idx)
      one_ne_zero (one_smul _ _).symm, ← image_singleton, asm.machine.span_image]
    exact (clock.singleton_span hc idx).trans (le_trans (by omega) (le_max_right ..))
  · have hsch : (sch.pkg.prog.closure (asm.machine.schedSupport act)).ncard ≤ 5 * span :=
      (sch.spanBound act.1 _ _ (fun idx _ => asm.machine.chosen_group act idx)).trans
        (Nat.mul_le_mul_left _ (asm.lower.span hr _))
    have hclk : ∀ side, (clock.prog.closure (asm.machine.clockSupport act side)).ncard ≤ span := by
      intro side
      unfold Machine.clockSupport
      cases act.2.1.side side with
      | none => simp [Program.closure]
      | some src => exact (asm.upper side).span hc src
    exact (asm.machine.action_span act).trans ((Nat.add_le_add (Nat.add_le_add hsch (hclk false))
      (hclk true)).trans (by omega))

end Assembly
end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Counting
attribute [-instance] _root_.OAI.Geometry.Hirsch.Forest.Word.instFinite _root_.OAI.Geometry.Hirsch.Forest.Word.instFintypeOfFinite _root_.OAI.Geometry.Hirsch.Layer.Bundles.instFintypeChain _root_.OAI.Geometry.Hirsch.Layer.instFintypePlayer
attribute [-simp] _root_.OAI.Geometry.Hirsch.Coloring.vary_all
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch.Assembly

variable {clock res : Package} {count buckets labels windows : ℕ} [NeZero count]
  {ep : Episodes count} {sch : Schedule res.prog ep buckets labels}
  (asm : Assembly clock res sch windows)

theorem smallUpper_iff (tr : asm.machine.Trip) (side : Bool) :
    tr.side side ∈ smallUpper clock windows ↔ ¬asm.copy tr (some side) := by
  change _ ↔ ¬∃ idx row, tr.side side = some (.inl (idx, row))
  cases tr.side side with
  | none => simp [smallUpper]
  | some row => rcases row with ⟨idx, src⟩ | pos <;> simp [smallUpper]

theorem smallLower_iff (tr : asm.machine.Trip) :
    tr.2.2 ∈ smallLower res windows ↔ ¬asm.copy tr none := by
  change _ ↔ ¬∃ idx row, tr.2.2 = .inl (idx, row)
  rcases tr.2.2 with ⟨idx, src⟩ | pos <;> simp [smallLower]

theorem sparse_bound {small full : ℕ}
    (hs : (smallUpper clock windows).ncard ≤ small) (ht : (smallLower res windows).ncard ≤ small)
    (hf : Fintype.card (Option (Overlay.Rows clock windows)) ≤ full)
    (hg : Fintype.card (Overlay.Rows res windows) ≤ full) :
    {tr | asm.sparse tr}.ncard ≤ 3 * full * small ^ 2 := by
  let upper := smallUpper clock windows
  let lower := smallLower res windows
  let first : Set asm.machine.Trip := univ ×ˢ upper ×ˢ lower
  let second : Set asm.machine.Trip := upper ×ˢ univ ×ˢ lower
  let third : Set asm.machine.Trip := upper ×ˢ upper ×ˢ univ
  have hsub : {tr | asm.sparse tr} ⊆ first ∪ second ∪ third := by
    intro tr he
    have hh : ∀ kind other, asm.copy tr kind → kind ≠ other → ¬asm.copy tr other :=
      fun _ _ hi hn hj => hn (he hi hj)
    by_cases ha : asm.copy tr (some false)
    · exact Or.inl (Or.inl ⟨mem_univ _, (asm.smallUpper_iff tr true).mpr (hh _ _ ha (by decide)),
        (asm.smallLower_iff tr).mpr (hh _ _ ha (by decide))⟩)
    have hl := (asm.smallUpper_iff tr false).mpr ha
    by_cases hb : asm.copy tr (some true)
    · exact Or.inl (Or.inr ⟨hl, mem_univ _, (asm.smallLower_iff tr).mpr (hh _ _ hb (by decide))⟩)
    exact Or.inr ⟨hl, (asm.smallUpper_iff tr true).mpr hb, mem_univ _⟩
  calc
    _ ≤ (first ∪ second ∪ third).ncard := ncard_le_ncard hsub
    _ ≤ first.ncard + second.ncard + third.ncard :=
      (ncard_union_le _ _).trans (Nat.add_le_add_right (ncard_union_le _ _) _)
    _ ≤ full * (small * small) + small * (full * small) + small * (small * full) := by
      simp only [first, second, third, ncard_prod, ncard_univ, Nat.card_eq_fintype_card]
      gcongr
    _ = _ := by ring

theorem package_rows {span : ℕ} (hr : ∀ row, res.span row ≤ span) (hl : 0 < labels) :
    asm.package.rows ≤ sch.pkg.rows + buckets * 2 * (count * 2) * clock.size +
      buckets * {tr | asm.sparse tr}.ncard * (2 * labels) ^ span := by
  classical
  let triples := {tr | asm.sparse tr}
  let actions := Σ bucket, Σ tr : triples, asm.machine.Picks bucket tr.val
  let codes := asm.machine.Ordinary ⊕ asm.machine.FloorRow ⊕ actions
  let decoder : codes → asm.package.Row
    | .inl row => ⟨.inl row, True.intro⟩
    | .inr (.inl row) => ⟨.inr (.inl row), True.intro⟩
    | .inr (.inr ⟨bucket, tr, pick⟩) => ⟨.inr (.inr ⟨bucket, tr.val, pick⟩), tr.property⟩
  have hd : Function.Surjective decoder := by
    rintro ⟨row | row | ⟨bucket, tr, pick⟩, hh⟩
    · exact ⟨.inl row, rfl⟩
    · exact ⟨.inr (.inl row), rfl⟩
    · exact ⟨.inr (.inr ⟨bucket, ⟨tr, hh⟩, pick⟩), rfl⟩
  have hp : ∀ bucket tr, Fintype.card (asm.machine.Picks bucket tr) ≤ (2 * labels) ^ span := by
    intro bucket tr
    apply (sch.paint.card_pick bucket _ (sch.groupBound bucket)).trans
    apply Nat.pow_le_pow_right (by positivity)
    exact (ncard_le_ncard (res.prog.subset_closure _)).trans (asm.lower.span hr _)
  have ha : Fintype.card actions ≤ buckets * triples.ncard * (2 * labels) ^ span := by
    unfold actions
    simp only [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : Fin buckets, ∑ _ : triples, (2 * labels) ^ span :=
        Finset.sum_le_sum fun bucket _ => Finset.sum_le_sum fun tr _ => hp bucket tr
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, fintypeCard_eq_ncard,
          nsmul_eq_mul, Nat.cast_id, mul_assoc]
  have ho : Fintype.card asm.machine.Ordinary ≤ sch.pkg.rows := Fintype.card_subtype_le _
  have hf : Fintype.card asm.machine.FloorRow = buckets * 2 * (count * 2) * clock.size := by
    change Fintype.card (Fin buckets × Bool × (Fin count × Bool) × clock.prog.Coord) = _
    simp [Package.size, mul_assoc]
  apply (Fintype.card_le_of_surjective decoder hd).trans
  unfold codes
  rw [Fintype.card_sum, Fintype.card_sum, hf, ← add_assoc]
  exact Nat.add_le_add (Nat.add_le_add_right ho _) ha

theorem small_bounds (pkg : Package) (windows : ℕ) :
    (smallUpper pkg windows).ncard ≤ windows * 2 * pkg.size + 1 ∧
    (smallLower pkg windows).ncard ≤ windows * 2 * pkg.size + 1 := by
  have aux : ∀ {α : Type} (fn : Fin windows × Bool × pkg.prog.Coord → α),
      (range fn).ncard ≤ windows * 2 * pkg.size := by
    intro α fn
    rw [← image_univ]
    simpa [Package.size, mul_assoc] using
      (ncard_image_le (f := fn) (s := univ))
  exact ⟨(ncard_insert_le ..).trans (Nat.add_le_add_right (aux _) 1), (aux _).trans (Nat.le_add_right ..)⟩

end OAI.Geometry.Hirsch.Assembly
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_DriverBudget
attribute [-instance] _root_.OAI.Geometry.Hirsch.Forest.Word.instFintypeOfFinite _root_.OAI.Geometry.Hirsch.Layer.Bundles.instFintypeChain _root_.OAI.Geometry.Hirsch.Layer.instFintypePlayer
attribute [-simp] _root_.OAI.Geometry.Hirsch.Coloring.vary_all
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Set

namespace OAI.Geometry.Hirsch

namespace Assembly

variable {clock res : Package} {count buckets labels windows : ℕ} [NeZero count]
  {ep : Episodes count} {sch : Schedule res.prog ep buckets labels}
  (asm : Assembly clock res sch windows)

theorem overlay_counts (pkg : Package) {windows rows : ℕ} (hw : 4 ≤ windows)
    (hr : 1 ≤ rows) (hs : pkg.size ≤ windows) (hf : pkg.rows ≤ rows) :
    windows * 2 * pkg.size + 1 ≤ windows ^ 3 ∧
    Fintype.card (Option (Overlay.Rows pkg windows)) ≤ windows ^ 4 * rows := by
  have hh : windows * 2 * pkg.size + 1 ≤ windows ^ 3 := by
    have := Nat.mul_le_mul_left (windows * 2) hs
    nlinarith [Nat.mul_le_mul_right (windows ^ 2) hw]
  refine ⟨hh, ?_⟩
  simp only [Overlay.Rows, Placement.Rows, Fintype.card_option, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  change windows * pkg.rows + windows * (2 * pkg.size) + 1 ≤ _
  calc
    _ ≤ windows ^ 3 * rows + windows ^ 3 * rows := by
      rw [add_assoc, ← mul_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul (Nat.le_self_pow (by decide) _) hf)
        (hh.trans (Nat.le_mul_of_pos_right _ hr))
    _ = 2 * windows ^ 3 * rows := by ring
    _ ≤ windows ^ 4 * rows := by rw [pow_succ' windows 3]; gcongr; omega

theorem rows_bound {span rows : ℕ} (hw : 4 ≤ windows) (hb : buckets ≤ windows ^ 2)
    (hl : 0 < labels) (he : (2*labels)^span ≤ windows) (hr : count ≤ rows)
    (hc : clock.size ≤ windows) (hc' : clock.rows ≤ rows)
    (hs : res.size ≤ windows) (hs' : res.rows ≤ rows) (hspan : ∀ row, res.span row ≤ span)
    (hsch : sch.pkg.rows ≤ windows ^ 20 * rows) : asm.package.rows ≤ windows ^ 32 * rows := by
  have hpos : 0 < windows := by omega
  have hr' : 1 ≤ rows := (NeZero.pos count).trans_le hr
  obtain ⟨hc₁, hc₂⟩ := overlay_counts clock hw hr' hc hc'
  obtain ⟨hs₁, hs₂⟩ := overlay_counts res hw hr' hs hs'
  rw [Fintype.card_option] at hs₂
  have ht := asm.sparse_bound ((small_bounds clock windows).1.trans hc₁)
    ((small_bounds res windows).2.trans hs₁) hc₂ (by omega)
  have hfloor : buckets * 2 * (count * 2) * clock.size ≤ windows ^ 20 * rows := calc
    _ ≤ windows ^ 2 * windows * (rows * windows) * windows := by gcongr <;> omega
    _ = windows ^ 5 * rows := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hpos (by decide))
  have hact : buckets * {tr | asm.sparse tr}.ncard * (2 * labels) ^ span ≤ windows ^ 20 * rows := calc
    _ ≤ windows ^ 2 * (3 * (windows ^ 4 * rows) * (windows ^ 3)^2) * windows := by gcongr
    _ ≤ windows ^ 2 * (windows * (windows ^ 4 * rows) * (windows ^ 3)^2) * windows := by gcongr; omega
    _ = windows ^ 14 * rows := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hpos (by decide))
  calc
    _ ≤ _ := asm.package_rows hspan hl
    _ ≤ 3 * (windows ^ 20 * rows) := by omega
    _ ≤ windows * (windows ^ 20 * rows) := by gcongr; omega
    _ = windows ^ 21 * rows := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hpos (by decide))

end Assembly

theorem Bank.Schedules.drives {bank client : Bank}
    {count labels overhead span limit size rows windows : ℕ}
    (sched : bank.Schedules client count labels overhead span)
    (hn : 0 < count) (hl : 0 < labels) (hs : 4 * labels + overhead + 4 ≤ size)
    (hw : size ≤ windows) (he : (2*labels)^span ≤ windows) (hr : count ≤ rows) :
    bank.Drives client count limit (size^2) windows size rows span
      (size^4) (windows^32 * rows) (7*span) := by
  let : NeZero count := ⟨hn.ne'⟩
  intro clock res hc hf hcl hrl cost bc br ep
  have hm : 0 < Fintype.card res.prog.Coord := by
    have := hrl _ res.prog.allViable
    simpa using lt_of_le_of_lt (Nat.zero_le limit) this
  have hsize : 0 < size := by omega
  have hwin : 0 < windows := by omega
  obtain ⟨sch, ha, hv, ht, hsp⟩ := sched res.prog hf.1 hm (size^2) (by positivity) ep
  obtain ⟨asm⟩ := Assembly.exists_assembly clock res sch hwin
  have hb : 4 * labels * res.size < size ^ 2 := calc
    _ ≤ 4 * labels * size := Nat.mul_le_mul_left _ hf.2.1
    _ < size * size := Nat.mul_lt_mul_of_pos_right (by omega) hsize
    _ = _ := (pow_two _).symm
  refine ⟨asm.package, ⟨asm.package_accepts ha hc.1, ?_, ?_, ?_⟩, asm.drivers hcl hrl hb bc br⟩
  · rw [asm.package_size]
    change sch.pkg.size ≤ overhead * (size ^ 2 * res.size) at hv
    calc
      _ ≤ overhead * (size ^ 2 * size) + size ^ 2 * 2 * size :=
        Nat.add_le_add (hv.trans (by gcongr; exact hf.2.1)) (by gcongr; exact hc.2.1)
      _ = (overhead + 2) * size ^ 3 := by ring
      _ ≤ _ := by rw [pow_succ' size 3]; gcongr; omega
  · apply asm.rows_bound (by omega) (by gcongr) hl he hr (hc.2.1.trans hw) hc.2.2.1
      (hf.2.1.trans hw) hf.2.2.1 hf.2.2.2
    change sch.pkg.rows ≤ overhead * count * (size^2 * res.size)^3 at ht
    calc
      _ ≤ _ := ht
      _ ≤ windows * rows * (windows ^ 2 * windows) ^ 3 := by
        have := hf.2.1.trans hw
        gcongr
        omega
      _ = windows ^ 10 * rows := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hwin (by decide))
  · intro row
    exact (asm.package_span hsp hc.2.2.2 hf.2.2.2 row).trans (by omega)

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Reduction
attribute [-instance] _root_.OAI.Geometry.Hirsch.Forest.Word.instFintypeOfFinite _root_.OAI.Geometry.Hirsch.Layer.Bundles.instFintypeChain _root_.OAI.Geometry.Hirsch.Layer.instFintypePlayer
attribute [-simp] _root_.OAI.Geometry.Hirsch.Coloring.vary_all
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Filter

namespace OAI.Geometry.Hirsch

theorem Bank.Schedules.mono {bank client : Bank} {count labels overhead span larger}
    (hh : bank.Schedules client count labels overhead span) (hle : span ≤ larger) :
    bank.Schedules client count labels overhead larger := by
  intro prog hp hm buckets hb ep
  obtain ⟨sch, hf⟩ := hh prog hp hm buckets hb ep
  exact ⟨sch, hf.mono le_rfl le_rfl hle⟩

theorem supply_of_schedules {degree scale depth root labels overhead span : ℕ} (bank : ℕ → Bank)
    (hn : 0 < scale) (hl : 0 < labels) (hr : 4 * labels + overhead + 4 ≤ root)
    (hw : (2 * labels) ^ (7 ^ degree * span) ≤ root)
    (ht : ∀ idx ≤ degree, (bank idx).Tracer root ((root + 1) * (2 * labels)^span) span)
    (hs : ∀ idx < degree, (bank idx).Schedules (bank (idx + 1)) scale labels overhead span) :
    Nonempty (Supply degree scale depth root) := by
  let bound := fun stage : ℕ => 7 ^ stage * span
  have mono : Monotone bound := fun _ _ hh =>
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hh)
  have hspan : ∀ stage, span ≤ bound stage := fun _ => Nat.le_mul_of_pos_left _ (by positivity)
  have hvol : ∀ stage, root ≤ volume root depth stage :=
    fun stage => Nat.le_self_pow (exponent_pos depth stage).ne' _
  have hweight : ∀ stage ≤ degree, (2 * labels) ^ bound stage ≤ root :=
    fun _ hh => (Nat.pow_le_pow_right (by omega) (mono hh)).trans hw
  refine ⟨⟨bank, bound, mono, ?_, ?_⟩⟩
  · intro idx hi
    obtain ⟨prog, ha, hv, hp, hh⟩ := ht idx hi
    refine ⟨prog, ha, hv, hp.trans ?_, fun coord => (hh coord).trans (hspan 0)⟩
    have he : (2 * labels)^span ≤ root := by simpa [bound] using hweight 0 (Nat.zero_le _)
    change _ ≤ root ^ 4
    calc
      _ ≤ root ^ 2 * root ^ 2 := Nat.mul_le_mul (by nlinarith) (he.trans (Nat.le_self_pow (by decide) _))
      _ = _ := by ring
  · intro stage idx hi rows hrows
    have hb : bound (stage + 1) = 7 * bound stage := by simp [bound, pow_succ', mul_assoc]
    rw [hb]
    exact ((hs idx (by omega)).mono (hspan stage)).drives hn hl (hr.trans (hvol stage))
      (volume_mono (by omega) depth (by omega)) ((hweight stage (by omega)).trans (hvol degree)) hrows

theorem supplies_of_scheduler (scheduler : SchedulerTheorem) : Supplies := by
  intro degree depth gamma hg
  obtain ⟨rate, hr⟩ := exists_nat_gt ((7 ^ degree : ℕ) / gamma)
  have hr' : (0 : ℝ) < rate := lt_trans (by positivity) hr
  let exp := (7 ^ degree : ℕ) / (rate : ℝ)
  have he : exp < gamma := (div_lt_iff₀ hr').mpr (by linarith [(div_lt_iff₀ hg).mp hr])
  obtain ⟨base, labels, growth, extra, overhead, hb, hl, hw, hs⟩ := scheduler degree rate
  have ht : Tendsto (fun height : ℕ => base ^ height) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by omega)
  let factor := (2 * labels) ^ (7 ^ degree * extra)
  refine ⟨base, hb, ?_⟩
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_power hg (4 * labels + overhead + 4 : ℕ)),
    ht.eventually (eventually_dominate he factor)] with height hp hlarge hdom
  let scale := base ^ height
  let root := ⌊(scale : ℝ)^gamma⌋₊ + 1
  let span := growth * height + extra
  obtain ⟨bank, htr, hsch⟩ := hs height hp
  have hroot : (scale : ℝ)^gamma ≤ root := by simpa [root] using (Nat.lt_floor_add_one ((scale : ℝ)^gamma)).le
  have hfac : ((2 * labels) ^ (7 ^ degree * (growth * height)) : ℕ) ≤ (scale : ℝ)^exp := by
    have hnat : ((2 * labels) ^ (growth * rate)) ^ height ≤ scale := Nat.pow_le_pow_left hw _
    have hreal := Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hnat : (_ : ℝ) ≤ scale)
      (show 0 ≤ exp by unfold exp; positivity)
    have eqn : (growth * rate * height : ℕ) * exp = (7 ^ degree * (growth * height) : ℕ) := by
      unfold exp
      push_cast
      field_simp
    rw [← pow_mul, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), eqn,
      Real.rpow_natCast, ← Nat.cast_pow] at hreal
    exact hreal
  have hpow : (2 * labels) ^ (7 ^ degree * span) ≤ root := by
    apply (Nat.cast_le (α := ℝ)).mp
    unfold span
    rw [mul_add, pow_add, Nat.cast_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left hfac (by positivity)).trans (hdom.trans hroot)
  exact supply_of_schedules bank (by positivity) hl (Nat.cast_le.mp (hlarge.trans hroot))
    hpow (fun idx hi => htr idx hi root) hsch

theorem finiteScale_of_scheduler (scheduler : SchedulerTheorem) : FiniteScale :=
  finiteScale_of_supplies (supplies_of_scheduler scheduler)

end OAI.Geometry.Hirsch
end
end

section
-- module Solutions.OAIQ553HI.Hirsch_Main
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Superpolynomial graph diameter of simple polytopes

Theorem 1.1 gives one family for each prescribed subpolynomial face-move allowance.
Specializing to edges gives `graph_diameter_beats_polynomials`, where the same family
works for every real polynomial. Theorem 1.2 instead prescribes dimension and facet excess.

The construction and its numerical layer bound follow *Superpolynomial graph diameter of
simple polytopes*.
-/

noncomputable section

open Filter

namespace OAI.Geometry.Hirsch

/-- Simultaneous lower bounds for full and prescribed local crossings. -/
theorem finiteScale_oai : FiniteScale := finiteScale_of_scheduler scheduler

end OAI.Geometry.Hirsch
end
end

theorem solution : type_of% @OAI.Geometry.Hirsch.finiteScale_oai := @OAI.Geometry.Hirsch.finiteScale_oai
