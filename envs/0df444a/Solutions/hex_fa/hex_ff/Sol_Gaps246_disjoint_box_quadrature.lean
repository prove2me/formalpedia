-- Prove2me | solution 1 for Gaps246.disjoint_box_quadrature
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:12:54.620094+00:00
-- url     : https://prove2.me/submissions/acb65d0b-de1e-497e-916f-07d667cb48dc

import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
import Mathlib
open MeasureTheory Finset
open scoped PrimeGaps
theorem solution {k : ℕ} (G : EuclideanSpace ℝ (Fin k) → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) G) (hs : Function.support G ⊆ 𝓡 k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : Finset (Fin k → ℕ)) (l u t : ℕ → ℝ) (E : ℝ),
      0 ≤ E → (∀ i j, i < j → u i ≤ l j) →
      (∀ r ∈ D, ∀ i, 0 ≤ l (r i) ∧ l (r i) ≤ u (r i) ∧ u (r i) ≤ 2 ∧
        0 ≤ t (r i) ∧ t (r i) ≤ 2 ∧ t (r i) - E ≤ l (r i) ∧ u (r i) ≤ t (r i) + E) →
      (∑ r ∈ D, G (WithLp.toLp 2 (fun i => t (r i))) ^ 2 *
        ∏ i, (u (r i) - l (r i))) ≤ (∫ x in 𝓡 k, (G x)^2) + C * E := by
  classical
  let Q : Set (Fin k → ℝ) := Set.Icc 0 (fun _ => 2)
  have hc : IsCompact Q := isCompact_Icc
  have hv : Convex ℝ Q := convex_Icc _ _
  let f := fun x : Fin k → ℝ => G (WithLp.toLp 2 x) ^ 2
  have hf : ContDiff ℝ 1 f := by
    have hg' : ContDiff ℝ 1 G := hg.of_le (by simp)
    exact (hg'.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm.contDiff).pow 2
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (hf.continuous_fderiv (by norm_num)).continuousOn
  have hvQ : volume Q < ⊤ := hc.measure_lt_top
  have hi : (∫ x in Q, f x) = ∫ x in 𝓡 k, (G x)^2 := by
    let e := MeasurableEquiv.toLp 2 (Fin k → ℝ)
    have hmp : MeasurePreserving (⇑e.symm) volume volume :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)
    rw [← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding f Q]
    have hcl : IsClosed (𝓡 k) := by
      rw [EuclideanSpace.scaledStdSimplex, Set.ofPred_and, Set.ofPred_forall]
      refine .inter (isClosed_iInter fun _ ↦ isClosed_le ?_ ?_) <| isClosed_le ?_ ?_ <;> fun_prop
    rw [← integral_indicator (hc.measurableSet.preimage e.symm.measurable), ← integral_indicator hcl.measurableSet]
    congr 1
    funext x
    by_cases h : x ∈ 𝓡 k
    · have hq : e.symm x ∈ Q := by
        refine ⟨h.1,fun i => ?_⟩
        have hle := single_le_sum (f := fun j => x j) (fun j _ => h.1 j) (mem_univ i)
        exact hle.trans (h.2.trans (by norm_num : (1:ℝ) ≤ 2))
      rw [Set.indicator_of_mem (Set.mem_preimage.mpr hq),Set.indicator_of_mem h]
      rfl
    · have hz : G x = 0 := by_contra fun hx => h (hs hx)
      rw [Set.indicator_of_notMem h]
      by_cases hq : e.symm x ∈ Q
      · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hq)]
        change G x ^ 2 = 0
        simp [hz]
      · exact Set.indicator_of_notMem hq _
  refine ⟨volume.real Q * |M|, by positivity, ?_⟩
  intro D l u t E hE ho hb
  let B := fun r : Fin k → ℕ => Set.pi Set.univ (fun i => Set.Ioc (l (r i)) (u (r i)))
  let y := fun (r : Fin k → ℕ) i => t (r i)
  have bm (r) : MeasurableSet (B r) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have bs (r) (hr : r ∈ D) : B r ⊆ Q := by
    intro x hx
    refine ⟨fun i => (hb r hr i).1.trans (hx i trivial).1.le,
      fun i => (hx i trivial).2.trans (hb r hr i).2.2.1⟩
  have dis : Set.Pairwise (↑D) (Function.onFun Disjoint B) := by
    intro r _ s _ hrs
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hrs
    apply Set.disjoint_left.mpr
    intro x hx hy
    have h1 := hx i (Set.mem_univ _)
    have h2 := hy i (Set.mem_univ _)
    rcases lt_or_gt_of_ne hi with h|h
    · exact (not_lt.mpr (h1.2.trans (ho _ _ h))) h2.1
    · exact (not_lt.mpr (h2.2.trans (ho _ _ h))) h1.1
  let g := fun x => f x + |M| * E
  have fi : IntegrableOn f Q := hf.continuous.continuousOn.integrableOn_compact hc
  have ci : IntegrableOn (fun _ : Fin k → ℝ => |M| * E) Q := integrableOn_const hvQ.ne
  have gi : IntegrableOn g Q := fi.add ci
  have bi (r) (hr : r ∈ D) : IntegrableOn g (B r) := gi.mono_set (bs r hr)
  calc
    _ ≤ ∑ r ∈ D, ∫ x in B r, g x := by
      refine sum_le_sum fun r hr => ?_
      have vol : volume.real (B r) = ∏ i, (u (r i) - l (r i)) := by
        unfold B
        rw [measureReal_def, volume_pi_pi, ENNReal.toReal_prod]
        exact prod_congr rfl fun i _ => by rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (hb r hr i).2.1)]
      rw [← vol, mul_comm, ← smul_eq_mul]
      refine setIntegral_ge_of_const_le (bm r) (ne_of_lt ((measure_mono (bs r hr)).trans_lt hvQ)) ?_ (bi r hr)
      intro x hx
      have hy : y r ∈ Q := ⟨fun i => (hb r hr i).2.2.2.1,fun i => (hb r hr i).2.2.2.2.1⟩
      have hn : ‖y r - x‖ ≤ E := by
        refine (pi_norm_le_iff_of_nonneg hE).mpr fun i => ?_
        change ‖t (r i) - x i‖ ≤ E
        have hh := hx i (Set.mem_univ _)
        obtain ⟨_,_,_,_,_,hleft,hright⟩ := hb r hr i
        rw [Real.norm_eq_abs,abs_le]
        constructor <;> linarith [hh.1, hh.2]
      have h := hv.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hf.differentiable (by norm_num) z) (fun z hz => (hM z hz).trans (le_abs_self M))
        (bs r hr hx) hy
      rw [Real.norm_eq_abs] at h
      exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left hn (abs_nonneg M))))
    _ = ∫ x in ⋃ r ∈ D, B r, g x := (integral_biUnion_finset D (fun r _ => bm r) dis bi).symm
    _ ≤ ∫ x in Q, g x := by
      refine setIntegral_mono_set gi (Filter.Eventually.of_forall fun x => ?_) (Filter.Eventually.of_forall ?_)
      · change 0 ≤ f x + |M| * E
        unfold f; positivity
      · exact fun x hx => Set.iUnion₂_subset bs hx
    _ = _ := by
      unfold g
      rw [integral_add fi ci, hi, setIntegral_const, smul_eq_mul, mul_assoc]
