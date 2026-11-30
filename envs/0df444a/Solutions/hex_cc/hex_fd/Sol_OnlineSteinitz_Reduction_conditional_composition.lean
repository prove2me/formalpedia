-- Prove2me | solution 1 for OnlineSteinitz.Reduction.conditional_composition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:43:20.821721+00:00
-- url     : https://prove2.me/submissions/19550d47-d6d3-44ef-8e1e-3e8e74c27d3a

import Theorems.hex_af.hex_54.Thm_OnlineSteinitz_Reduction_router_history_facts
import Theorems.hex_98.hex_17.Thm_OnlineSteinitz_Reduction_router_ancestor_dependence
import Theorems.hex_37.hex_cd.Thm_OnlineSteinitz_Reduction_router_finite_measurable
import Theorems.hex_81.hex_55.Thm_OnlineSteinitz_Reduction_router_completion
import Theorems.hex_2f.hex_7d.Thm_OnlineSteinitz_Reduction_local_mgf_bounds
import Theorems.hex_b7.hex_19.Thm_OnlineSteinitz_Reduction_pi_rank_chain_lintegral
import Theorems.hex_49.hex_74.Thm_OnlineSteinitz_Reduction_gaussian_vector_tail
import Theorems.hex_c2.hex_31.Thm_OnlineSteinitz_Reduction_tree_facts

open MeasureTheory
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace OnlineSteinitz.Reduction.MileAux
open OnlineSteinitz.Reduction

lemma measurable_of_finite_fibers {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (F : α → β) (hfin : (Set.range F).Finite) (hfib : ∀ b, MeasurableSet (F ⁻¹' {b}))
    (g : β → γ) : Measurable (fun a => g (F a)) := by
  intro s _
  have : (fun a => g (F a)) ⁻¹' s = ⋃ b ∈ {b ∈ Set.range F | g b ∈ s}, F ⁻¹' {b} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Set.mem_range, exists_prop]
    constructor
    · intro ha; exact ⟨F a, ⟨⟨a, rfl⟩, ha⟩, rfl⟩
    · rintro ⟨b, ⟨_, hb⟩, rfl⟩; exact hb
  rw [this]
  exact (hfin.subset (fun b hb => hb.1)).measurableSet_biUnion (fun b _ => hfib b)

lemma bounded_of_finite_range {α β : Type*} (F : α → β) (hfin : (Set.range F).Finite)
    (g : β → ℝ) : ∃ M, ∀ a, |g (F a)| ≤ M := by
  obtain ⟨M, hM⟩ := (hfin.image (fun b => |g b|)).bddAbove
  exact ⟨M, fun a => hM ⟨F a, ⟨a, rfl⟩, rfl⟩⟩

lemma proposed_repair {E : Type*} (m : ℕ) (xs : ProposalHistory E) :
    proposedHistory (repair m xs) = xs := by
  unfold repair
  suffices ∀ acc : List (Visit E), proposedHistory
      (xs.foldl (fun h e => h ++ [⟨e.1, e.2, quotaSign m h e.2⟩]) acc) =
        proposedHistory acc ++ xs by simpa [proposedHistory] using this []
  induction xs with
  | nil => intro acc; simp
  | cons e xs ih =>
    intro acc
    rw [List.foldl_cons, ih]
    simp [proposedHistory]

variable {T d : ℕ} {Ω : Type} [MeasurableSpace Ω]

lemma augmented_measurable (r : Node T → Signer (Vec (d + 1)) Ω)
    (hr : ∀ u ∈ internalNodes T, MeasurableSigner (r u)) :
    ∀ u ∈ internalNodes T, MeasurableSigner (augmentedRule (r u)) := by
  intro u hu h x
  exact hr u hu _ _

lemma run_finite (r : Node T → Signer (Vec (d + 1)) Ω)
    (hr : ∀ u ∈ internalNodes T, MeasurableSigner (r u)) (v : Fin T → Vec d) :
    (Set.range (fun ω => euclideanRun r v ω)).Finite ∧
      ∀ R, MeasurableSet ((fun ω => euclideanRun r v ω) ⁻¹' {R}) :=
  router_finite_measurable (fun u => augmentedRule (r u)) (augmented_measurable r hr) (List.ofFn v)

lemma run_measurable (r : Node T → Signer (Vec (d + 1)) Ω)
    (hr : ∀ u ∈ internalNodes T, MeasurableSigner (r u)) (v : Fin T → Vec d)
    {γ : Type*} [MeasurableSpace γ] (g : Run T (Vec d) → γ) :
    Measurable (fun ω => g (euclideanRun r v ω)) :=
  measurable_of_finite_fibers _ (run_finite r hr v).1 (run_finite r hr v).2 g

lemma run_bounded (r : Node T → Signer (Vec (d + 1)) Ω)
    (hr : ∀ u ∈ internalNodes T, MeasurableSigner (r u)) (v : Fin T → Vec d)
    (g : Run T (Vec d) → ℝ) : ∃ M, ∀ ω, |g (euclideanRun r v ω)| ≤ M :=
  bounded_of_finite_range _ (run_finite r hr v).1 g

/-- The stream of vectors reaching `u`. -/
noncomputable def stream (r : Node T → Signer (Vec (d + 1)) Ω) (v : Fin T → Vec d)
    (u : Node T) (ω : Node T → Ω) : List (Vec d) :=
  ((euclideanRun r v ω).localHistory u).map Visit.vector

lemma proposed_eq (r : Node T → Signer (Vec (d + 1)) Ω) (v : Fin T → Vec d) (u : Node T)
    (hu : u ∈ internalNodes T) (ω : Node T → Ω) :
    proposedHistory ((euclideanRun r v ω).localHistory u) =
      signHistory (augmentedRule (r u)) (ω u) (stream r v u ω) :=
  (router_history_facts (fun u => augmentedRule (r u)) ω (List.ofFn v) u hu).1

lemma hist_eq (r : Node T → Signer (Vec (d + 1)) Ω) (v : Fin T → Vec d) (u : Node T)
    (hu : u ∈ internalNodes T) (ω : Node T → Ω) :
    (euclideanRun r v ω).localHistory u =
      repair u.2.val (signHistory (augmentedRule (r u)) (ω u) (stream r v u ω)) := by
  have h := router_history_facts (fun u => augmentedRule (r u)) ω (List.ofFn v) u hu
  exact h.2.1.trans (congrArg _ h.1)

lemma stream_congr (r : Node T → Signer (Vec (d + 1)) Ω) (v : Fin T → Vec d) (u : Node T)
    (hu : u ∈ internalNodes T) (ω ω' : Node T → Ω) (h : ∀ w ∈ ancestors u, ω w = ω' w) :
    stream r v u ω = stream r v u ω' :=
  router_ancestor_dependence (fun u => augmentedRule (r u)) (List.ofFn v) u hu ω ω' h

lemma rank_of_mem_ancestors {u w : Node T} (hw : w ∈ ancestors u) : u.2.val < w.2.val := by
  unfold ancestors at hw
  exact (Finset.mem_filter.1 hw).2.2.2

lemma stream_update (r : Node T → Signer (Vec (d + 1)) Ω) (v : Fin T → Vec d) (u : Node T)
    (hu : u ∈ internalNodes T) (ω : Node T → Ω) (t : Ω) :
    stream r v u (Function.update ω u t) = stream r v u ω := by
  apply stream_congr r v u hu
  intro w hw
  have : w ≠ u := by
    rintro rfl
    exact lt_irrefl _ (rank_of_mem_ancestors hw)
  simp [Function.update_of_ne this]

lemma hist_update (r : Node T → Signer (Vec (d + 1)) Ω) (v : Fin T → Vec d) (u : Node T)
    (hu : u ∈ internalNodes T) (ω : Node T → Ω) (t : Ω) :
    (euclideanRun r v (Function.update ω u t)).localHistory u =
      repair u.2.val (signHistory (augmentedRule (r u)) t (stream r v u ω)) := by
  rw [hist_eq r v u hu, stream_update r v u hu]
  simp

lemma hist_congr (r : Node T → Signer (Vec (d + 1)) Ω) (v : Fin T → Vec d) (u : Node T)
    (hu : u ∈ internalNodes T) (ω ω' : Node T → Ω)
    (h : ∀ x, (x = u ∨ u.2.val < x.2.val) → ω x = ω' x) :
    (euclideanRun r v ω).localHistory u = (euclideanRun r v ω').localHistory u := by
  rw [hist_eq r v u hu ω, hist_eq r v u hu ω', h u (Or.inl rfl),
    stream_congr r v u hu ω ω' (fun w hw => h w (Or.inr (rank_of_mem_ancestors hw)))]

lemma stream_ofFn (hT : 0 < T) (r : Node T → Signer (Vec (d + 1)) Ω) (v : Fin T → Vec d)
    (hv : ∀ i, ‖v i‖ ≤ 1) (u : Node T) (hu : u ∈ internalNodes T) (ω : Node T → Ω) :
    ∃ x : Fin u.2.val → Vec d, List.ofFn x = stream r v u ω ∧ ∀ i, ‖x i‖ ≤ 1 := by
  have hlen := ((router_completion hT (fun u => augmentedRule (r u)) ω v).2 u hu).1
  have hsub := (router_history_facts (fun u => augmentedRule (r u)) ω (List.ofFn v) u hu).2.2
  have key : ∀ (l : List (Vec d)) (n : ℕ), l.length = n → l.Sublist (List.ofFn v) →
      ∃ x : Fin n → Vec d, List.ofFn x = l ∧ ∀ i, ‖x i‖ ≤ 1 := by
    intro l n hl hls
    subst hl
    refine ⟨l.get, List.ofFn_get l, ?_⟩
    intro i
    have hmem : l.get i ∈ List.ofFn v := hls.subset (List.get_mem l i)
    rw [List.mem_ofFn] at hmem
    obtain ⟨j, hj⟩ := hmem
    rw [← hj]
    exact hv j
  exact key (stream r v u ω) u.2.val (by simp only [stream, List.length_map]; exact hlen) hsub

/-- Per-node lintegral bound: averaging over the tape of `u` with all other tapes fixed. -/
lemma node_bound (hT : 0 < T) (μ : Node T → Measure Ω)
    (r : Node T → Signer (Vec (d + 1)) Ω) (v : Fin T → Vec d) (hv : ∀ i, ‖v i‖ ≤ 1)
    (u : Node T) (hu : u ∈ internalNodes T) (Ψ : List (Visit (Vec d)) → ℝ)
    (hnn : ∀ p, 0 ≤ Ψ p) (c : ℝ)
    (hfix : ∀ x : Fin u.2.val → Vec d, (∀ i, ‖x i‖ ≤ 1) →
      Integrable (fun t => Ψ (repair u.2.val (signHistory (augmentedRule (r u)) t
        (List.ofFn x)))) (μ u) ∧
      ∫ t, Ψ (repair u.2.val (signHistory (augmentedRule (r u)) t (List.ofFn x))) ∂(μ u) ≤ c)
    (ω : Node T → Ω) :
    ∫⁻ t, ENNReal.ofReal (Ψ ((euclideanRun r v (Function.update ω u t)).localHistory u))
      ∂(μ u) ≤ ENNReal.ofReal c := by
  simp only [hist_update r v u hu ω]
  obtain ⟨x, hx, hxb⟩ := stream_ofFn hT r v hv u hu ω
  rw [← hx]
  obtain ⟨hi, hle⟩ := hfix x hxb
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun t => hnn _))]
  exact ENNReal.ofReal_le_ofReal hle

end OnlineSteinitz.Reduction.MileAux

namespace OnlineSteinitz.Reduction.MileAux
open OnlineSteinitz.Reduction

variable {T d : ℕ} {Ω : Type} [MeasurableSpace Ω]

lemma boundaryPath_internal {k : ℕ} {u : Node T} (hu : u ∈ boundaryPath T k) :
    u ∈ internalNodes T := by
  unfold boundaryPath at hu
  exact (Finset.mem_filter.1 hu).1

lemma vec_mgf (hT : 0 < T) (μ : Node T → Measure Ω) [∀ u, IsProbabilityMeasure (μ u)]
    (r : Node T → Signer (Vec (d + 1)) Ω) (hr : ∀ u ∈ internalNodes T, MeasurableSigner (r u))
    (σ : ℝ) (hsc : ∀ u ∈ internalNodes T, HasScale (μ u) u.2.val (r u) σ)
    (v : Fin T → Vec d) (hv : ∀ i, ‖v i‖ ≤ 1) (k : ℕ) (θ : Vec d) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (inner ℝ θ (centeredPath (euclideanRun r v ω) k)))
        ∂(tapeLaw μ) ≤
      ENNReal.ofReal (Real.exp (σ ^ 2 * (boundaryPath T k).card * ‖θ‖ ^ 2 / 2)) := by
  classical
  unfold tapeLaw
  set P := boundaryPath T k with hP
  let g : Node T → (Node T → Ω) → ENNReal := fun u ω => ENNReal.ofReal (Real.exp
      (inner ℝ (alpha u k • θ) (centeredSum ((euclideanRun r v ω).localHistory u)) / 2))
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (inner ℝ θ (centeredPath (euclideanRun r v ω) k)))
      = 1 * ∏ u ∈ P, g u ω := by
    intro ω
    rw [one_mul, ← ENNReal.ofReal_prod_of_nonneg (fun u _ => (Real.exp_pos _).le),
      ← Real.exp_sum]
    congr 2
    unfold centeredPath
    rw [inner_smul_right, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [inner_smul_right, real_inner_smul_left]
    ring
  rw [lintegral_congr hpt]
  have hchain := pi_rank_chain_lintegral μ (fun x : Node T => x.2.val) P (fun _ => 1) g
    (fun u => ENNReal.ofReal (Real.exp (σ ^ 2 * ‖alpha u k • θ‖ ^ 2 / 2)))
    measurable_const (fun _ _ _ => rfl)
    (fun u _ => run_measurable r hr v (fun R => ENNReal.ofReal (Real.exp
      (inner ℝ (alpha u k • θ) (centeredSum (R.localHistory u)) / 2))))
    (fun u hu ω ω' h => by
      simp only [g]
      rw [hist_congr r v u (boundaryPath_internal hu) ω ω' h])
    (fun u hu ω => node_bound hT μ r v hv u (boundaryPath_internal hu)
      (fun p => Real.exp (inner ℝ (alpha u k • θ) (centeredSum p) / 2))
      (fun p => (Real.exp_pos _).le) _
      (fun x hx =>
        ⟨(local_mgf_bounds (μ u) (r u) (hr u (boundaryPath_internal hu)) σ
            (hsc u (boundaryPath_internal hu)) x hx (alpha u k • θ) 0).1,
          (local_mgf_bounds (μ u) (r u) (hr u (boundaryPath_internal hu)) σ
            (hsc u (boundaryPath_internal hu)) x hx (alpha u k • θ) 0).2.1⟩) ω)
  refine hchain.trans ?_
  simp only [lintegral_const, measure_univ, mul_one]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun u _ => (Real.exp_pos _).le), ← Real.exp_sum]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.2
  have hα := (tree_facts T).2.2 k
  calc ∑ u ∈ P, σ ^ 2 * ‖alpha u k • θ‖ ^ 2 / 2 ≤ ∑ u ∈ P, σ ^ 2 * ‖θ‖ ^ 2 / 2 := by
        apply Finset.sum_le_sum
        intro u hu
        have h1 : ‖alpha u k • θ‖ ≤ ‖θ‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα u hu).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hα u hu).2
        have h2 : ‖alpha u k • θ‖ ^ 2 ≤ ‖θ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        have : 0 ≤ σ ^ 2 := sq_nonneg σ
        nlinarith
    _ = σ ^ 2 * P.card * ‖θ‖ ^ 2 / 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma count_mgf (hT : 0 < T) (μ : Node T → Measure Ω) [∀ u, IsProbabilityMeasure (μ u)]
    (r : Node T → Signer (Vec (d + 1)) Ω) (hr : ∀ u ∈ internalNodes T, MeasurableSigner (r u))
    (σ : ℝ) (hsc : ∀ u ∈ internalNodes T, HasScale (μ u) u.2.val (r u) σ)
    (v : Fin T → Vec d) (hv : ∀ i, ‖v i‖ ≤ 1) (k : ℕ) (lam : ℝ) (hlam : 0 ≤ lam) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * countPath (euclideanRun r v ω) k)) ∂(tapeLaw μ) ≤
      ∏ u ∈ boundaryPath T k,
        ENNReal.ofReal (2 * Real.exp (σ ^ 2 * (lam * alpha u k) ^ 2)) := by
  classical
  unfold tapeLaw
  set P := boundaryPath T k with hP
  have hα := (tree_facts T).2.2 k
  let g : Node T → (Node T → Ω) → ENNReal := fun u ω => ENNReal.ofReal (Real.exp
      (lam * alpha u k * |signedCount (proposedHistory ((euclideanRun r v ω).localHistory u))|))
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (lam * countPath (euclideanRun r v ω) k))
      = 1 * ∏ u ∈ P, g u ω := by
    intro ω
    rw [one_mul, ← ENNReal.ofReal_prod_of_nonneg (fun u _ => (Real.exp_pos _).le),
      ← Real.exp_sum]
    congr 2
    unfold countPath
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    ring
  rw [lintegral_congr hpt]
  have hchain := pi_rank_chain_lintegral μ (fun x : Node T => x.2.val) P (fun _ => 1) g
    (fun u => ENNReal.ofReal (2 * Real.exp (σ ^ 2 * (lam * alpha u k) ^ 2)))
    measurable_const (fun _ _ _ => rfl)
    (fun u _ => run_measurable r hr v (fun R => ENNReal.ofReal (Real.exp
      (lam * alpha u k * |signedCount (proposedHistory (R.localHistory u))|))))
    (fun u hu ω ω' h => by
      simp only [g]
      rw [hist_congr r v u (boundaryPath_internal hu) ω ω' h])
    (fun u hu ω => by
      have hui := boundaryPath_internal hu
      refine node_bound hT μ r v hv u hui
        (fun p => Real.exp (lam * alpha u k * |signedCount (proposedHistory p)|))
        (fun p => (Real.exp_pos _).le) _ (fun x hx => ?_) ω
      set a := lam * alpha u k with ha
      have ha0 : 0 ≤ a := mul_nonneg hlam (hα u hu).1
      have h1 := local_mgf_bounds (μ u) (r u) (hr u hui) σ (hsc u hui) x hx 0 a
      have h2 := local_mgf_bounds (μ u) (r u) (hr u hui) σ (hsc u hui) x hx 0 (-a)
      have heq : (fun t => Real.exp (a * |signedCount (proposedHistory (repair u.2.val
          (signHistory (augmentedRule (r u)) t (List.ofFn x))))|)) =
          fun t => max (Real.exp (a * signedCount (signHistory (augmentedRule (r u)) t
            (List.ofFn x)))) (Real.exp (-a * signedCount (signHistory (augmentedRule (r u)) t
            (List.ofFn x)))) := by
        funext t
        rw [proposed_repair, ← Real.exp_monotone.map_max]
        congr 1
        rw [neg_mul, ← abs_eq_max_neg, abs_mul, abs_of_nonneg ha0]
      refine ⟨?_, ?_⟩
      · show Integrable (fun t => Real.exp (a * |signedCount (proposedHistory (repair u.2.val
          (signHistory (augmentedRule (r u)) t (List.ofFn x))))|)) (μ u)
        rw [heq]
        exact h1.2.2.1.sup h2.2.2.1
      · show ∫ t, Real.exp (a * |signedCount (proposedHistory (repair u.2.val
          (signHistory (augmentedRule (r u)) t (List.ofFn x))))|) ∂(μ u) ≤ _
        rw [heq]
        calc _ ≤ ∫ t, (Real.exp (a * signedCount (signHistory (augmentedRule (r u)) t
                (List.ofFn x))) + Real.exp (-a * signedCount (signHistory (augmentedRule (r u)) t
                (List.ofFn x)))) ∂(μ u) := by
              apply integral_mono (h1.2.2.1.sup h2.2.2.1) (h1.2.2.1.add h2.2.2.1)
              intro t
              exact max_le_add_of_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
          _ = _ + _ := integral_add h1.2.2.1 h2.2.2.1
          _ ≤ Real.exp (σ ^ 2 * a ^ 2) + Real.exp (σ ^ 2 * (-a) ^ 2) := add_le_add h1.2.2.2 h2.2.2.2
          _ = 2 * Real.exp (σ ^ 2 * a ^ 2) := by rw [neg_sq]; ring)
  refine hchain.trans ?_
  simp only [lintegral_const, measure_univ, mul_one, le_refl]

lemma two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h2 n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]

lemma count_tail (hT : 0 < T) (μ : Node T → Measure Ω) [∀ u, IsProbabilityMeasure (μ u)]
    (r : Node T → Signer (Vec (d + 1)) Ω) (hr : ∀ u ∈ internalNodes T, MeasurableSigner (r u))
    (σ : ℝ) (hσ : 0 < σ) (hsc : ∀ u ∈ internalNodes T, HasScale (μ u) u.2.val (r u) σ)
    (v : Fin T → Vec d) (hv : ∀ i, ‖v i‖ ≤ 1) (k : ℕ) (hh : 0 < height T) (s : ℝ) (hs : 0 < s) :
    (tapeLaw μ) {ω | countPath (euclideanRun r v ω) k >
      2 * σ * Real.sqrt ((height T : ℝ) * (height T + s))} ≤ ENNReal.ofReal (Real.exp (-s)) := by
  classical
  set h : ℝ := (height T : ℝ) with hhdef
  have hpos : 0 < h := by simp [h, hh]
  set X := h * (h + s) with hX
  have hXpos : 0 < X := by positivity
  set t := 2 * σ * Real.sqrt X with ht
  set lam := Real.sqrt X / (σ * h) with hlam
  have hlam0 : 0 ≤ lam := by positivity
  have hsq : Real.sqrt X ^ 2 = X := Real.sq_sqrt hXpos.le
  have e1 : σ ^ 2 * lam ^ 2 * h = h + s := by
    rw [hlam, div_pow, hsq, hX]; field_simp
  have e2 : lam * t = 2 * (h + s) := by
    have : lam * t = 2 * Real.sqrt X ^ 2 / h := by
      rw [hlam, ht]; field_simp
    rw [this, hsq, hX]; field_simp
  have hcard := (tree_facts T).2.1 k
  have hα := (tree_facts T).2.2 k
  have hsub : {ω | countPath (euclideanRun r v ω) k > t} ⊆
      {ω | ENNReal.ofReal (Real.exp (lam * t)) ≤
        ENNReal.ofReal (Real.exp (lam * countPath (euclideanRun r v ω) k))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left hω.le hlam0))
  have hmeasf : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp
      (lam * countPath (euclideanRun r v ω) k))) (tapeLaw μ) :=
    (run_measurable r hr v (fun R => ENNReal.ofReal (Real.exp (lam * countPath R k)))).aemeasurable
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hmeasf
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).trans ?_)
  refine (ENNReal.div_le_div_right (count_mgf hT μ r hr σ hsc v hv k lam hlam0) _).trans ?_
  rw [← ENNReal.ofReal_prod_of_nonneg (fun u _ => by positivity),
    ← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, div_le_iff₀ (Real.exp_pos _),
    ← Real.exp_add]
  set P := boundaryPath T k
  have hsum : ∑ u ∈ P, σ ^ 2 * (lam * alpha u k) ^ 2 ≤ σ ^ 2 * lam ^ 2 * h := by
    calc ∑ u ∈ P, σ ^ 2 * (lam * alpha u k) ^ 2 ≤ ∑ u ∈ P, σ ^ 2 * lam ^ 2 := by
          apply Finset.sum_le_sum
          intro u hu
          have : alpha u k ^ 2 ≤ 1 := by
            have := (hα u hu); nlinarith
          have : 0 ≤ σ ^ 2 * lam ^ 2 := by positivity
          rw [mul_pow]; nlinarith
      _ = σ ^ 2 * lam ^ 2 * P.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ σ ^ 2 * lam ^ 2 * h := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          simp only [h]; exact_mod_cast hcard
  calc (2 : ℝ) ^ P.card * Real.exp (∑ u ∈ P, σ ^ 2 * (lam * alpha u k) ^ 2)
      ≤ Real.exp (height T) * Real.exp (σ ^ 2 * lam ^ 2 * h) := by
        apply mul_le_mul _ (Real.exp_le_exp.2 hsum) (Real.exp_pos _).le (Real.exp_pos _).le
        exact (pow_le_pow_right₀ (by norm_num) hcard).trans (two_pow_le_exp _)
    _ = Real.exp (-s + lam * t) := by
        rw [← Real.exp_add, e1, e2]; congr 1; simp only [h]; ring

lemma vec_tail (hT : 0 < T) (μ : Node T → Measure Ω) [∀ u, IsProbabilityMeasure (μ u)]
    (r : Node T → Signer (Vec (d + 1)) Ω) (hr : ∀ u ∈ internalNodes T, MeasurableSigner (r u))
    (σ : ℝ) (hσ : 0 < σ) (hsc : ∀ u ∈ internalNodes T, HasScale (μ u) u.2.val (r u) σ)
    (v : Fin T → Vec d) (hv : ∀ i, ‖v i‖ ≤ 1) (k : ℕ) (hh : 0 < height T) (s : ℝ) (hs : 0 < s) :
    (tapeLaw μ) {ω | ‖centeredPath (euclideanRun r v ω) k‖ >
      2 * σ * Real.sqrt ((height T : ℝ) * (d + s))} ≤ ENNReal.ofReal (Real.exp (-s)) := by
  have : IsProbabilityMeasure (tapeLaw μ) := by unfold tapeLaw; infer_instance
  set h : ℝ := (height T : ℝ) with hhdef
  have hpos : 0 < h := by simp [h, hh]
  set K := σ * Real.sqrt h with hK
  have hKpos : 0 < K := by positivity
  have hcard := (tree_facts T).2.1 k
  have hmgf : ∀ θ : Vec d, ∫⁻ ω, ENNReal.ofReal (Real.exp (inner ℝ θ
      (centeredPath (euclideanRun r v ω) k))) ∂(tapeLaw μ) ≤
      ENNReal.ofReal (Real.exp (K ^ 2 * ‖θ‖ ^ 2 / 2)) := by
    intro θ
    refine (vec_mgf hT μ r hr σ hsc v hv k θ).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    rw [hK, mul_pow, Real.sq_sqrt hpos.le]
    have hc : ((boundaryPath T k).card : ℝ) ≤ h := by simp only [h]; exact_mod_cast hcard
    have : 0 ≤ σ ^ 2 * ‖θ‖ ^ 2 := by positivity
    nlinarith
  have := gaussian_vector_tail (tapeLaw μ) (fun ω => centeredPath (euclideanRun r v ω) k)
    (run_measurable r hr v (fun R => centeredPath R k)) K hKpos hmgf s hs
  have heq : 2 * σ * Real.sqrt (h * (d + s)) = 2 * K * Real.sqrt (d + s) := by
    rw [hK, Real.sqrt_mul hpos.le]; ring
  simp only [gt_iff_lt, heq]
  exact this

end OnlineSteinitz.Reduction.MileAux

open OnlineSteinitz.Reduction OnlineSteinitz.Reduction.MileAux

theorem solution : ∃ C : ℝ, 0 < C ∧
    ∀ (T d : ℕ), 0 < T → 0 < d →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Node T → Measure Ω)
      [∀ u, IsProbabilityMeasure (μ u)] (r : Node T → Signer (Vec (d + 1)) Ω),
    (∀ u ∈ internalNodes T, MeasurableSigner (r u)) →
    ∀ sigma : ℝ, 1 ≤ sigma →
    (∀ u ∈ internalNodes T, HasScale (μ u) u.2.val (r u) sigma) →
    ∀ v : Fin T → Vec d, (∀ i, ‖v i‖ ≤ 1) →
    ∀ k : ℕ, k ≤ T → ∀ s : ℝ, 0 < s →
      (tapeLaw μ) {ω | ‖centeredPath (euclideanRun r v ω) k‖ >
        C * sigma * Real.sqrt ((height T : ℝ) * (d + s))} ≤ ENNReal.ofReal (Real.exp (-s)) ∧
      (tapeLaw μ) {ω | countPath (euclideanRun r v ω) k >
        C * sigma * Real.sqrt ((height T : ℝ) * (height T + s))} ≤
          ENNReal.ofReal (Real.exp (-s)) := by
  refine ⟨2, by norm_num, ?_⟩
  intro T d hT _ Ω _ μ _ r hr σ hσ hsc v hv k _ s hs
  have hσ0 : 0 < σ := by linarith
  rcases Nat.eq_zero_or_pos (height T) with hh | hh
  · -- the boundary path is empty
    have hP : boundaryPath T k = ∅ := by
      have := (tree_facts T).2.1 k
      rw [hh] at this
      exact Finset.card_eq_zero.1 (Nat.le_zero.1 this)
    constructor
    · have : {ω | ‖centeredPath (euclideanRun r v ω) k‖ >
          2 * σ * Real.sqrt ((height T : ℝ) * (d + s))} = ∅ := by
        ext ω
        simp [centeredPath, hP, hh]
      rw [this, measure_empty]; exact bot_le
    · have : {ω | countPath (euclideanRun r v ω) k >
          2 * σ * Real.sqrt ((height T : ℝ) * (height T + s))} = ∅ := by
        ext ω
        simp [countPath, hP, hh]
      rw [this, measure_empty]; exact bot_le
  · exact ⟨vec_tail hT μ r hr σ hσ0 hsc v hv k hh s hs,
      count_tail hT μ r hr σ hσ0 hsc v hv k hh s hs⟩
