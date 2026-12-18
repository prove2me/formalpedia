-- Prove2me | solution 1 for InterdepComplexity.proposition_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T00:25:43.942567+00:00
-- url     : https://prove2.me/submissions/130c767f-7cd9-4366-9cd8-fc8dc3610efb

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model

set_option autoImplicit false

namespace InterdepComplexity.P42

variable {n k : ℕ}

theorem tp_le_one (σ : SignalOrders n k) {x : AllocRule n k} (hx : x ∈ truthfulPolytope σ)
    (i : Fin n) (s : Profile n k) : x i s ≤ 1 := by
  have h := hx.2.1 s
  rw [← h]
  exact Finset.single_le_sum (f := fun j => x j s) (fun j _ => hx.1 j s) (Finset.mem_univ i)

theorem tp_convex (σ : SignalOrders n k) : Convex ℝ (truthfulPolytope σ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i s => ?_, fun s => ?_, fun i r t t' h => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hx.1 i s; have := hy.1 i s; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2.1 s, hy.2.1 s]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hx.2.2 i r t t' h; have := hy.2.2 i r t t' h
    nlinarith

theorem cont_apply (i : Fin n) (s : Profile n k) : Continuous (fun x : AllocRule n k => x i s) :=
  (continuous_apply s).comp (continuous_apply i)

theorem tp_closed (σ : SignalOrders n k) : IsClosed (truthfulPolytope σ) := by
  have e : truthfulPolytope σ = (⋂ i, ⋂ s, {x : AllocRule n k | 0 ≤ x i s}) ∩
      (⋂ s, {x : AllocRule n k | ∑ i, x i s = 1}) ∩
      (⋂ i, ⋂ r, ⋂ t, ⋂ t', ⋂ (_ : σ i r t t'),
        {x : AllocRule n k | x i (join i t r) ≤ x i (join i t' r)}) := by
    ext x; simp [truthfulPolytope, IsMonotoneFor, and_assoc]
  rw [e]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_iInter fun i => isClosed_iInter fun s =>
      isClosed_le continuous_const (cont_apply i s)
  · exact isClosed_iInter fun s =>
      isClosed_eq (continuous_finsetSum _ fun i _ => cont_apply i s) continuous_const
  · exact isClosed_iInter fun i => isClosed_iInter fun r => isClosed_iInter fun t =>
      isClosed_iInter fun t' => isClosed_iInter fun _ =>
        isClosed_le (cont_apply _ _) (cont_apply _ _)

theorem tp_compact (σ : SignalOrders n k) : IsCompact (truthfulPolytope σ) := by
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin n =>
      Set.pi Set.univ fun _ : Profile n k => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hK.of_isClosed_subset (tp_closed σ) ?_
  intro x hx
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  exact fun i s => ⟨hx.1 i s, tp_le_one σ hx i s⟩

theorem det_finite (σ : SignalOrders n k) : (detTruthful σ).Finite := by
  apply (Set.finite_range (fun f : Fin n → Profile n k → Bool =>
    (fun i s => if f i s then (1 : ℝ) else 0 : AllocRule n k))).subset
  intro x hx
  refine ⟨fun i s => decide (x i s = 1), ?_⟩
  funext i s
  rcases hx.2 i s with h | h
  · simp [h]
  · simp [h]

end InterdepComplexity.P42

open InterdepComplexity InterdepComplexity.P42 in
theorem solution {n k : ℕ} (σ : SignalOrders n k)
    (h : HasIntegralVertices (truthfulPolytope σ)) :
    truthfulPolytope σ ⊆ convexHull ℝ (detTruthful σ) := by
  have hsub : (truthfulPolytope σ).extremePoints ℝ ⊆ detTruthful σ := by
    intro x hx
    have hxT := extremePoints_subset hx
    refine ⟨hxT, fun i s => ?_⟩
    obtain ⟨z, hz⟩ := h x hx i s
    have h0 := hxT.1 i s
    have h1 := tp_le_one σ hxT i s
    rw [hz] at h0 h1
    have h0' : (0 : ℤ) ≤ z := by exact_mod_cast h0
    have h1' : z ≤ 1 := by exact_mod_cast h1
    rcases (show z = 0 ∨ z = 1 by omega) with e | e
    · left; rw [hz, e]; simp
    · right; rw [hz, e]; simp
  calc truthfulPolytope σ
      = closure (convexHull ℝ ((truthfulPolytope σ).extremePoints ℝ)) :=
        (closure_convexHull_extremePoints (tp_compact σ) (tp_convex σ)).symm
    _ ⊆ closure (convexHull ℝ (detTruthful σ)) := closure_mono (convexHull_mono hsub)
    _ = convexHull ℝ (detTruthful σ) := (det_finite σ).isCompact_convexHull (𝕜 := ℝ) |>.isClosed.closure_eq
