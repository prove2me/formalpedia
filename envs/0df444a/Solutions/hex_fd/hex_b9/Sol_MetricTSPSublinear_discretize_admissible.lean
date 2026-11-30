-- Prove2me | solution 1 for MetricTSPSublinear.discretize_admissible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:10:54.734837+00:00
-- url     : https://prove2.me/submissions/39c0e536-e01c-4094-a4e1-e25495d1cde1

import Definitions.hex_99.hex_35.Def_MTSPR_MATH3

open scoped Classical

theorem solution {n : ℕ} (T : MTSP814.RTree (Fin n)) (d : Fin n → Fin n → ℝ) (F : Finset (Fin n))
    (o : Fin n) (lam r σ : ℝ) (hσ : 0 < σ) (t : Fin n → ℝ)
    (ht : MTSP811.AdmissibleR T d F o lam r t) :
    MTSP811.AdmissibleR T d F o lam r (fun x => σ * (MTSP811.discretize σ t x : ℝ)) := by
  obtain ⟨hsupp, hbd, hdom, hout, hdepth⟩ := ht
  set t' : Fin n → ℝ := fun x => σ * (MTSP811.discretize σ t x : ℝ) with ht'
  have hnn : ∀ x, 0 ≤ t' x := fun x => mul_nonneg hσ.le (Nat.cast_nonneg _)
  have hle : ∀ x, 0 ≤ t x → t' x ≤ t x := by
    intro x hx
    have h1 : (MTSP811.discretize σ t x : ℝ) ≤ t x / σ := Nat.floor_le (div_nonneg hx hσ.le)
    have h2 := mul_le_mul_of_nonneg_left h1 hσ.le
    rwa [mul_div_cancel₀ _ hσ.ne'] at h2
  -- on tree edges (non-root) the rounded weight is between 0 and t
  have hedge : ∀ x, x ≠ T.root → 0 ≤ t' x ∧ t' x ≤ t x := fun x hx => ⟨hnn x, hle x (hbd x hx).1⟩
  have hdist : ∀ u v, MTSP811.distR T t' u v ≤ MTSP811.distR T t u v := by
    intro u v
    unfold MTSP811.distR
    refine Finset.sum_le_sum fun x hx => ?_
    have hxr : x ≠ T.root := by
      rcases Finset.mem_symmDiff.mp hx with ⟨h, -⟩ | ⟨h, -⟩ <;> exact (MTSP814.RTree.mem_anc.mp h).1
    exact (hedge x hxr).2
  refine ⟨fun x hx => ?_, fun x hx => ⟨hnn x, (hedge x hx).2.trans (hbd x hx).2⟩,
    fun u hu v hv => (hdist u v).trans (hdom u hu v hv),
    fun v hv x hx => (hdist v o).trans (hout v hv x hx),
    fun v hv => (hdist v o).trans (hdepth v hv)⟩
  show σ * (MTSP811.discretize σ t x : ℝ) = 0
  simp [MTSP811.discretize, hsupp x hx]
