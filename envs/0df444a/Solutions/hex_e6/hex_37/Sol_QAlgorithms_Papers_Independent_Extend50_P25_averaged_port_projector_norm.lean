-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P25.averaged_port_projector_norm
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T15:28:37.974076+00:00
-- url     : https://prove2.me/submissions/f5fd90e8-0c3c-4c89-8e66-f735b7e710d0

import Definitions.hex_07.hex_d4.Def_QAlgorithms_Papers_Independent_Extend50_P25

noncomputable section

open QAlgorithms.Papers.Independent.Extend50.P25
open scoped BigOperators Matrix Matrix.Norms.L2Operator

private abbrev PortIndex (d N : ℕ) := Fin d × Ports d N

private def compatible {d N : ℕ} (i : Fin N) (x y : PortIndex d N) : Prop :=
  x.1 = x.2 i ∧ y.1 = y.2 i ∧ ∀ j, j ≠ i → x.2 j = y.2 j

private instance {d N : ℕ} (i : Fin N) (x y : PortIndex d N) :
    Decidable (compatible i x y) := Classical.propDecidable _

private def matchingCount {d N : ℕ} (x : PortIndex d N) : ℝ := by
  classical
  exact ∑ i : Fin N, if x.1 = x.2 i then 1 else 0

private def incidenceSum (d N : ℕ) : Matrix (PortIndex d N) (PortIndex d N) ℝ := by
  classical
  exact fun x y => ∑ i : Fin N, if compatible i x y then 1 else 0

private theorem one_le_matchingCount {d N : ℕ} {x : PortIndex d N} {i : Fin N}
    (hi : x.1 = x.2 i) : 1 ≤ matchingCount x := by
  classical
  unfold matchingCount
  simpa [hi] using
    (Finset.single_le_sum (f := fun j : Fin N => if x.1 = x.2 j then (1 : ℝ) else 0)
      (fun _ _ => by split <;> norm_num) (Finset.mem_univ i))

private theorem sum_matchingCount_update {d N : ℕ} (s : Ports d N) (i : Fin N)
    (hN : 1 ≤ N) :
    ∑ a : Fin d, matchingCount (a, Function.update s i a) = (N : ℝ) + d - 1 := by
  classical
  unfold matchingCount
  rw [Finset.sum_comm]
  have hterm (j : Fin N) :
      (∑ a : Fin d, if a = Function.update s i a j then (1 : ℝ) else 0) =
        if j = i then (d : ℝ) else 1 := by
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  simp only [hterm]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) (fun j hj =>
    if_neg (Finset.ne_of_mem_erase hj))]
  simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  rw [Nat.cast_sub hN]
  push_cast
  ring

private theorem sum_compatible_matchingCount {d N : ℕ} (x : PortIndex d N)
    (i : Fin N) (hN : 1 ≤ N) :
    (∑ y : PortIndex d N, (if compatible i x y then (1 : ℝ) else 0) * matchingCount y) =
      if x.1 = x.2 i then (N : ℝ) + d - 1 else 0 := by
  classical
  by_cases hx : x.1 = x.2 i
  · rw [if_pos hx]
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    rw [← sum_matchingCount_update x.2 i hN]
    apply Finset.sum_bij (fun y _ => y.1)
    · simp
    · intro y hy z hz h
      have hy' := (Finset.mem_filter.mp hy).2
      have hz' := (Finset.mem_filter.mp hz).2
      apply Prod.ext h
      funext j
      by_cases hj : j = i
      · subst j
        exact hy'.2.1.symm.trans (h.trans hz'.2.1)
      · exact (hy'.2.2 j hj).symm.trans (hz'.2.2 j hj)
    · intro a _
      refine ⟨(a, Function.update x.2 i a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      refine ⟨hx, ?_, ?_⟩
      · change a = Function.update x.2 i a i
        simp
      · intro j hj
        exact (Function.update_of_ne hj a x.2).symm
    · intro y hy
      congr 1
      have hy' := (Finset.mem_filter.mp hy).2
      apply Prod.ext
      · rfl
      · change y.2 = Function.update x.2 i y.1
        funext j
        by_cases hj : j = i
        · subst j
          simpa using hy'.2.1.symm
        · rw [Function.update_of_ne hj]
          exact (hy'.2.2 j hj).symm
  · simp [compatible, hx]

private theorem incidence_weight {d N : ℕ} (hN : 1 ≤ N) (x : PortIndex d N) :
    ∑ y, incidenceSum d N x y * matchingCount y = ((N : ℝ) + d - 1) * matchingCount x := by
  classical
  simp only [incidenceSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [sum_compatible_matchingCount x _ hN]
  unfold matchingCount
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by split <;> simp_all

private theorem incidence_nonneg {d N : ℕ} (x y : PortIndex d N) : 0 ≤ incidenceSum d N x y := by
  classical
  exact Finset.sum_nonneg fun _ _ => by split <;> norm_num

private theorem incidence_positiveWeight {d N : ℕ} (hN : 1 ≤ N) (x : PortIndex d N) :
    ∑ y, incidenceSum d N x y * max 1 (matchingCount y) ≤
      ((N : ℝ) + d - 1) * max 1 (matchingCount x) := by
  classical
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hr : 0 ≤ (N : ℝ) + d - 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  calc
    _ = ∑ y, incidenceSum d N x y * matchingCount y := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : 1 ≤ matchingCount y
      · rw [max_eq_right hy]
      · have hz : incidenceSum d N x y = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          exact if_neg (fun hc => hy (one_le_matchingCount hc.2.1))
        rw [hz, zero_mul, zero_mul]
    _ = _ := incidence_weight hN x
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right ..) hr

/-- A positive weight that contracts under the entrywise absolute values bounds the
Euclidean operator norm of a Hermitian matrix. -/
private theorem norm_le_of_weight {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (A : Matrix α α ℂ) (hA : IsSelfAdjoint A) (w : α → ℝ) (hw : ∀ x, 0 < w x)
    (r : ℝ) (hr : 0 ≤ r) (hrow : ∀ x, ∑ y, ‖A x y‖ * w y ≤ r * w x) : ‖A‖ ≤ r := by
  classical
  have hs : spectralRadius ℂ A ≤ ENNReal.ofReal r := by
    unfold spectralRadius
    refine iSup₂_le fun z hz => ?_
    rw [ENNReal.coe_nnreal_eq]
    apply ENNReal.ofReal_le_ofReal
    rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
    obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
    obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ (fun y => ‖v y‖ / w y)
      Finset.univ_nonempty
    let q := ‖v x‖ / w x
    have hle (y : α) : ‖v y‖ ≤ q * w y := (div_le_iff₀ (hw y)).mp (hx y (Finset.mem_univ y))
    have hq : 0 ≤ q := div_nonneg (norm_nonneg _) (hw x).le
    have hxpos : 0 < ‖v x‖ := by
      by_contra! hn
      have hqzero : q = 0 := by
        exact div_eq_zero_iff.mpr (Or.inl (le_antisymm hn (norm_nonneg _)))
      apply (Module.End.hasEigenvector_iff.mp hv).2
      funext y
      exact norm_le_zero_iff.mp (by simpa [hqzero] using hle y)
    have he : ∑ y, A x y * v y = z * v x := congrFun hv.apply_eq_smul x
    have hnorm := calc
      ‖z‖ * ‖v x‖ = ‖∑ y, A x y * v y‖ := by rw [he, norm_mul]
      _ ≤ ∑ y, ‖A x y * v y‖ := norm_sum_le _ _
      _ ≤ ∑ y, q * (‖A x y‖ * w y) := by
        apply Finset.sum_le_sum
        intro y _
        rw [norm_mul, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hle y) (norm_nonneg _)
      _ = q * ∑ y, ‖A x y‖ * w y := (Finset.mul_sum ..).symm
      _ ≤ q * (r * w x) := mul_le_mul_of_nonneg_left (hrow x) hq
      _ = r * ‖v x‖ := by rw [mul_left_comm, div_mul_cancel₀ _ (hw x).ne']
    exact le_of_mul_le_mul_right hnorm hxpos
  rw [hA.spectralRadius_eq_nnnorm, ENNReal.coe_nnreal_eq] at hs
  exact (ENNReal.ofReal_le_ofReal_iff hr).mp hs

theorem solution (d N : ℕ) (hd : 1 ≤ d) (hN : 1 ≤ N) :
    portOperatorNorm ((N : ℂ)⁻¹ • ∑ i : Fin N, portProjector d N i) =
      ((N : ℝ) + (d : ℝ) - 1) / ((d : ℝ) * (N : ℝ)) := by
  classical
  let : DecidableEq (PortIndex d N) := Classical.decEq _
  let a : Fin d := ⟨0, by omega⟩
  let : Nonempty (PortIndex d N) := ⟨(a, fun _ => a)⟩
  let A : Matrix (PortIndex d N) (PortIndex d N) ℂ :=
    fun x y => (incidenceSum d N x y : ℂ)
  let r : ℝ := (N : ℝ) + d - 1
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hA : IsSelfAdjoint A := by
    change star A = A
    rw [Matrix.star_eq_conjTranspose]
    ext x y
    change star (incidenceSum d N y x : ℂ) = (incidenceSum d N x y : ℂ)
    simp only [Complex.star_def, Complex.conj_ofReal, incidenceSum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hc : compatible i y x ↔ compatible i x y :=
      ⟨fun h => ⟨h.2.1, h.1, fun j hj => (h.2.2 j hj).symm⟩,
       fun h => ⟨h.2.1, h.1, fun j hj => (h.2.2 j hj).symm⟩⟩
    simp [hc]
  have hupper : ‖A‖ ≤ r := by
    apply norm_le_of_weight A hA (fun x => max 1 (matchingCount x))
      (fun _ => zero_lt_one.trans_le (le_max_left ..)) r hr
    intro x
    simpa only [A, Complex.norm_of_nonneg (incidence_nonneg _ _)] using incidence_positiveWeight hN x
  let v : PortIndex d N → ℂ := fun x => matchingCount x
  let u : EuclideanSpace ℂ (PortIndex d N) := WithLp.toLp 2 v
  have hu : u ≠ 0 := by
    intro h
    have hz := congrArg (fun w : EuclideanSpace ℂ (PortIndex d N) => w.ofLp (a, fun _ => a)) h
    change (matchingCount (a, fun _ => a) : ℂ) = 0 at hz
    have := one_le_matchingCount (x := (a, fun _ => a)) (i := (⟨0, by omega⟩ : Fin N)) rfl
    exact (ne_of_gt (zero_lt_one.trans_le this)) (by exact_mod_cast hz)
  have he : A.mulVec v = (r : ℂ) • v := by
    funext x
    change (∑ y, (incidenceSum d N x y : ℂ) * (matchingCount y : ℂ)) =
      (r : ℂ) * (matchingCount x : ℂ)
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using
      congrArg Complex.ofReal (incidence_weight hN x)
  have hlower : r ≤ ‖A‖ := by
    have h := Matrix.l2_opNorm_mulVec A u
    change ‖WithLp.toLp 2 (A.mulVec v)‖ ≤ ‖A‖ * ‖u‖ at h
    rw [he] at h
    change ‖(r : ℂ) • u‖ ≤ ‖A‖ * ‖u‖ at h
    rw [norm_smul, Complex.norm_of_nonneg hr] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hu)
  have hnorm : ‖A‖ = r := le_antisymm hupper hlower
  have hscale : ((N : ℂ)⁻¹ • ∑ i : Fin N, portProjector d N i) =
      (((d : ℂ) * (N : ℂ))⁻¹ : ℂ) • A := by
    ext x y
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    change (N : ℂ)⁻¹ * ∑ i : Fin N, portProjector d N i x y =
      ((d : ℂ) * (N : ℂ))⁻¹ * (incidenceSum d N x y : ℂ)
    simp only [incidenceSum, Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold portProjector
    by_cases h : compatible i x y
    · have hp := h
      unfold compatible at hp
      simp only [if_pos h, if_pos hp, Complex.ofReal_one, mul_one]
      exact (mul_inv_rev _ _).symm
    · have hp := h
      unfold compatible at hp
      simp only [if_neg h, if_neg hp, Complex.ofReal_zero, mul_zero]
  rw [hscale]
  unfold portOperatorNorm
  rw [Matrix.cstar_norm_def] at hnorm
  rw [map_smul, norm_smul, hnorm]
  simp only [norm_inv, norm_mul, Complex.norm_natCast, r, div_eq_inv_mul]
