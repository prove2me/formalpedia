-- Prove2me | solution 1 for FoundationsRL.LSVI.lemma_25
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:40:19.70237+00:00
-- url     : https://prove2.me/submissions/f4de050f-1f1d-4839-83fd-91b776781aa1

import Mathlib
import Definitions.hex_a8.hex_48.Def_FoundationsRL_LSVI_EpisodicMDP
import Definitions.hex_dd.hex_0b.Def_FoundationsRL_LSVI_IsLowRank

open MeasureTheory
open FoundationsRL.LSVI

theorem L25_backup_linear {S A : Type*} [Countable S] {d H : ℕ}
    (M : EpisodicMDP S A) (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (hM : IsLowRank M H ϕ)
    (h : ℕ) (hh : h ∈ Finset.Icc 1 H) (V : S → ℝ)
    (hV : ∀ s a, Summable fun s' => (M.P h s a s').toReal * V s') :
    ∃ θ : EuclideanSpace ℝ (Fin d), ∀ s a, M.backup h V s a = inner ℝ (ϕ s a) θ := by
  obtain ⟨mu, w, hf⟩ := hM.factor
  obtain ⟨hP, hr, -, -, -⟩ := hf h hh
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ (Set.range (fun p : S × A => ϕ p.1 p.2)) with hW
  have hsumW : ∀ v ∈ W, Summable fun s' => inner ℝ v (mu h s') * V s' := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨s, a⟩, rfl⟩ := hx
      simpa [hP] using hV s a
    | zero => simp
    | add x y _ _ hx hy =>
      simpa [inner_add_left, add_mul] using hx.add hy
    | smul c x _ hx =>
      simpa [real_inner_smul_left, mul_assoc] using hx.mul_left c
  let L : W →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑' s', inner ℝ (v : EuclideanSpace ℝ (Fin d)) (mu h s') * V s'
      map_add' := by
        intro x y
        simp only [Submodule.coe_add, inner_add_left, add_mul]
        exact (hsumW _ x.2).tsum_add (hsumW _ y.2)
      map_smul' := by
        intro c x
        simp only [Submodule.coe_smul, real_inner_smul_left, mul_assoc, RingHom.id_apply,
          smul_eq_mul]
        exact tsum_mul_left }
  obtain ⟨g, hg⟩ := LinearMap.exists_extend L
  set θ₀ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
    (LinearMap.toContinuousLinearMap g) with hθ₀
  refine ⟨w h + θ₀, fun s a => ?_⟩
  have hmem : ϕ s a ∈ W := Submodule.subset_span ⟨(s, a), rfl⟩
  have hgx : g (ϕ s a) = ∑' s', inner ℝ (ϕ s a) (mu h s') * V s' := by
    have := congrArg (fun f => f ⟨ϕ s a, hmem⟩) hg
    simpa [L] using this
  have h1 : inner ℝ θ₀ (ϕ s a) = g (ϕ s a) := by
    rw [hθ₀, InnerProductSpace.toDual_symm_apply]; rfl
  unfold EpisodicMDP.backup
  rw [inner_add_right, hr, real_inner_comm θ₀, h1, hgx]
  congr 1
  exact tsum_congr fun s' => by rw [hP]

theorem L25_backup_explicit {S A : Type*} [Countable S] {d H : ℕ}
    (M : EpisodicMDP S A) (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (hM : IsLowRank M H ϕ)
    (h : ℕ) (hh : h ∈ Finset.Icc 1 H) (V : S → ℝ) (hV : ∀ s, V s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ θ : EuclideanSpace ℝ (Fin d), (∀ s a, M.backup h V s a = inner ℝ (ϕ s a) θ) ∧
      ‖θ‖ ≤ 2 * Real.sqrt d := by
  obtain ⟨mu, w, hf⟩ := hM.factor
  obtain ⟨hP, hr, hw, hs, hn⟩ := hf h hh
  have hsj : ∀ j, Summable fun s' => mu h s' j * V s' := fun j =>
    (hs j).of_norm_bounded fun s' => by
      rw [Real.norm_eq_abs, abs_mul]
      have := hV s'
      have h0 : |V s'| ≤ 1 := abs_le.2 ⟨by linarith [this.1], this.2⟩
      nlinarith [abs_nonneg (mu h s' j)]
  set v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j => ∑' s', mu h s' j * V s') with hv
  refine ⟨w h + v, fun s a => ?_, ?_⟩
  · unfold EpisodicMDP.backup
    rw [inner_add_right, hr]
    congr 1
    have e1 : ∀ s', (M.P h s a s').toReal * V s' =
        ∑ j, (ϕ s a).ofLp j * (mu h s' j * V s') := by
      intro s'
      rw [hP, PiLp.inner_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [real_inner_eq_re_inner, mul_comm, mul_assoc]
      simp [mul_comm, mul_assoc]
      ring
    rw [tsum_congr e1, Summable.tsum_finsetSum (fun j _ => (hsj j).mul_left _),
      PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tsum_mul_left]
    simp [hv, mul_comm]
  · calc ‖w h + v‖ ≤ ‖w h‖ + ‖v‖ := norm_add_le _ _
      _ ≤ Real.sqrt d + Real.sqrt d := by
        refine add_le_add hw (le_trans ?_ hn)
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        apply Real.sqrt_le_sqrt
        apply Finset.sum_le_sum
        intro j _
        have hb : |∑' s', mu h s' j * V s'| ≤ ∑' s', |mu h s' j| := by
          have hsn : Summable fun s' => ‖mu h s' j * V s'‖ :=
            (hs j).of_nonneg_of_le (fun _ => norm_nonneg _) fun s' => by
              rw [Real.norm_eq_abs, abs_mul]
              have := hV s'
              have h0 : |V s'| ≤ 1 := abs_le.2 ⟨by linarith [this.1], this.2⟩
              nlinarith [abs_nonneg (mu h s' j)]
          refine (norm_tsum_le_tsum_norm hsn).trans ?_
          refine Summable.tsum_le_tsum (fun s' => ?_) hsn (hs j)
          rw [Real.norm_eq_abs, abs_mul]
          have := hV s'
          have h0 : |V s'| ≤ 1 := abs_le.2 ⟨by linarith [this.1], this.2⟩
          nlinarith [abs_nonneg (mu h s' j)]
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        simp only [hv, Real.norm_eq_abs]
        exact hb.trans (le_abs_self _)
      _ = 2 * Real.sqrt d := by ring

theorem solution {S A : Type*} [Countable S] [MeasurableSpace A] {d H : ℕ}
    (M : EpisodicMDP S A) (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (hM : IsLowRank M H ϕ) :
    (∀ h ∈ Finset.Icc 1 H, ∀ Q : S → A → ℝ, (∀ s', BddAbove (Set.range (Q s'))) →
      (∀ s a, Summable fun s' => (M.P h s a s').toReal * ⨆ a', Q s' a') →
      ∃ θ : EuclideanSpace ℝ (Fin d), ∀ s a, M.bellman h Q s a = inner ℝ (ϕ s a) θ) ∧
    (∀ π : EpisodicMDP.MarkovPolicy S A, ∀ h ∈ Finset.Icc 1 H,
      ∃ θ : EuclideanSpace ℝ (Fin d), ∀ s a, M.Qpi H π h s a = inner ℝ (ϕ s a) θ) ∧
    (∀ h ∈ Finset.Icc 1 H, ∀ Q : S → A → ℝ, (∀ s a, Q s a ∈ Set.Icc (0 : ℝ) 1) →
      ∃ θ : EuclideanSpace ℝ (Fin d),
        (∀ s a, M.bellman h Q s a = inner ℝ (ϕ s a) θ) ∧ ‖θ‖ ≤ 2 * Real.sqrt d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h hh Q _ hsum
    exact L25_backup_linear M ϕ hM h hh _ hsum
  · intro π

    have key : ∀ k h, 1 ≤ h → H < h + k → ∃ C, ∀ s a, |M.Qpi H π h s a| ≤ C := by
      intro k
      induction k with
      | zero =>
        intro h _ hk
        refine ⟨0, fun s a => ?_⟩
        rw [EpisodicMDP.Qpi, if_neg (by omega)]; simp
      | succ k ih =>
        intro h h1 hk
        by_cases hH : H < h
        · refine ⟨0, fun s a => ?_⟩
          rw [EpisodicMDP.Qpi, if_neg (by omega)]; simp
        push Not at hH
        obtain ⟨C, hC⟩ := ih (h + 1) (by omega) (by omega)
        set V : S → ℝ := fun s' => ∫ a', M.Qpi H π (h + 1) s' a' ∂((π (h + 1) s' :
          ProbabilityMeasure A) : Measure A) with hVdef
        have hVb : ∀ s', |V s'| ≤ C := by
          intro s'
          have := norm_integral_le_of_norm_le_const (μ := ((π (h + 1) s' :
            ProbabilityMeasure A) : Measure A)) (f := fun a' => M.Qpi H π (h + 1) s' a')
            (C := C) (Filter.Eventually.of_forall fun a' => by
              rw [Real.norm_eq_abs]; exact hC s' a')
          simpa [Real.norm_eq_abs] using this
        have hsum : ∀ s a, Summable fun s' => (M.P h s a s').toReal * V s' := by
          intro s a
          refine (ENNReal.summable_toReal (M.P h s a).tsum_coe_ne_top |>.mul_right C)
            |>.of_norm_bounded fun s' => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hVb s') ENNReal.toReal_nonneg
        obtain ⟨θ, hθ⟩ := L25_backup_linear M ϕ hM h (Finset.mem_Icc.2 ⟨h1, hH⟩) V hsum
        refine ⟨‖θ‖, fun s a => ?_⟩
        rw [EpisodicMDP.Qpi, if_pos hH]
        change |M.backup h V s a| ≤ ‖θ‖
        rw [hθ]
        calc |inner ℝ (ϕ s a) θ| ≤ ‖ϕ s a‖ * ‖θ‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 * ‖θ‖ := mul_le_mul_of_nonneg_right (hM.feature_norm s a) (norm_nonneg _)
          _ = ‖θ‖ := one_mul _
    intro h hh
    obtain ⟨h1, hH⟩ := Finset.mem_Icc.1 hh
    obtain ⟨C, hC⟩ := key H (h + 1) (by omega) (by omega)
    set V : S → ℝ := fun s' => ∫ a', M.Qpi H π (h + 1) s' a' ∂((π (h + 1) s' :
      ProbabilityMeasure A) : Measure A) with hVdef
    have hVb : ∀ s', |V s'| ≤ C := by
      intro s'
      have := norm_integral_le_of_norm_le_const (μ := ((π (h + 1) s' :
        ProbabilityMeasure A) : Measure A)) (f := fun a' => M.Qpi H π (h + 1) s' a')
        (C := C) (Filter.Eventually.of_forall fun a' => by
          rw [Real.norm_eq_abs]; exact hC s' a')
      simpa [Real.norm_eq_abs] using this
    have hsum : ∀ s a, Summable fun s' => (M.P h s a s').toReal * V s' := by
      intro s a
      refine (ENNReal.summable_toReal (M.P h s a).tsum_coe_ne_top |>.mul_right C)
        |>.of_norm_bounded fun s' => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (hVb s') ENNReal.toReal_nonneg
    obtain ⟨θ, hθ⟩ := L25_backup_linear M ϕ hM h hh V hsum
    refine ⟨θ, fun s a => ?_⟩
    rw [EpisodicMDP.Qpi, if_pos hH]
    exact hθ s a
  · intro h hh Q hQ
    apply L25_backup_explicit M ϕ hM h hh
    intro s'
    by_cases hA : Nonempty A
    · have hb : BddAbove (Set.range (Q s')) := ⟨1, by rintro _ ⟨a, rfl⟩; exact (hQ s' a).2⟩
      constructor
      · obtain ⟨a⟩ := hA
        exact le_trans (hQ s' a).1 (le_ciSup hb a)
      · exact ciSup_le fun a => (hQ s' a).2
    · rw [not_nonempty_iff] at hA
      simp [iSup_of_empty]
