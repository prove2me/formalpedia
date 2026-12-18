-- Prove2me | solution 1 for GateEffTDHS.eq_63
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:10:24.024289+00:00
-- url     : https://prove2.me/submissions/ed60df6c-5a18-45a0-9b31-e7a7ee8ca65f

import Mathlib
import Definitions.hex_f3.hex_7c.Def_TDHamSim_QueryOptimal_Supplement_Reparam

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped Matrix.Norms.L2Operator
open TDHamSim.QueryOptimal TDHamSim.QueryOptimal.Supplement
open Set

section ode

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Local existence for the linear ODE `V' = -i A(t) V` on `[s, s + δ]`, `δ = 1/(2M+2)`. -/
private lemma local_exist (A : ℝ → Mat ι) (hA : Continuous A) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ t, ‖A t‖ ≤ M) (s : ℝ) (x₀ : Mat ι) :
    ∃ V : ℝ → Mat ι, V s = x₀ ∧ ∀ t ∈ Icc s (s + 1 / (2 * M + 2)),
      HasDerivWithinAt V ((-Complex.I) • (A t * V t)) (Icc s (s + 1 / (2 * M + 2))) t := by
  set δ := 1 / (2 * M + 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hs : s ∈ Icc s (s + δ) := ⟨le_rfl, by linarith⟩
  set f : ℝ → Mat ι → Mat ι := fun t x => (-Complex.I) • (A t * x) with hf
  have hlip : ∀ t, ∀ x y : Mat ι, dist (f t x) (f t y) ≤ M * dist x y := by
    intro t x y
    rw [dist_eq_norm, dist_eq_norm]
    simp only [hf]
    rw [← smul_sub, norm_smul, ← Matrix.mul_sub]
    have : ‖(-Complex.I)‖ = 1 := by simp
    rw [this, one_mul]
    calc ‖A t * (x - y)‖ ≤ ‖A t‖ * ‖x - y‖ := norm_mul_le _ _
      _ ≤ M * ‖x - y‖ := by gcongr; exact hM t
  have hP : IsPicardLindelof f (⟨s, hs⟩ : Icc s (s + δ)) x₀ ⟨‖x₀‖ + 1, by positivity⟩ 0
      ⟨M * (2 * ‖x₀‖ + 1), by positivity⟩ ⟨M, hM0⟩ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t _
      apply LipschitzOnWith.of_dist_le_mul
      intro x _ y _
      exact hlip t x y
    · intro x _
      apply Continuous.continuousOn
      simp only [hf]
      exact (hA.mul continuous_const).const_smul (-Complex.I)
    · intro t _ x hx
      show ‖(-Complex.I) • (A t * x)‖ ≤ M * (2 * ‖x₀‖ + 1)
      rw [norm_smul]
      have : ‖(-Complex.I)‖ = 1 := by simp
      rw [this, one_mul]
      have hx' : ‖x‖ ≤ ‖x₀‖ + (‖x₀‖ + 1) := by
        have : dist x x₀ ≤ ‖x₀‖ + 1 := Metric.mem_closedBall.1 hx
        calc ‖x‖ = ‖x₀ + (x - x₀)‖ := by rw [add_sub_cancel]
          _ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_add_le _ _
          _ ≤ ‖x₀‖ + (‖x₀‖ + 1) := by rw [← dist_eq_norm]; linarith
      calc ‖A t * x‖ ≤ ‖A t‖ * ‖x‖ := norm_mul_le _ _
        _ ≤ M * (‖x₀‖ + (‖x₀‖ + 1)) := by
            apply mul_le_mul (hM t) hx' (norm_nonneg _) hM0
        _ = M * (2 * ‖x₀‖ + 1) := by ring
    · have h1 : max (s + δ - s) (s - s) = δ := by
        rw [show s + δ - s = δ by ring, sub_self]; exact max_eq_left hδ0.le
      simp only [NNReal.coe_zero, sub_zero, h1]
      show M * (2 * ‖x₀‖ + 1) * δ ≤ ‖x₀‖ + 1
      rw [hδ, mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg x₀]
  obtain ⟨V, hV0, hV⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨V, hV0, hV⟩


private lemma glue_step (A : ℝ → Mat ι) (b δ : ℝ) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (U V : ℝ → Mat ι)
    (hU : ∀ t ∈ Icc 0 b, HasDerivWithinAt U ((-Complex.I) • (A t * U t)) (Icc 0 b) t)
    (hV : ∀ t ∈ Icc b (b + δ), HasDerivWithinAt V ((-Complex.I) • (A t * V t)) (Icc b (b + δ)) t)
    (hUV : V b = U b) :
    ∀ t ∈ Icc 0 (b + δ), HasDerivWithinAt (fun t => if t ≤ b then U t else V t)
      ((-Complex.I) • (A t * (if t ≤ b then U t else V t))) (Icc 0 (b + δ)) t := by
  intro t ht
  set W : ℝ → Mat ι := fun t => if t ≤ b then U t else V t with hW
  have hset : Icc 0 (b + δ) = Icc 0 b ∪ Icc b (b + δ) :=
    (Icc_union_Icc_eq_Icc hb (by linarith)).symm
  rw [hset]
  apply HasDerivWithinAt.union
  · by_cases htb : t ≤ b
    · have hEq : EqOn W U (Icc 0 b) := by
        intro y hy; simp [hW, hy.2]
      have := (hU t ⟨ht.1, htb⟩).congr_of_mem hEq ⟨ht.1, htb⟩
      simpa [hW, htb] using this
    · apply HasFDerivWithinAt.of_notMem_closure
      rw [closure_Icc]
      intro h; exact htb h.2
  · by_cases htb : b ≤ t
    · have hEq : EqOn W V (Icc b (b + δ)) := by
        intro y hy
        by_cases hyb : y ≤ b
        · have : y = b := le_antisymm hyb hy.1
          subst this; simp [hW, hUV]
        · simp [hW, hyb]
      have := (hV t ⟨htb, ht.2⟩).congr_of_mem hEq ⟨htb, ht.2⟩
      have hWt : W t = V t := hEq ⟨htb, ht.2⟩
      rw [show (if t ≤ b then U t else V t) = W t from rfl, hWt]
      exact this
    · apply HasFDerivWithinAt.of_notMem_closure
      rw [closure_Icc]
      intro h; exact htb h.1

private lemma global_exist (A : ℝ → Mat ι) (hA : Continuous A) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ t, ‖A t‖ ≤ M) (T : ℝ) (hT : 0 ≤ T) :
    ∃ U : ℝ → Mat ι, U 0 = 1 ∧ ∀ t ∈ Icc 0 T,
      HasDerivWithinAt U ((-Complex.I) • (A t * U t)) (Icc 0 T) t := by
  set δ := 1 / (2 * M + 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have key : ∀ k : ℕ, ∃ U : ℝ → Mat ι, U 0 = 1 ∧ ∀ t ∈ Icc 0 ((k + 1 : ℝ) * δ),
      HasDerivWithinAt U ((-Complex.I) • (A t * U t)) (Icc 0 ((k + 1 : ℝ) * δ)) t := by
    intro k
    induction k with
    | zero =>
      obtain ⟨V, hV0, hV⟩ := local_exist A hA M hM0 hM 0 1
      refine ⟨V, hV0, ?_⟩
      have : ((0 : ℕ) + 1 : ℝ) * δ = 0 + 1 / (2 * M + 2) := by simp [hδ]
      rw [this]
      exact hV
    | succ k ih =>
      obtain ⟨U, hU0, hU⟩ := ih
      set b := ((k : ℝ) + 1) * δ with hb
      have hb0 : 0 ≤ b := by positivity
      obtain ⟨V, hV0, hV⟩ := local_exist A hA M hM0 hM b (U b)
      refine ⟨fun t => if t ≤ b then U t else V t, by simp [hb0, hU0], ?_⟩
      have hk : (((k + 1 : ℕ) : ℝ) + 1) * δ = b + 1 / (2 * M + 2) := by
        rw [hb, hδ]; push_cast; ring
      rw [hk]
      exact glue_step A b _ hb0 (by positivity) U V hU hV hV0
  obtain ⟨k, hk⟩ := exists_nat_ge (T / δ)
  obtain ⟨U, hU0, hU⟩ := key k
  have hTk : T ≤ (k + 1 : ℝ) * δ := by
    rw [div_le_iff₀ hδ0] at hk
    nlinarith
  refine ⟨U, hU0, fun t ht => ?_⟩
  exact (hU t ⟨ht.1, ht.2.trans hTk⟩).mono (Icc_subset_Icc le_rfl hTk)

end ode

section prop

variable {n : ℕ}

private lemma propagator_isProp (H : ℝ → Mat (Bits n)) (T : ℝ) (hT : 0 < T)
    (hHc : ContinuousOn H (Icc 0 T)) : IsPropagator H (propagator H T) T := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) T)).exists_bound_of_continuousOn hHc
  set M := max C 0
  have hM0 : 0 ≤ M := le_max_right _ _
  set A : ℝ → Mat (Bits n) := fun t => H (projIcc 0 T hT.le t) with hAdef
  have hA : Continuous A :=
    hHc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) (fun t => (projIcc 0 T hT.le t).2)
  have hAM : ∀ t, ‖A t‖ ≤ M := fun t => (hC _ (projIcc 0 T hT.le t).2).trans (le_max_left _ _)
  have hAH : ∀ t ∈ Icc 0 T, A t = H t := by
    intro t ht
    simp only [hAdef, projIcc_of_mem hT.le ht]
  obtain ⟨U, hU0, hU⟩ := global_exist A hA M hM0 hAM T hT.le
  have hUp : IsPropagator H U T := by
    refine ⟨hU0, fun t ht => (hU t ht).continuousWithinAt, fun t ht => ?_⟩
    rw [← hAH t ht]
    exact hU t ht
  unfold propagator
  rw [if_neg hT.ne']
  exact Classical.epsilon_spec (p := fun U => IsPropagator H U T) ⟨U, hUp⟩

private lemma prop_unitary (H : ℝ → Mat (Bits n)) (T : ℝ) (hT : 0 ≤ T)
    (hHerm : ∀ t ∈ Icc 0 T, (H t).IsHermitian) (P : ℝ → Mat (Bits n)) (hP : IsPropagator H P T) :
    ∀ t ∈ Icc 0 T, star (P t) * P t = 1 := by
  obtain ⟨hP0, _, hPd⟩ := hP
  set V : ℝ → Mat (Bits n) := fun t => star (P t) * P t with hV
  have hVd : ∀ t ∈ Icc 0 T, HasDerivWithinAt V 0 (Icc 0 T) t := by
    intro t ht
    have h1 := ((hPd t ht).star).mul (hPd t ht)
    have hH : star (H t) = H t := (hHerm t ht).eq
    have : star ((-Complex.I) • (H t * P t)) * P t + star (P t) * ((-Complex.I) • (H t * P t)) = 0 := by
      rw [star_smul, star_mul, hH]
      simp only [star_neg, Complex.star_def, Complex.conj_I, neg_neg]
      rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, neg_smul, add_neg_cancel]
    rw [this] at h1
    exact h1
  intro t ht
  have hb := norm_image_sub_le_of_norm_deriv_le_segment' (f := V) (f' := fun _ => (0 : Mat (Bits n)))
    (C := 0) (fun x hx => (hVd x ⟨hx.1, hx.2.trans ht.2⟩).mono (Icc_subset_Icc le_rfl ht.2))
    (fun x _ => by simp) t ⟨ht.1, le_rfl⟩
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hb
  rw [show V t = star (P t) * P t from rfl] at hb
  rw [hb]
  simp [hV, hP0]

private lemma prop_norm_le (P : Mat (Bits n)) (h : star P * P = 1) : ‖P‖ ≤ 1 := by
  have h1 : ‖P‖ * ‖P‖ = 1 := by
    rw [← CStarRing.norm_star_mul_self, h, norm_one]
  nlinarith [norm_nonneg P]

end prop

section bound

variable {n : ℕ}

private lemma prop_bound (H : ℝ → Mat (Bits n)) (T : ℝ) (hT : 0 < T)
    (hHc : ContinuousOn H (Icc 0 T)) (hHerm : ∀ t ∈ Icc 0 T, (H t).IsHermitian)
    (P : ℝ → Mat (Bits n)) (hP : IsPropagator H P T) :
    ‖P T - 1‖ ≤ ∫ t in (0 : ℝ)..T, ‖H t‖ := by
  have hPc : ContinuousOn P (Icc 0 T) := hP.2.1
  have hP' : ContinuousOn (fun t => (-Complex.I) • (H t * P t)) (Icc 0 T) :=
    ContinuousOn.const_smul (g := fun t => H t * P t) (hHc.mul hPc) (-Complex.I)
  have hFTC : ∫ t in (0 : ℝ)..T, (-Complex.I) • (H t * P t) = P T - P 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT.le hPc
      (fun x hx => ((hP.2.2 x (Ioo_subset_Icc_self hx)).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt)
      (hP'.intervalIntegrable_of_Icc hT.le)
  have hU := prop_unitary H T hT.le hHerm P hP
  rw [← hP.1, ← hFTC]
  calc ‖∫ t in (0 : ℝ)..T, (-Complex.I) • (H t * P t)‖
      ≤ ∫ t in (0 : ℝ)..T, ‖(-Complex.I) • (H t * P t)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hT.le
    _ ≤ ∫ t in (0 : ℝ)..T, ‖H t‖ := by
        apply intervalIntegral.integral_mono_on hT.le
        · exact hP'.norm.intervalIntegrable_of_Icc hT.le
        · exact hHc.norm.intervalIntegrable_of_Icc hT.le
        · intro t ht
          rw [norm_smul]
          have : ‖(-Complex.I)‖ = 1 := by simp
          rw [this, one_mul]
          calc ‖H t * P t‖ ≤ ‖H t‖ * ‖P t‖ := norm_mul_le _ _
            _ ≤ ‖H t‖ * 1 := by
                gcongr
                exact prop_norm_le (P t) (hU t ht)
            _ = ‖H t‖ := mul_one _

end bound

section wire

variable {n : ℕ}

private def wEquiv : (Wires n 0 → Bool) ≃ Bits n where
  toFun z := fun i => z (Sum.inl i)
  invFun y := Sum.elim y (fun i => Fin.elim0 i)
  left_inv := by
    intro z; funext x; rcases x with i | i
    · rfl
    · exact Fin.elim0 i
  right_inv := by intro y; rfl

private lemma wireZero_apply (v : Ket (Bits n)) (z : Wires n 0 → Bool) :
    wireZero n 0 v z = v (wEquiv z) := by
  have : (fun i : Fin 0 => z (Sum.inr i)) = (fun _ => false) := funext (fun i => Fin.elim0 i)
  simp only [wireZero, this, if_true]
  rfl

private lemma wireZero_dist (x y : Ket (Bits n)) :
    ‖wireZero n 0 x - wireZero n 0 y‖ = ‖x - y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [PiLp.sub_apply, wireZero_apply]
  exact Fintype.sum_equiv wEquiv _ _ (fun z => rfl)

private lemma act_norm_le (M : Mat (Bits n)) (v : Ket (Bits n)) : ‖act M v‖ ≤ ‖M‖ * ‖v‖ :=
  Matrix.l2_opNorm_mulVec M v

private lemma act_sub_one (U : Mat (Bits n)) (v : Ket (Bits n)) : v - act U v = act (1 - U) v := by
  ext i
  simp [act, Matrix.sub_mulVec]

end wire

/-- §6.1, Eq. (63), p. 20 (the small-`Λ_h` regime), under the Section 6 hypotheses with
`T ≥ 0`: `H` Hermitian and `β`-Lipschitz on `[0,T]`, `h ≥ 0` and `β_h`-Lipschitz on `[0,T]`,
`‖H(t)‖ ≤ h(t)`, `Λ_h = ∫_0^T h`.
(63): `‖U_H(T) − I‖ ≤ ∫_0^T ‖H(t)‖ dt ≤ Λ_h`.
Consequence: if `T = 0` or `Λ_h ≤ ε`, the identity circuit (no gates, no queries, no auxiliary
wires), run with any oracle, has full-output error at most `ε`. -/
theorem solution {n : ℕ} (H : ℝ → Mat (Bits n)) (h : ℝ → ℝ) (β βh T : ℝ)
    (hT : 0 ≤ T)
    (hHerm : ∀ t ∈ Set.Icc 0 T, (H t).IsHermitian)
    (hHLip : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, opNorm (H t - H s) ≤ β * |t - s|)
    (hh0 : ∀ t ∈ Set.Icc 0 T, 0 ≤ h t)
    (hhLip : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, |h t - h s| ≤ βh * |t - s|)
    (hHh : ∀ t ∈ Set.Icc 0 T, opNorm (H t) ≤ h t) :
    (opNorm (propagator H T T - 1) ≤ ∫ t in (0 : ℝ)..T, opNorm (H t) ∧
      ∫ t in (0 : ℝ)..T, opNorm (H t) ≤ intNorm h T) ∧
    ∀ ε : ℝ, 0 < ε → (T = 0 ∨ intNorm h T ≤ ε) →
      ∀ (w : ℕ) (O : Mat (Bits w)),
        ConstDepthUnitary.OCircuit.queries ([] : ConstDepthUnitary.OCircuit (Wires n 0) w) = 0 ∧
        Simulates ([] : ConstDepthUnitary.OCircuit (Wires n 0) w) O (propagator H T T) ε := by
  -- continuity of `H` and `h` on `[0,T]` from the Lipschitz bounds
  have hHc : ContinuousOn H (Icc 0 T) := by
    have : LipschitzOnWith (Real.toNNReal β) H (Icc 0 T) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      rw [dist_eq_norm, Real.dist_eq]
      have h1 := hHLip y hy x hx
      calc ‖H x - H y‖ = opNorm (H x - H y) := rfl
        _ ≤ β * |x - y| := h1
        _ ≤ (Real.toNNReal β : ℝ) * |x - y| := by
            gcongr
            exact Real.le_coe_toNNReal β
    exact this.continuousOn
  have hhc : ContinuousOn h (Icc 0 T) := by
    have : LipschitzOnWith (Real.toNNReal βh) h (Icc 0 T) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      rw [Real.dist_eq, Real.dist_eq]
      calc |h x - h y| ≤ βh * |x - y| := hhLip y hy x hx
        _ ≤ (Real.toNNReal βh : ℝ) * |x - y| := by
            gcongr
            exact Real.le_coe_toNNReal βh
    exact this.continuousOn
  -- (63), first inequality
  have part1 : opNorm (propagator H T T - 1) ≤ ∫ t in (0 : ℝ)..T, opNorm (H t) := by
    rcases eq_or_lt_of_le hT with h0 | hpos
    · subst h0
      simp [propagator, opNorm]
    · exact prop_bound H T hpos hHc hHerm _ (propagator_isProp H T hpos hHc)
  -- (63), second inequality
  have part2 : ∫ t in (0 : ℝ)..T, opNorm (H t) ≤ intNorm h T := by
    unfold intNorm
    apply intervalIntegral.integral_mono_on hT
    · exact hHc.norm.intervalIntegrable_of_Icc hT
    · exact hhc.intervalIntegrable_of_Icc hT
    · intro t ht
      exact hHh t ht
  refine ⟨⟨part1, part2⟩, ?_⟩
  intro ε hε hcase w O
  refine ⟨rfl, ?_⟩
  intro v hv
  have hmat : ConstDepthUnitary.OCircuit.matrix O ([] : ConstDepthUnitary.OCircuit (Wires n 0) w) = 1 := rfl
  have hact1 : ∀ x : Ket (Wires n 0 → Bool), act (1 : Matrix (Wires n 0 → Bool) (Wires n 0 → Bool) ℂ) x = x := by
    intro x; ext i; simp [act]
  rw [hmat, hact1, wireZero_dist, act_sub_one]
  have hU : ‖propagator H T T - 1‖ ≤ ε := by
    rcases hcase with h0 | hle
    · subst h0
      simp [propagator, hε.le]
    · exact (part1.trans part2).trans hle
  calc ‖act (1 - propagator H T T) v‖ ≤ ‖1 - propagator H T T‖ * ‖v‖ := act_norm_le _ _
    _ = ‖propagator H T T - 1‖ := by rw [hv, mul_one, norm_sub_rev]
    _ ≤ ε := hU
