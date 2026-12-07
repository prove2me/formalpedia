-- Prove2me | solution 1 for ALAVI.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:37:31.990516+00:00
-- url     : https://prove2.me/submissions/87481467-0b8e-46a2-8d67-459cdcb92f14

import Mathlib
import Definitions.hex_e1.hex_be.Def_GoldenRatioVI_Fixed_solutionSet
import Definitions.hex_ff.hex_83.Def_CalamaiMore_Convergence_proj
import Definitions.hex_65.hex_91.Def_ALAVI_Standing
import Definitions.hex_f5.hex_bb.Def_ALAVI_Params
import Definitions.hex_3f.hex_b1.Def_ALAVI_IsALAVIRun
import Definitions.hex_07.hex_30.Def_ALAVI_IsMVIS
import Definitions.hex_ba.hex_72.Def_NonsmoothNewton_Shared_clarkeJac
import Definitions.hex_68.hex_4f.Def_ALAVI_Supplement_KKTMap

open ALAVI
open ALAVI.Supplement

/-- **Theorem 2 (o(1/√k) nonergodic convergence rate)** (corrected KKT map). Under the setting
of Theorem 1 (Assumption A, the parameter window of Lemma 4.1 and Assumption B, `S_MVIS ≠ ∅`),
for a run `{(vᵏ, uᵏ, pᵏ)}` of ALAVI,
`liminf_{k→∞} √k ‖wᵏ⁻¹ - wᵏ‖ = 0`, where `w = (v, u, p)` and
`‖wᵏ⁻¹ - wᵏ‖ = √(‖vᵏ⁻¹ - vᵏ‖² + ‖uᵏ⁻¹ - uᵏ‖² + ‖pᵏ⁻¹ - pᵏ‖²)`;
and, when `Θ` is `τ`-Lipschitz on an open set `O ⊇ U` ((H5) as printed), also
`liminf_{k→∞} √k dist(0, H(uᵏ, pᵏ)) = 0` for the KKT map `H` (`ALAVI.Supplement.KKTMap`).

Zhao, Zhu & Zhang, arXiv:2306.01214v1, Theorem 2, p.20 (KKT map `H`: §5.1, p.19).

Formalization Notes:
- The hypotheses of the first clause are exactly those of the published `ALAVI.theorem_1`
  (Assumption B as `∃ a b, IsMVIS …`; (H1), (H6) and the unused saddle point `(u*, p*)` are not
  assumed; (H2), (H5) on `U`). The second clause adds (H5) on an open `O ⊇ U`, as the page
  assumes: Clarke's Jacobian of `Θ` at a boundary point of `U` depends on `Θ` near `U`.
- For a nonnegative sequence `xₖ`, `liminf xₖ = 0` is stated as "for every `ε > 0`, `xₖ < ε`
  for infinitely many `k`", which is equivalent and avoids the junk value of `Filter.liminf`.
- `‖wᵏ⁻¹ - wᵏ‖` and the norm on `E × F` are Euclidean norms of stacked vectors, written as square
  roots of sums of squares (not Mathlib's sup norm on a product).
- `dist(0, H(uᵏ, pᵏ)) < c` is stated as "some `z ∈ H(uᵏ, pᵏ)` has norm `< c`", which is
  equivalent and gives `dist(0, ∅) = +∞` (Mathlib's `Metric.infDist` would give `0`).
- The page's "dist(0, H(uᵏ, pᵏ)) has o(1/√k) convergence rate" follows its "i.e." and is read
  in the same liminf sense as the displayed claim.
- `H` is corrected: `∂J(u) + N_U(u)` is replaced by `∂(J + δ_U)(u)`. As printed, the claim is
  false (DISPROOF.md): for `E = ℝ²`, `U = ℝ × {0}`, `J(x) = -√x₂` (`+∞` for `x₂ < 0`), `G = 0`,
  `Θ(x) = x₁`, `C = ℝ₊`, every assumption holds, but `∂J(uᵏ) = ∅` for every `k ≥ 2`, so the
  printed `H(uᵏ, pᵏ)` is empty. `∂Θ` is read as Clarke's generalized Jacobian. -/
theorem solution {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (U : Set E) (C : ProperCone ℝ F) (G : E → E) (J : E → EReal) (Θ : E → F) (L τ η α γ : ℝ)
    (v u : ℕ → E) (p q : ℕ → F)
    (hA : Standing U C G J Θ L τ) (hP : Params η α γ L τ)
    (hrun : IsALAVIRun U C G J Θ η α γ v u p q)
    (hB : ∃ a b, IsMVIS U C G J Θ a b) :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ k : ℕ in Filter.atTop,
      Real.sqrt (k : ℝ) *
          Real.sqrt (‖v (k - 1) - v k‖ ^ 2 + ‖u (k - 1) - u k‖ ^ 2 + ‖p (k - 1) - p k‖ ^ 2) < ε) ∧
    ((∃ O : Set E, IsOpen O ∧ U ⊆ O ∧ ∀ a ∈ O, ∀ b ∈ O, ‖Θ a - Θ b‖ ≤ τ * ‖a - b‖) →
      ∀ ε : ℝ, 0 < ε → ∃ᶠ k : ℕ in Filter.atTop,
        ∃ z ∈ KKTMap U C G J Θ (u k) (p k),
          Real.sqrt (k : ℝ) * Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) < ε) := by
            have hclarke : ∀ (O : Set E) (hO : IsOpen O) (Θ : E → F) (τ : ℝ) (hτ : 0 < τ) (hLip : ∀ a ∈ O, ∀ b ∈ O, ‖Θ a - Θ b‖ ≤ τ * ‖a - b‖) (D : Set E) (hD : Convex ℝ D) (hDO : D ⊆ O) (q : F) (j : E → ℝ) (c : E) (x : E) (hx : x ∈ D) (hj : ∀ a ∈ D, ∀ b ∈ D, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → j (t • a + (1 - t) • b) ≤ t * j a + (1 - t) * j b) (hjlsc : LowerSemicontinuousOn j D) (hopt : ∀ y ∈ D, ∃ K : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → j x - j y ≤ inner ℝ c (y - x) + (inner ℝ q (Θ (x + t • (y - x))) - inner ℝ q (Θ x)) / t + t * K),
                ∃ M ∈ NonsmoothNewton.Shared.clarkeJac Θ x, ‖M‖ ≤ τ ∧ ∀ y ∈ D, j x - j y ≤ inner ℝ c (y - x) + inner ℝ q (M (y - x)) := by
              intro O hO Θ τ hτ hLip D hD hDO q j c x hx hj hjlsc hopt
              open MeasureTheory Filter Topology Set Metric in
              (
              obtain ⟨ρ0, hρ0, hball⟩ := Metric.isOpen_iff.1 hO x (hDO hx)
              have hΘL : LipschitzOnWith (Real.toNNReal τ) Θ O := by
                apply LipschitzOnWith.of_dist_le_mul
                intro a ha b hb
                rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hτ.le]
                exact hLip a ha b hb
              set Kq : NNReal := Real.toNNReal (‖q‖ * τ) with hKq
              have hψL : LipschitzOnWith Kq (fun z => inner ℝ q (Θ z)) (ball x ρ0) := by
                apply LipschitzOnWith.of_dist_le_mul
                intro a ha b hb
                rw [Real.dist_eq, dist_eq_norm, hKq, Real.coe_toNNReal _ (mul_nonneg (norm_nonneg q) hτ.le), ← inner_sub_right]
                calc |inner ℝ q (Θ a - Θ b)| ≤ ‖q‖ * ‖Θ a - Θ b‖ := abs_real_inner_le_norm _ _
                  _ ≤ ‖q‖ * (τ * ‖a - b‖) := by
                      gcongr; exact hLip a (hball ha) b (hball hb)
                  _ = ‖q‖ * τ * ‖a - b‖ := by ring
              obtain ⟨ψt, hψtL, hψtEq⟩ := hψL.extend_real
              letI : MeasurableSpace E := borel E
              haveI : BorelSpace E := ⟨rfl⟩
              let μ : Measure E := Measure.addHaar
              have dirLem : ∀ (f : E → ℝ) (K : NNReal), LipschitzWith K f → ∀ (x d : E) (ρ m : ℝ),
                  (∀ᵐ z ∂μ, z ∈ ball x ρ → lineDeriv ℝ f z d ≤ m) → ∀ t : ℝ, 0 < t → t * ‖d‖ < ρ →
                  f (x + t • d) - f x ≤ t * m := by
                intro f K hf x d ρ m hm t ht htd
                have key : ∀ r : ℝ, 0 < r → r < ρ - t * ‖d‖ → f (x + t • d) - f x ≤ t * m + 2 * K * r := by
                  intro r hr hrρ
                  let φ : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
                  let g : E → ℝ := φ.normed μ
                  have g_nn : ∀ y, 0 ≤ g y := fun y => φ.nonneg_normed y
                  have g_int : ∫ y, g y ∂μ = 1 := φ.integral_normed
                  have g_supp : ∀ y, g y ≠ 0 → y ∈ ball x r := by
                    intro y hy
                    have : y ∈ Function.support g := hy
                    rwa [φ.support_normed_eq] at this
                  have g_cont : Continuous g := φ.continuous_normed
                  have g_cs : HasCompactSupport g := φ.hasCompactSupport_normed
                  have g_I : Integrable g μ := g_cont.integrable_of_hasCompactSupport g_cs
                  let F : ℝ → ℝ := fun s => ∫ y, f (y + s • d) * g y ∂μ
                  have integ : ∀ s : ℝ, Integrable (fun y => f (y + s • d) * g y) μ := by
                    intro s
                    apply Continuous.integrable_of_hasCompactSupport
                    · exact (hf.continuous.comp (continuous_add_const _)).mul g_cont
                    · exact g_cs.mul_left
                  -- (a) F s is close to f (x + s d)
                  have closeF : ∀ s : ℝ, |F s - f (x + s • d)| ≤ K * r := by
                    intro s
                    have h1 : F s - f (x + s • d) = ∫ y, (f (y + s • d) - f (x + s • d)) * g y ∂μ := by
                      simp_rw [sub_mul]
                      rw [integral_sub (integ s) (g_I.const_mul _), integral_const_mul, g_int, mul_one]
                    rw [h1, ← Real.norm_eq_abs]
                    calc ‖∫ y, (f (y + s • d) - f (x + s • d)) * g y ∂μ‖ ≤ ∫ y, (K * r) * g y ∂μ := by
                          apply norm_integral_le_of_norm_le (g_I.const_mul _)
                          filter_upwards with y
                          rw [norm_mul, Real.norm_of_nonneg (g_nn y)]
                          by_cases hy : g y = 0
                          · rw [hy, mul_zero, mul_zero]
                          · apply mul_le_mul_of_nonneg_right _ (g_nn y)
                            have hyb := g_supp y hy
                            rw [mem_ball, dist_eq_norm] at hyb
                            have := hf.dist_le_mul (y + s • d) (x + s • d)
                            rw [dist_eq_norm, dist_eq_norm] at this
                            rw [Real.norm_eq_abs, ← Real.norm_eq_abs]
                            calc ‖f (y + s • d) - f (x + s • d)‖ ≤ K * ‖y + s • d - (x + s • d)‖ := this
                              _ ≤ K * r := by
                                apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
                                rw [add_sub_add_right_eq_sub]; exact hyb.le
                      _ = K * r := by rw [integral_const_mul, g_int, mul_one]
                  -- slope formula
                  have slopeF : ∀ s z : ℝ, slope F s z =
                      ∫ w, ((z - s)⁻¹ • (f (w + (z - s) • d) - f w)) * g (w - s • d) ∂μ := by
                    intro s z
                    rw [slope_def_field]
                    have h1 : F z - F s = ∫ y, (f (y + z • d) - f (y + s • d)) * g y ∂μ := by
                      simp_rw [sub_mul]; rw [integral_sub (integ z) (integ s)]
                    have h2 : ∫ y, (f (y + z • d) - f (y + s • d)) * g y ∂μ =
                        ∫ w, (f (w + (z - s) • d) - f w) * g (w - s • d) ∂μ := by
                      rw [← integral_sub_right_eq_self (fun y => (f (y + z • d) - f (y + s • d)) * g y) (s • d)]
                      congr 1; ext w
                      simp only [sub_add_cancel]
                      congr 3
                      rw [sub_smul]; abel
                    rw [h1, h2, div_eq_inv_mul, ← integral_const_mul]
                    congr 1; ext w; simp only [smul_eq_mul]; ring
                  -- derivative bound
                  have limF : ∀ s : ℝ, 0 ≤ s → s ≤ t → ∀ r' : ℝ, m < r' → ∃ᶠ z in 𝓝[>] s, slope F s z < r' := by
                    intro s hs0 hst r' hr'
                    have gs_I : Integrable (fun w => g (w - s • d)) μ := g_I.comp_sub_right (s • d)
                    have T := LipschitzWith.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul
                      (μ := μ) hf gs_I d
                    have Vle : ∫ w, lineDeriv ℝ f w d * g (w - s • d) ∂μ ≤ m := by
                      calc ∫ w, lineDeriv ℝ f w d * g (w - s • d) ∂μ ≤ ∫ w, m * g (w - s • d) ∂μ := by
                            apply integral_mono_ae
                            · apply gs_I.bdd_mul (c := K * ‖d‖)
                              · exact (aestronglyMeasurable_lineDeriv hf.continuous μ)
                              · filter_upwards with w using norm_lineDeriv_le_of_lipschitz ℝ hf
                            · exact gs_I.const_mul m
                            · filter_upwards [hm] with w hw
                              by_cases hg0 : g (w - s • d) = 0
                              · rw [hg0, mul_zero, mul_zero]
                              · apply mul_le_mul_of_nonneg_right _ (g_nn _)
                                apply hw
                                have hb := g_supp _ hg0
                                rw [mem_ball, dist_eq_norm] at hb ⊢
                                have : ‖s • d‖ ≤ t * ‖d‖ := by
                                  rw [norm_smul, Real.norm_of_nonneg hs0]
                                  exact mul_le_mul_of_nonneg_right hst (norm_nonneg _)
                                calc ‖w - x‖ = ‖(w - s • d - x) + s • d‖ := by congr 1; abel
                                  _ ≤ ‖w - s • d - x‖ + ‖s • d‖ := norm_add_le _ _
                                  _ < ρ := by linarith only [hb, this, hrρ]
                        _ = m := by rw [integral_const_mul, integral_sub_right_eq_self (fun w => g w) (s • d), g_int, mul_one]
                    have T2 : Tendsto (fun z => slope F s z) (𝓝[>] s)
                        (𝓝 (∫ w, lineDeriv ℝ f w d * g (w - s • d) ∂μ)) := by
                      have hmap : Tendsto (fun z : ℝ => z - s) (𝓝[>] s) (𝓝[>] 0) := by
                        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
                        · have : Tendsto (fun z : ℝ => z - s) (𝓝 s) (𝓝 (s - s)) :=
                            (continuous_id.sub continuous_const).tendsto s
                          rw [sub_self] at this
                          exact this.mono_left nhdsWithin_le_nhds
                        · filter_upwards [self_mem_nhdsWithin] with z hz
                          exact sub_pos.2 (mem_Ioi.1 hz)
                      have := T.comp hmap
                      refine this.congr ?_
                      intro z
                      simp only [Function.comp, slopeF]
                    have ev : ∀ᶠ z in 𝓝[>] s, slope F s z < r' :=
                      T2.eventually (gt_mem_nhds (lt_of_le_of_lt Vle hr'))
                    exact ev.frequently
                  have Fcont : Continuous F := by
                    have : LipschitzWith (K * ‖d‖₊) F := by
                      apply LipschitzWith.of_dist_le_mul
                      intro a b
                      rw [dist_eq_norm, dist_eq_norm]
                      have h1 : F a - F b = ∫ y, (f (y + a • d) - f (y + b • d)) * g y ∂μ := by
                        simp_rw [sub_mul]; rw [integral_sub (integ a) (integ b)]
                      rw [h1]
                      calc ‖∫ y, (f (y + a • d) - f (y + b • d)) * g y ∂μ‖
                          ≤ ∫ y, ((K * ‖d‖₊ : NNReal) * ‖a - b‖) * g y ∂μ := by
                            apply norm_integral_le_of_norm_le (g_I.const_mul _)
                            filter_upwards with y
                            rw [norm_mul, Real.norm_of_nonneg (g_nn y)]
                            apply mul_le_mul_of_nonneg_right _ (g_nn y)
                            have := hf.dist_le_mul (y + a • d) (y + b • d)
                            rw [dist_eq_norm, dist_eq_norm] at this
                            calc ‖f (y + a • d) - f (y + b • d)‖ ≤ K * ‖y + a • d - (y + b • d)‖ := this
                              _ = ((K * ‖d‖₊ : NNReal) : ℝ) * ‖a - b‖ := by
                                rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul]
                                push_cast; simp only [Real.norm_eq_abs]; ring
                        _ = ((K * ‖d‖₊ : NNReal) : ℝ) * ‖a - b‖ := by rw [integral_const_mul, g_int, mul_one]
                    exact this.continuous
                  have fence := image_le_of_liminf_slope_right_le_deriv_boundary (f := F) (a := 0) (b := t)
                    Fcont.continuousOn (B := fun s => F 0 + m * s) (B' := fun _ => m) (by rw [mul_zero, add_zero])
                    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
                    (fun s _ => by
                      have := ((hasDerivAt_id' s).const_mul m).const_add (F 0)
                      rw [mul_one] at this
                      exact this.hasDerivWithinAt)
                    (fun s hs r' hr' => limF s hs.1 hs.2.le r' hr')
                  have hFt := fence ⟨ht.le, le_refl t⟩
                  have c0 := closeF 0
                  have ct := closeF t
                  simp only [zero_smul, add_zero] at c0
                  rw [abs_le] at c0 ct
                  linarith only [hFt, c0.1, c0.2, ct.1, ct.2]
                apply le_of_forall_pos_lt_add
                intro ε hε
                have hK : (0:ℝ) ≤ K := K.coe_nonneg
                let r := min (ε / (4 * K + 4)) ((ρ - t * ‖d‖) / 2)
                have h4K : 0 < 4 * (K : ℝ) + 4 := by linarith only [hK]
                have hρtd : 0 < ρ - t * ‖d‖ := sub_pos.2 htd
                have hr0 : 0 < r := lt_min (div_pos hε h4K) (half_pos hρtd)
                have hr1 : r < ρ - t * ‖d‖ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρtd)
                have hr2 : r ≤ ε / (4 * K + 4) := min_le_left _ _
                have := key r hr0 hr1
                have : 2 * K * r < ε := by
                  have h4 : 2 * K * r ≤ 2 * K * (ε / (4 * K + 4)) :=
                    mul_le_mul_of_nonneg_left hr2 (by linarith only [hK])
                  have h5 : 2 * K * (ε / (4 * K + 4)) < ε := by
                    rw [mul_div_assoc', div_lt_iff₀ h4K]; nlinarith only [hK, hε]
                  linarith only [h4, h5]
                linarith only [this, key r hr0 hr1]
              have hullCompact : ∀ (X : Type (max u_1 u_2)) [NormedAddCommGroup X] [NormedSpace ℝ X]
                  [FiniteDimensional ℝ X] (B : Set X), IsCompact B → IsCompact (convexHull ℝ B) := by
                intro X _ _ _ B hB
                rcases B.eq_empty_or_nonempty with h | ⟨b0, hb0⟩
                · rw [h, convexHull_empty]; exact isCompact_empty
                let N := Module.finrank ℝ X + 1
                let S : Set ((Fin N → ℝ) × (Fin N → X)) := stdSimplex ℝ (Fin N) ×ˢ (univ.pi fun _ => B)
                let Φ : ((Fin N → ℝ) × (Fin N → X)) → X := fun p => ∑ i, p.1 i • p.2 i
                have hS : IsCompact S := (isCompact_stdSimplex ℝ (Fin N)).prod (isCompact_univ_pi fun _ => hB)
                have hΦ : Continuous Φ := by
                  apply continuous_finsetSum; intro i _
                  exact ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
                suffices h : convexHull ℝ B = Φ '' S by rw [h]; exact hS.image hΦ
                apply Subset.antisymm
                · intro x hx
                  obtain ⟨ι, _, z, w, hzB, hai, hw0, hw1, hwx⟩ := eq_pos_convex_span_of_mem_convexHull hx
                  have hcard : Fintype.card ι ≤ N := by
                    have := hai.card_le_finrank_succ
                    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ X :=
                      Submodule.finrank_le _
                    exact le_trans this (Nat.add_le_add_right h2 1)
                  let e : ι ↪ Fin N := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hcard)
                  let W : Fin N → ℝ := Function.extend e w 0
                  let Z : Fin N → X := Function.extend e z (fun _ => b0)
                  have sumext : ∀ (f : Fin N → X), (∀ j, (¬ ∃ i, e i = j) → f j = 0) →
                      ∑ j, f j = ∑ i, f (e i) := by
                    intro f hf
                    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
                    · rw [Finset.sum_map]
                    · intro j _ hj
                      apply hf
                      rintro ⟨i, rfl⟩
                      exact hj (Finset.mem_map_of_mem _ (Finset.mem_univ i))
                  have sumextR : ∀ (f : Fin N → ℝ), (∀ j, (¬ ∃ i, e i = j) → f j = 0) →
                      ∑ j, f j = ∑ i, f (e i) := by
                    intro f hf
                    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
                    · rw [Finset.sum_map]
                    · intro j _ hj
                      apply hf
                      rintro ⟨i, rfl⟩
                      exact hj (Finset.mem_map_of_mem _ (Finset.mem_univ i))
                  have hW : ∀ i, W (e i) = w i := fun i => e.injective.extend_apply w 0 i
                  have hZ : ∀ i, Z (e i) = z i := fun i => e.injective.extend_apply z _ i
                  have hW0 : ∀ j, (¬ ∃ i, e i = j) → W j = 0 := fun j hj => by
                    simp only [W]; rw [Function.extend_apply' _ _ _ hj]; rfl
                  refine ⟨(W, Z), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
                  · intro j
                    show 0 ≤ W j
                    by_cases hj : ∃ i, e i = j
                    · obtain ⟨i, rfl⟩ := hj; rw [hW]; exact (hw0 i).le
                    · rw [hW0 j hj]
                  · show ∑ j, W j = 1
                    rw [sumextR W hW0]; simp only [hW]; exact hw1
                  · intro j _
                    show Z j ∈ B
                    by_cases hj : ∃ i, e i = j
                    · obtain ⟨i, rfl⟩ := hj; rw [hZ]; exact hzB (mem_range_self i)
                    · simp only [Z]; rw [Function.extend_apply' _ _ _ hj]; exact hb0
                  · show ∑ j, W j • Z j = x
                    rw [sumext (fun j => W j • Z j) (fun j hj => by rw [hW0 j hj, zero_smul])]
                    simp only [hW, hZ]; exact hwx
                · rintro x ⟨⟨w, z⟩, ⟨⟨hw0, hw1⟩, hz⟩, rfl⟩
                  exact (convex_convexHull ℝ B).sum_mem (fun i _ => hw0 i) hw1
                    (fun i _ => subset_convexHull ℝ B (hz i (mem_univ i)))
              have hΘd : ∀ᵐ z ∂μ, z ∈ O → DifferentiableAt ℝ Θ z := by
                filter_upwards [hΘL.ae_differentiableWithinAt_of_mem (μ := μ)] with z hz hzO
                exact (hz hzO).differentiableAt (hO.mem_nhds hzO)
              -- Claim 1
              have claim1 : ∀ y ∈ D, ∀ ε > 0, ∃ z, ‖z - x‖ < ε ∧ z ∈ O ∧ DifferentiableAt ℝ Θ z ∧
                  j x - j y - inner ℝ c (y - x) - ε < inner ℝ q (fderiv ℝ Θ z (y - x)) := by
                intro y hy ε hε
                by_contra hcon
                push_neg at hcon
                set d := y - x with hd
                set A := j x - j y - inner ℝ c d with hA
                set ρ := min ε ρ0 with hρ
                have hρpos : 0 < ρ := lt_min hε hρ0
                have hm : ∀ᵐ z ∂μ, z ∈ ball x ρ → lineDeriv ℝ ψt z d ≤ A - ε := by
                  filter_upwards [hΘd] with z hz hzb
                  have hzb0 : z ∈ ball x ρ0 := ball_subset_ball (min_le_right _ _) hzb
                  have hzO : z ∈ O := hball hzb0
                  have hdiff := hz hzO
                  have hlt : ‖z - x‖ < ε := by
                    have := mem_ball_iff_norm.1 hzb; exact lt_of_lt_of_le this (min_le_left _ _)
                  have hψ : HasFDerivAt (fun w => inner ℝ q (Θ w))
                      ((innerSL ℝ q).comp (fderiv ℝ Θ z)) z :=
                    (innerSL ℝ q).hasFDerivAt.comp z hdiff.hasFDerivAt
                  have hev : (fun w => inner ℝ q (Θ w)) =ᶠ[𝓝 z] ψt := by
                    filter_upwards [isOpen_ball.mem_nhds hzb0] with w hw using hψtEq hw
                  have hψt := hψ.congr_of_eventuallyEq hev.symm
                  rw [hψt.hasLineDerivAt d |>.lineDeriv]
                  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
                  exact hcon z hlt hzO hdiff
                obtain ⟨K', hK'⟩ := hopt y hy
                set t := min 1 (min (ρ / (2 * (‖d‖ + 1))) (ε / (2 * (|K'| + 1)))) with ht
                have hd1 : 0 < 2 * (‖d‖ + 1) := by linarith only [norm_nonneg d]
                have hK1 : 0 < 2 * (|K'| + 1) := by linarith only [abs_nonneg K']
                have ht0 : 0 < t := lt_min one_pos (lt_min (div_pos hρpos hd1) (div_pos hε hK1))
                have ht1 : t ≤ 1 := min_le_left _ _
                have ht2 : t ≤ ρ / (2 * (‖d‖ + 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
                have ht3 : t ≤ ε / (2 * (|K'| + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
                have htd : t * ‖d‖ < ρ := by
                  have : t * (2 * (‖d‖ + 1)) ≤ ρ := by rwa [le_div_iff₀ hd1] at ht2
                  nlinarith only [norm_nonneg d, this, ht0]
                have hK3 : t * K' < ε := by
                  have : t * (2 * (|K'| + 1)) ≤ ε := by rwa [le_div_iff₀ hK1] at ht3
                  nlinarith only [le_abs_self K', abs_nonneg K', this, ht0]
                have hdir := dirLem ψt Kq hψtL x d ρ (A - ε) hm t ht0 htd
                have hxt : x + t • d ∈ ball x ρ0 := by
                  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
                  exact lt_of_lt_of_le htd (min_le_right _ _)
                rw [← hψtEq hxt, ← hψtEq (mem_ball_self hρ0)] at hdir
                have h1 := hK' t ht0 ht1
                have h2 : (inner ℝ q (Θ (x + t • d)) - inner ℝ q (Θ x)) / t ≤ A - ε := by
                  rw [div_le_iff₀ ht0]; linarith only [hdir]
                linarith only [h1, h2, hK3]
              -- B0
              let B0 : Set (E →L[ℝ] F) := {M | ∀ ε > 0, ∃ z, ‖z - x‖ < ε ∧ z ∈ O ∧ DifferentiableAt ℝ Θ z ∧
                  ‖fderiv ℝ Θ z - M‖ < ε}
              have fderiv_le : ∀ z ∈ O, ‖fderiv ℝ Θ z‖ ≤ τ := by
                intro z hz
                have := norm_fderiv_le_of_lipschitzOn ℝ (hO.mem_nhds hz) hΘL
                rwa [Real.coe_toNNReal _ hτ.le] at this
              have B0_sub : B0 ⊆ NonsmoothNewton.Shared.bJac Θ x := by
                intro M hM
                have : ∀ n : ℕ, ∃ z, ‖z - x‖ < 1 / ((n : ℝ) + 1) ∧ z ∈ O ∧ DifferentiableAt ℝ Θ z ∧
                    ‖fderiv ℝ Θ z - M‖ < 1 / ((n : ℝ) + 1) := fun n => hM _ Nat.one_div_pos_of_nat
                choose zs hzs1 hzs2 hzs3 hzs4 using this
                refine ⟨zs, ?_, hzs3, ?_⟩
                · rw [tendsto_iff_norm_sub_tendsto_zero]
                  exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hzs1 n).le)
                    tendsto_one_div_add_atTop_nhds_zero_nat
                · rw [tendsto_iff_norm_sub_tendsto_zero]
                  exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hzs4 n).le)
                    tendsto_one_div_add_atTop_nhds_zero_nat
              have B0_ball : B0 ⊆ closedBall 0 τ := by
                intro M hM
                rw [mem_closedBall_zero_iff]
                apply le_of_forall_pos_lt_add
                intro ε hε
                obtain ⟨z, -, hzO, -, hz⟩ := hM ε hε
                calc ‖M‖ = ‖fderiv ℝ Θ z - (fderiv ℝ Θ z - M)‖ := by rw [sub_sub_cancel]
                  _ ≤ ‖fderiv ℝ Θ z‖ + ‖fderiv ℝ Θ z - M‖ := norm_sub_le _ _
                  _ < τ + ε := by linarith only [fderiv_le z hzO, hz]
              have B0_closed : IsClosed B0 := by
                apply isClosed_of_closure_subset
                intro M hM ε hε
                obtain ⟨M', hM', hdist⟩ := Metric.mem_closure_iff.1 hM (ε / 2) (half_pos hε)
                obtain ⟨z, hz1, hz2, hz3, hz4⟩ := hM' (ε / 2) (half_pos hε)
                refine ⟨z, lt_trans hz1 (half_lt_self hε), hz2, hz3, ?_⟩
                rw [dist_eq_norm] at hdist
                calc ‖fderiv ℝ Θ z - M‖ = ‖(fderiv ℝ Θ z - M') + (M' - M)‖ := by congr 1; abel
                  _ ≤ ‖fderiv ℝ Θ z - M'‖ + ‖M' - M‖ := norm_add_le _ _
                  _ < ε := by rw [norm_sub_rev M' M]; linarith only [hz4, hdist]
              have B0_compact : IsCompact B0 :=
                (isCompact_closedBall (0 : E →L[ℝ] F) τ).of_isClosed_subset B0_closed B0_ball
              -- Claim 3
              have claim3 : ∀ y ∈ D, ∃ M ∈ B0,
                  j x - j y - inner ℝ c (y - x) ≤ inner ℝ q (M (y - x)) := by
                intro y hy
                have : ∀ n : ℕ, ∃ z, ‖z - x‖ < 1 / ((n : ℝ) + 1) ∧ z ∈ O ∧ DifferentiableAt ℝ Θ z ∧
                    j x - j y - inner ℝ c (y - x) - 1 / ((n : ℝ) + 1) < inner ℝ q (fderiv ℝ Θ z (y - x)) :=
                  fun n => claim1 y hy _ Nat.one_div_pos_of_nat
                choose zs hzs1 hzs2 hzs3 hzs4 using this
                have hmem : ∀ n, fderiv ℝ Θ (zs n) ∈ closedBall (0 : E →L[ℝ] F) τ := fun n => by
                  rw [mem_closedBall_zero_iff]; exact fderiv_le _ (hzs2 n)
                obtain ⟨M, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : E →L[ℝ] F) τ).tendsto_subseq hmem
                refine ⟨M, ?_, ?_⟩
                · intro ε hε
                  have h1 : ∀ᶠ n in atTop, ‖fderiv ℝ Θ (zs (φ n)) - M‖ < ε := by
                    have := (tendsto_iff_norm_sub_tendsto_zero.1 hlim).eventually (gt_mem_nhds hε)
                    exact this
                  have h2 : ∀ᶠ n in atTop, 1 / ((φ n : ℝ) + 1) < ε := by
                    have := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).eventually
                      (gt_mem_nhds hε)
                    exact this
                  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
                  exact ⟨zs (φ n), lt_trans (hzs1 _) hn2, hzs2 _, hzs3 _, hn1⟩
                · have hl1 : Tendsto (fun n => j x - j y - inner ℝ c (y - x) - 1 / ((φ n : ℝ) + 1)) atTop
                      (𝓝 (j x - j y - inner ℝ c (y - x) - 0)) :=
                    tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
                  have hl2 : Tendsto (fun n => inner ℝ q (fderiv ℝ Θ (zs (φ n)) (y - x))) atTop
                      (𝓝 (inner ℝ q (M (y - x)))) := by
                    have hc : Continuous (fun N : E →L[ℝ] F => inner ℝ q (N (y - x))) := by fun_prop
                    exact (hc.tendsto M).comp hlim
                  rw [sub_zero] at hl1
                  exact le_of_tendsto_of_tendsto' hl1 hl2 (fun n => (hzs4 (φ n)).le)
              -- Claim 4: minimax
              let Φ : E → (E →L[ℝ] F) → ℝ :=
                fun y M => inner ℝ q (M (y - x)) - (j x - j y - inner ℝ c (y - x))
              let X := convexHull ℝ B0
              have hXc : IsCompact X := hullCompact (E →L[ℝ] F) B0 B0_compact
              have hXconv : Convex ℝ X := convex_convexHull ℝ B0
              have B0_ne : B0.Nonempty := by
                obtain ⟨M, hM, -⟩ := claim3 x hx; exact ⟨M, hM⟩
              have hX_ne : X.Nonempty := B0_ne.mono (subset_convexHull ℝ B0)
              have hjconv : ConvexOn ℝ D j := by
                refine ⟨hD, fun a ha b hb s t hs ht hst => ?_⟩
                have ht' : t = 1 - s := by linarith only [hst]
                have := hj a ha b hb s hs (by linarith only [ht, ht'])
                rw [ht']; exact this
              have Φ_convex : ∀ M : E →L[ℝ] F, ConvexOn ℝ D (fun y => Φ y M) := by
                intro M
                refine ⟨hD, fun a ha b hb s t hs ht hst => ?_⟩
                have hxx : x = (s + t) • x := by rw [hst, one_smul]
                have hlin : s • a + t • b - x = s • (a - x) + t • (b - x) := by
                  rw [smul_sub, smul_sub]; nth_rewrite 1 [hxx]; rw [add_smul]; abel
                have hjc := hjconv.2 ha hb hs ht hst
                have hjx : s * j x + t * j x = j x := by rw [← add_mul, hst, one_mul]
                simp only [Φ, hlin, map_add, map_smul, inner_add_right, inner_smul_right, smul_eq_mul] at hjc ⊢
                linarith only [hjc, hjx]
              have Φ_concave : ∀ y : E, ConcaveOn ℝ X (fun M => Φ y M) := by
                intro y
                refine ⟨hXconv, fun M1 _ M2 _ s t hs ht hst => ?_⟩
                have hjx : s * (j x - j y - inner ℝ c (y - x)) + t * (j x - j y - inner ℝ c (y - x))
                    = j x - j y - inner ℝ c (y - x) := by rw [← add_mul, hst, one_mul]
                apply le_of_eq
                simp only [Φ, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_right,
                  inner_smul_right, smul_eq_mul]
                linear_combination (-1 : ℝ) * hjx
              have Φ_contM : ∀ y : E, Continuous (fun M : E →L[ℝ] F => Φ y M) := by
                intro y; simp only [Φ]; fun_prop
              have fin : ∀ T : Finset D, (X ∩ ⋂ i ∈ T, {M | 0 ≤ Φ i M}).Nonempty := by
                intro T
                rcases T.eq_empty_or_nonempty with hT | ⟨i0, hi0⟩
                · subst hT
                  refine ⟨hX_ne.some, hX_ne.some_mem, ?_⟩
                  simp only [mem_iInter]; intro i hi; exact absurd hi (Finset.notMem_empty i)
                let Y := convexHull ℝ ((fun i : D => (i : E)) '' (T : Set D))
                have hYc : IsCompact Y := (T.finite_toSet.image _).isCompact_convexHull ℝ
                have hYconv : Convex ℝ Y := convex_convexHull ℝ _
                have hYD : Y ⊆ D := convexHull_min (by rintro _ ⟨i, -, rfl⟩; exact i.2) hD
                have hY_ne : Y.Nonempty := ⟨i0, subset_convexHull ℝ _ ⟨i0, hi0, rfl⟩⟩
                have hfy : ∀ M ∈ X, LowerSemicontinuousOn (fun y => Φ y M) Y := by
                  intro M _
                  have heq : (fun y => Φ y M) =
                      fun y => (inner ℝ q (M (y - x)) - j x + inner ℝ c (y - x)) + j y := by
                    funext y; simp only [Φ]; ring
                  rw [heq]
                  apply LowerSemicontinuousOn.add
                  · exact (Continuous.lowerSemicontinuous (by fun_prop)).lowerSemicontinuousOn _
                  · exact hjlsc.mono hYD
                have hfy' : ∀ M ∈ X, QuasiconvexOn ℝ Y (fun y => Φ y M) :=
                  fun M _ => ((Φ_convex M).subset hYD hYconv).quasiconvexOn
                have hfx : ∀ y ∈ Y, UpperSemicontinuousOn (fun M => Φ y M) X :=
                  fun y _ => (Φ_contM y).upperSemicontinuous.upperSemicontinuousOn X
                have hfx' : ∀ y ∈ Y, QuasiconcaveOn ℝ X (fun M => Φ y M) :=
                  fun y _ => (Φ_concave y).quasiconcaveOn
                obtain ⟨a, ha, b, hb, hsad⟩ := Sion.exists_isSaddlePointOn (f := Φ) (X := Y) (Y := X)
                  (ne_X := hY_ne) (cX := hYconv) (kX := hYc) (hfy := hfy) (hfy' := hfy')
                  (cY := hXconv) (ne_Y := hX_ne) (kY := hXc) (hfx := hfx) (hfx' := hfx')
                obtain ⟨M, hM, hMa⟩ := claim3 a (hYD ha)
                have h0 : 0 ≤ Φ a M := by simp only [Φ]; linarith only [hMa]
                refine ⟨b, hb, ?_⟩
                simp only [mem_iInter, mem_ofPred_eq]
                intro i hi
                exact le_trans h0 (hsad i (subset_convexHull ℝ _ ⟨i, hi, rfl⟩) M (subset_convexHull ℝ B0 hM))
              obtain ⟨M, hMX, hMall⟩ := hXc.inter_iInter_nonempty (fun i : D => {M | 0 ≤ Φ i M})
                (fun i => isClosed_le continuous_const (Φ_contM i)) fin
              refine ⟨M, convexHull_mono B0_sub hMX, ?_, ?_⟩
              · have := convexHull_min B0_ball (convex_closedBall 0 τ) hMX
                rwa [mem_closedBall_zero_iff] at this
              · intro y hy
                have := mem_iInter.1 hMall ⟨y, hy⟩
                simp only [mem_ofPred_eq, Φ] at this
                linarith only [this]
              )
            obtain ⟨hUc, hUcv, hL0, hGL, ⟨hJbot, hJex, hJcv, hJlsc⟩, hΘcv, hτ, hΘL⟩ := hA
            obtain ⟨hη1, hη2, hγ, hγτ, hα, hα2⟩ := hP
            obtain ⟨a0, b0, ha0U, ha0J, hb0, hM1, hM2⟩ := hB
            have h1η : 0 < 1 - η := sub_pos.mpr hη2
            have hs5 : (1:ℝ) < Real.sqrt 5 := by
              rw [show (1:ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
              exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
            have hη0 : 0 < η := by linarith only [hs5, hη1]
            have hηη : 0 ≤ η + η ^ 2 - 1 := by
              have h5 := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
              have hc0 : 0 ≤ (Real.sqrt 5 - 1) / 2 := by linarith only [hs5]
              have hc : ((Real.sqrt 5 - 1) / 2) ^ 2 + (Real.sqrt 5 - 1) / 2 - 1 = 0 := by
                linear_combination h5 / 4
              have hsq : ((Real.sqrt 5 - 1) / 2) ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hc0 hη1 2
              linarith only [hc, hsq, hη1]
            have hK : 0 ≤ 1 - 2 * α * η * (γ * τ ^ 2 + L + τ) := by
              have hpos : 0 < 2 * (γ * τ ^ 2 + L + τ) * η :=
                mul_pos (mul_pos two_pos (add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hγ.le (sq_nonneg τ)) hL0) hτ)) hη0
              rw [le_div_iff₀ hpos] at hα2
              linarith only [hα2]
            obtain ⟨ρ, hρpos, hρ1, hρ2, hρ3⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ γ * η ^ 2 * (1 - η) ∧
                ρ ≤ α * γ * η * (1 - η) * τ ∧ ρ ≤ α * η * (1 - η) * (1 - γ * τ) :=
              ⟨min (min (γ * η ^ 2 * (1 - η)) (α * γ * η * (1 - η) * τ)) (α * η * (1 - η) * (1 - γ * τ)),
                lt_min (lt_min (mul_pos (mul_pos hγ (pow_pos hη0 2)) h1η)
                  (mul_pos (mul_pos (mul_pos (mul_pos hα hγ) hη0) h1η) hτ))
                  (mul_pos (mul_pos (mul_pos hα hη0) h1η) (sub_pos.mpr hγτ)),
                (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
            have hcomb : ∀ (x w : E) (t : ℝ), x + t • (w - x) = t • w + (1 - t) • x := by
              intro x w t; simp only [smul_sub, sub_smul, one_smul]; abel
            have hreal : ∀ (nV nX nV' dXV dYV e2 dv dZY dXY dP nP' nPk I1 I2 gG gΘ gB dq : ℝ),
              0 ≤ dZY → 0 ≤ dXY → 0 ≤ dP → 0 ≤ dXV → 0 ≤ e2 →
              0 ≤ α * (gG + gΘ + gB) + I1 + I2 →
              gG ≤ L * dZY * dXY → gΘ ≤ dq * (τ * dXY) → dq ≤ dP + γ * τ * dZY →
              γ * gB ≤ (nP' - dP ^ 2 - nPk) / 2 →
              2 * I1 = nV - nX - dXV → 2 * (η * I2) = dXV - dYV - dXY ^ 2 →
              nV' = (1 - η) * nX + η * nV - η * (1 - η) * dXV →
              dYV = η ^ 2 * e2 → dv = (1 - η) ^ 2 * e2 →
              ρ * (dv + dZY ^ 2 + dP ^ 2) ≤
              (γ * η * nV + α * γ * η * (1 - η) * (γ * τ ^ 2 + L + τ) * dZY ^ 2 + α * η * (1 - η) * nP') -
              (γ * η * nV' + α * γ * η * (1 - η) * (γ * τ ^ 2 + L + τ) * dXY ^ 2 + α * η * (1 - η) * nPk) := by
              intro nV nX nV' dXV dYV e2 dv dZY dXY dP nP' nPk I1 I2 gG gΘ gB dq hdZY hdXY hdP hdXV he2 S1 hgG hgΘ hdq hgB F1 F2 F3 F4a F4b
              have hγ0 := hγ.le
              have hα0 := hα.le
              have hη0' := hη0.le
              have h1η' := h1η.le
              have hk1 : 0 ≤ 2 * α * γ * η * (1 - η) :=
                mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hα0) hγ0) hη0') h1η'
              have hk2 : 0 ≤ 2 * α * η * (1 - η) := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hα0) hη0') h1η'
              have hk3 : 0 ≤ 2 * γ * η * (1 - η) := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hγ0) hη0') h1η'
              have X1 := mul_nonneg hk3 S1
              have X2 : 0 ≤ 2 * α * γ * η * (1 - η) * ((L * dZY * dXY - gG) + (dq * (τ * dXY) - gΘ) +
                  τ * dXY * (dP + γ * τ * dZY - dq)) :=
                mul_nonneg hk1 (add_nonneg (add_nonneg (sub_nonneg.mpr hgG) (sub_nonneg.mpr hgΘ))
                  (mul_nonneg (mul_nonneg hτ.le hdXY) (sub_nonneg.mpr hdq)))
              have Q : 0 ≤ 2 * α * γ * η * (1 - η) * (L / 2 * (dZY - dXY) ^ 2 + τ / 2 * (dP - dXY) ^ 2 +
                  γ * τ ^ 2 / 2 * (dZY - dXY) ^ 2) :=
                mul_nonneg hk1 (add_nonneg (add_nonneg (mul_nonneg (div_nonneg hL0 zero_le_two) (sq_nonneg _))
                  (mul_nonneg (div_nonneg hτ.le zero_le_two) (sq_nonneg _)))
                  (mul_nonneg (div_nonneg (mul_nonneg hγ0 (sq_nonneg τ)) zero_le_two) (sq_nonneg _)))
              have X3 : 0 ≤ 2 * α * η * (1 - η) * ((nP' - dP ^ 2 - nPk) / 2 - γ * gB) :=
                mul_nonneg hk2 (sub_nonneg.mpr hgB)
              have n1 : 0 ≤ γ * (1 - η) * (1 - 2 * α * η * (γ * τ ^ 2 + L + τ)) * dXY ^ 2 :=
                mul_nonneg (mul_nonneg (mul_nonneg hγ0 h1η') hK) (sq_nonneg _)
              have n2 : 0 ≤ γ * (1 - η) * (η + η ^ 2 - 1) * dXV :=
                mul_nonneg (mul_nonneg (mul_nonneg hγ0 h1η') hηη) hdXV
              have n3 : 0 ≤ γ * η ^ 3 * (1 - η) * (2 - η) * e2 :=
                mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hγ0 (pow_nonneg hη0' 3)) h1η')
                  (sub_nonneg.mpr (hη2.le.trans one_le_two))) he2
              have hT : γ * η ^ 2 * (1 - η) * dv + α * γ * η * (1 - η) * τ * dZY ^ 2 + α * η * (1 - η) * (1 - γ * τ) * dP ^ 2 ≤
                  (γ * η * nV + α * γ * η * (1 - η) * (γ * τ ^ 2 + L + τ) * dZY ^ 2 + α * η * (1 - η) * nP') -
                  (γ * η * nV' + α * γ * η * (1 - η) * (γ * τ ^ 2 + L + τ) * dXY ^ 2 + α * η * (1 - η) * nPk) := by
                rw [← sub_nonneg]
                have hid : (γ * η * nV + α * γ * η * (1 - η) * (γ * τ ^ 2 + L + τ) * dZY ^ 2 + α * η * (1 - η) * nP') -
                    (γ * η * nV' + α * γ * η * (1 - η) * (γ * τ ^ 2 + L + τ) * dXY ^ 2 + α * η * (1 - η) * nPk) -
                    (γ * η ^ 2 * (1 - η) * dv + α * γ * η * (1 - η) * τ * dZY ^ 2 + α * η * (1 - η) * (1 - γ * τ) * dP ^ 2) =
                    2 * γ * η * (1 - η) * (α * (gG + gΘ + gB) + I1 + I2) +
                    2 * α * γ * η * (1 - η) * ((L * dZY * dXY - gG) + (dq * (τ * dXY) - gΘ) +
                      τ * dXY * (dP + γ * τ * dZY - dq)) +
                    2 * α * γ * η * (1 - η) * (L / 2 * (dZY - dXY) ^ 2 + τ / 2 * (dP - dXY) ^ 2 +
                      γ * τ ^ 2 / 2 * (dZY - dXY) ^ 2) +
                    2 * α * η * (1 - η) * ((nP' - dP ^ 2 - nPk) / 2 - γ * gB) +
                    γ * (1 - η) * (1 - 2 * α * η * (γ * τ ^ 2 + L + τ)) * dXY ^ 2 +
                    γ * (1 - η) * (η + η ^ 2 - 1) * dXV + γ * η ^ 3 * (1 - η) * (2 - η) * e2 := by
                  linear_combination (-γ * η * (1 - η)) * F1 + (-γ * (1 - η)) * F2 + (-γ * η) * F3 +
                    (γ * (1 - η)) * F4a + (-γ * η ^ 2 * (1 - η)) * F4b
                rw [hid]
                exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg X1 X2) Q) X3) n1) n2) n3
              have hdv0 : 0 ≤ dv := by rw [F4b]; exact mul_nonneg (sq_nonneg _) he2
              have r1 := mul_le_mul_of_nonneg_right hρ1 hdv0
              have r2 := mul_le_mul_of_nonneg_right hρ2 (sq_nonneg dZY)
              have r3 := mul_le_mul_of_nonneg_right hρ3 (sq_nonneg dP)
              linarith only [hT, r1, r2, r3]
            have hvec : ∀ (X Y Z V W V' a GY GZ : E) (Pk P' qk q' b TX TY TZ Ta : F) (jX jY ja : ℝ),
                jX - ja ≤ inner ℝ GY (a - X) + inner ℝ (X - V) (a - X) / α + (inner ℝ qk Ta - inner ℝ qk TX) →
                jY - jX ≤ inner ℝ GZ (X - Y) + inner ℝ (Y - W) (X - Y) / α + (inner ℝ q' TX - inner ℝ q' TY) →
                0 ≤ inner ℝ GY (Y - a) + jY - ja + inner ℝ b (TY - Ta) →
                inner ℝ Ta (qk - b) ≤ 0 →
                inner ℝ (P' + γ • TY - Pk) (b - Pk) ≤ 0 →
                inner ℝ (Pk + γ • TY - qk) (Pk - qk) ≤ 0 →
                ‖GZ - GY‖ ≤ L * ‖Z - Y‖ → ‖TX - TY‖ ≤ τ * ‖X - Y‖ → ‖TZ - TY‖ ≤ τ * ‖Z - Y‖ →
                ‖q' - qk‖ ≤ ‖P' + γ • TZ - (Pk + γ • TY)‖ →
                V = (1 - η) • Y + η • W → V' = (1 - η) • X + η • V →
                ρ * (‖W - V‖ ^ 2 + ‖Z - Y‖ ^ 2 + ‖P' - Pk‖ ^ 2) ≤
                (γ * η * ‖V - a‖ ^ 2 + α * γ * η * (1 - η) * (γ * τ ^ 2 + L + τ) * ‖Z - Y‖ ^ 2
                  + α * η * (1 - η) * ‖P' - b‖ ^ 2) -
                (γ * η * ‖V' - a‖ ^ 2 + α * γ * η * (1 - η) * (γ * τ ^ 2 + L + τ) * ‖Y - X‖ ^ 2
                  + α * η * (1 - η) * ‖Pk - b‖ ^ 2) := by
              intro X Y Z V W V' a GY GZ Pk P' qk q' b TX TY TZ Ta jX jY ja hA1 hB1 hMM1 hMM2 hP2 hP1 hLG hLΘ hLΘ2 hNE hv3 hv4
              have eG : inner ℝ GY (a - X) + inner ℝ GZ (X - Y) + inner ℝ GY (Y - a) =
                  inner ℝ (GZ - GY) (X - Y) := by
                simp only [inner_sub_left, inner_sub_right]; ring
              have eΘ : (inner ℝ qk Ta - inner ℝ qk TX) + (inner ℝ q' TX - inner ℝ q' TY) +
                  inner ℝ b (TY - Ta) = inner ℝ Ta (qk - b) + inner ℝ (q' - qk) (TX - TY) +
                  inner ℝ (b - qk) TY := by
                simp only [inner_sub_left, inner_sub_right]
                rw [real_inner_comm qk Ta, real_inner_comm b Ta]
                ring
              have hgG : inner ℝ (GZ - GY) (X - Y) ≤ L * ‖Z - Y‖ * ‖Y - X‖ := by
                have h1 := real_inner_le_norm (GZ - GY) (X - Y)
                rw [norm_sub_rev X Y] at h1
                have h2 := mul_le_mul_of_nonneg_right hLG (norm_nonneg (Y - X))
                linarith only [h1, h2]
              have hgΘ : inner ℝ (q' - qk) (TX - TY) ≤ ‖q' - qk‖ * (τ * ‖Y - X‖) := by
                have h1 := real_inner_le_norm (q' - qk) (TX - TY)
                rw [norm_sub_rev X Y] at hLΘ
                have h2 := mul_le_mul_of_nonneg_left hLΘ (norm_nonneg (q' - qk))
                linarith only [h1, h2]
              have hdq : ‖q' - qk‖ ≤ ‖P' - Pk‖ + γ * τ * ‖Z - Y‖ := by
                have e : P' + γ • TZ - (Pk + γ • TY) = (P' - Pk) + γ • (TZ - TY) := by
                  rw [smul_sub]; abel
                rw [e] at hNE
                have h1 := norm_add_le (P' - Pk) (γ • (TZ - TY))
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ] at h1
                have h3 := mul_le_mul_of_nonneg_left hLΘ2 hγ.le
                have e4 : γ * (τ * ‖Z - Y‖) = γ * τ * ‖Z - Y‖ := by ring
                linarith only [hNE, h1, h3, e4]
              have hgB : γ * inner ℝ (b - qk) TY ≤ (‖P' - b‖ ^ 2 - ‖P' - Pk‖ ^ 2 - ‖Pk - b‖ ^ 2) / 2 := by
                have e1 : inner ℝ (P' + γ • TY - Pk) (b - Pk) = inner ℝ (P' - Pk) (b - Pk) +
                    γ * inner ℝ TY (b - Pk) := by
                  rw [show P' + γ • TY - Pk = (P' - Pk) + γ • TY by abel, inner_add_left, real_inner_smul_left]
                have e2 : inner ℝ (Pk + γ • TY - qk) (Pk - qk) = ‖Pk - qk‖ ^ 2 +
                    γ * inner ℝ TY (Pk - qk) := by
                  rw [show Pk + γ • TY - qk = (Pk - qk) + γ • TY by abel, inner_add_left, real_inner_smul_left,
                    real_inner_self_eq_norm_sq]
                have e3 : inner ℝ (b - qk) TY = inner ℝ TY (b - Pk) + inner ℝ TY (Pk - qk) := by
                  rw [← inner_add_right, real_inner_comm]; congr 1; abel
                have F5 : 2 * inner ℝ (P' - Pk) (b - Pk) = ‖P' - Pk‖ ^ 2 + ‖Pk - b‖ ^ 2 - ‖P' - b‖ ^ 2 := by
                  have e : P' - b = (P' - Pk) - (b - Pk) := by abel
                  rw [e, norm_sub_sq_real (P' - Pk) (b - Pk), norm_sub_rev Pk b]; ring
                have h0 := sq_nonneg ‖Pk - qk‖
                rw [e1] at hP2
                rw [e2] at hP1
                rw [e3, mul_add]; linarith only [hP1, hP2, F5, h0]
              have F1 : 2 * inner ℝ (X - V) (a - X) = ‖V - a‖ ^ 2 - ‖X - a‖ ^ 2 - ‖X - V‖ ^ 2 := by
                have e : V - a = (X - a) - (X - V) := by abel
                rw [e, norm_sub_sq_real]
                have e2 : a - X = -(X - a) := by abel
                rw [e2, inner_neg_right, real_inner_comm]; ring
              have hYV : Y - V = η • (Y - W) := by
                rw [hv3]; simp only [smul_sub, sub_smul, one_smul]; abel
              have hWV : W - V = (1 - η) • (W - Y) := by
                rw [hv3]; simp only [smul_sub, sub_smul, one_smul]; abel
              have F2 : 2 * (η * inner ℝ (Y - W) (X - Y)) = ‖X - V‖ ^ 2 - ‖Y - V‖ ^ 2 - ‖Y - X‖ ^ 2 := by
                have e : X - V = (X - Y) + (Y - V) := by abel
                rw [e, norm_add_sq_real, hYV, real_inner_smul_right, norm_sub_rev Y X,
                  real_inner_comm (Y - W) (X - Y)]
                ring
              have F3 : ‖V' - a‖ ^ 2 = (1 - η) * ‖X - a‖ ^ 2 + η * ‖V - a‖ ^ 2 - η * (1 - η) * ‖X - V‖ ^ 2 := by
                have e : V' - a = (1 - η) • (X - a) + η • (V - a) := by
                  rw [hv4]; simp only [smul_sub, sub_smul, one_smul]; abel
                have e2 : X - V = (X - a) - (V - a) := by abel
                rw [e, e2, norm_add_sq_real, norm_sub_sq_real (X - a) (V - a), norm_smul, norm_smul, real_inner_smul_left,
                  real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hη0,
                  abs_of_pos h1η]
                ring
              have F4a : ‖Y - V‖ ^ 2 = η ^ 2 * ‖Y - W‖ ^ 2 := by
                rw [hYV, norm_smul, Real.norm_eq_abs, abs_of_pos hη0]; ring
              have F4b : ‖W - V‖ ^ 2 = (1 - η) ^ 2 * ‖Y - W‖ ^ 2 := by
                rw [hWV, norm_smul, Real.norm_eq_abs, abs_of_pos h1η, norm_sub_rev W Y]; ring
              have S1 : 0 ≤ inner ℝ (GZ - GY) (X - Y) + inner ℝ (q' - qk) (TX - TY) + inner ℝ (b - qk) TY
                  + inner ℝ (X - V) (a - X) / α + inner ℝ (Y - W) (X - Y) / α := by
                linarith only [hA1, hB1, hMM1, hMM2, eG, eΘ]
              have S1α : 0 ≤ α * (inner ℝ (GZ - GY) (X - Y) + inner ℝ (q' - qk) (TX - TY) + inner ℝ (b - qk) TY)
                  + inner ℝ (X - V) (a - X) + inner ℝ (Y - W) (X - Y) := by
                have h0 := mul_nonneg hα.le S1
                have hI : ∀ z : ℝ, α * (z / α) = z := fun z => mul_div_cancel₀ z hα.ne'
                rw [mul_add, mul_add, hI, hI] at h0
                exact h0
              exact hreal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
                (sq_nonneg _) (sq_nonneg _) S1α hgG hgΘ hdq hgB F1 F2 F3 F4a F4b
            have hlim : ∀ a K : ℝ, (∀ t : ℝ, 0 < t → t ≤ 1 → a ≤ t * K) → a ≤ 0 := by
              intro a K h
              have ht : Filter.Tendsto (fun t : ℝ => t * K) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
                have : Filter.Tendsto (fun t : ℝ => t * K) (nhds 0) (nhds (0 * K)) :=
                  (continuous_id.mul continuous_const).tendsto 0
                rw [zero_mul] at this
                exact this.mono_left nhdsWithin_le_nhds
              have hev : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), a ≤ t * K := by
                filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t ht
                exact h t ht.1 ht.2.le
              exact ge_of_tendsto ht hev
            set S : Set F := (ProperCone.innerDual (C : Set F) : Set F) with hS
            have hproj : ∀ x : F, CalamaiMore.Convergence.proj S x ∈ S ∧
                ∀ b ∈ S, inner ℝ (x - CalamaiMore.Convergence.proj S x) (b - CalamaiMore.Convergence.proj S x) ≤ 0 := by
              intro x
              have hne : S.Nonempty := (ProperCone.innerDual (C : Set F)).nonempty
              have hcl : IsClosed S := (ProperCone.innerDual (C : Set F)).isClosed
              have hcv : Convex ℝ S := (ProperCone.innerDual (C : Set F)).convex
              have hex : ∃ z ∈ S, ∀ w ∈ S, ‖z - x‖ ≤ ‖w - x‖ := by
                obtain ⟨z, hz, hmin⟩ := hcl.exists_infDist_eq_dist hne x
                refine ⟨z, hz, fun w hw => ?_⟩
                rw [← dist_eq_norm, ← dist_eq_norm, dist_comm z, dist_comm w, ← hmin]
                exact Metric.infDist_le_dist_of_mem hw
              have hP : CalamaiMore.Convergence.proj S x = Classical.choose hex := by
                unfold CalamaiMore.Convergence.proj CalamaiMore.Convergence.nearestPoint
                rw [dif_pos hex]
              obtain ⟨hz, hmin⟩ := Classical.choose_spec hex
              rw [hP]
              set z := Classical.choose hex
              refine ⟨hz, fun b hb => ?_⟩
              have key : ∀ t : ℝ, 0 < t → t ≤ 1 → 2 * inner ℝ (x - z) (b - z) ≤ t * ‖b - z‖ ^ 2 := by
                intro t ht0 ht1
                have hmem : z + t • (b - z) ∈ S := by
                  have := hcv hz hb (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
                  convert this using 1
                  simp only [smul_sub, sub_smul, one_smul]; abel
                have h1 := hmin _ hmem
                have h2 : ‖z - x‖ ^ 2 ≤ ‖z + t • (b - z) - x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
                have h3 : z + t • (b - z) - x = (z - x) + t • (b - z) := by abel
                rw [h3, norm_add_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, abs_of_pos ht0] at h2
                have h4 : inner ℝ (z - x) (b - z) = - inner ℝ (x - z) (b - z) := by
                  rw [← inner_neg_left, neg_sub]
                rw [h4] at h2
                have h5 : t * (2 * inner ℝ (x - z) (b - z)) ≤ t * (t * ‖b - z‖ ^ 2) := by linarith only [h2]
                exact le_of_mul_le_mul_left h5 ht0
              have := hlim (2 * inner ℝ (x - z) (b - z)) (‖b - z‖ ^ 2) key
              linarith only [this]
            -- convexity of J in real form
            have hJconv : ∀ x ∈ GoldenRatioVI.Fixed.effDom J, ∀ w ∈ GoldenRatioVI.Fixed.effDom J,
                ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
                J (t • w + (1 - t) • x) ≤ ((t * (J w).toReal + (1 - t) * (J x).toReal : ℝ) : EReal) := by
              intro x hx w hw t ht0 ht1
              have h1 : (w, (J w).toReal) ∈ {p : E × ℝ | J p.1 ≤ (p.2 : EReal)} := by
                show J w ≤ ((J w).toReal : EReal)
                rw [EReal.coe_toReal hw (hJbot w)]
              have h2 : (x, (J x).toReal) ∈ {p : E × ℝ | J p.1 ≤ (p.2 : EReal)} := by
                show J x ≤ ((J x).toReal : EReal)
                rw [EReal.coe_toReal hx (hJbot x)]
              have := hJcv h1 h2 ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
              simpa using this
            -- convexity of ⟨qq, Θ⟩ on U
            have hψcv : ∀ qq ∈ (ProperCone.innerDual (C : Set F) : Set F), ∀ x ∈ U, ∀ w ∈ U,
                ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
                inner ℝ qq (Θ (t • w + (1 - t) • x)) ≤ t * inner ℝ qq (Θ w) + (1 - t) * inner ℝ qq (Θ x) := by
              intro qq hqq x hx w hw t ht0 ht1
              have hc := hΘcv w hw x hx t ⟨ht0, ht1⟩
              have := (ProperCone.mem_innerDual.mp hqq) hc
              rw [inner_neg_left, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left] at this
              simp only [RCLike.conj_to_real] at this
              have e1 := real_inner_comm qq (Θ (t • w + (1 - t) • x))
              have e2 := real_inner_comm qq (Θ w)
              have e3 := real_inner_comm qq (Θ x)
              rw [e1, e2, e3] at this
              linarith only [this]
            -- first-order condition of the subproblem
            have hsub : ∀ (g : E) (qq : F) (vv x : E), qq ∈ (ProperCone.innerDual (C : Set F) : Set F) →
                ALAVI.IsSubproblemSol U J Θ α g qq vv x →
                x ∈ U ∧ J x ≠ ⊤ ∧ ∀ w ∈ U, J w ≠ ⊤ → ∀ t : ℝ, 0 < t → t ≤ 1 →
                  (J x).toReal - (J w).toReal ≤ inner ℝ g (w - x) + inner ℝ (x - vv) (w - x) / α +
                    (inner ℝ qq (Θ (x + t • (w - x))) - inner ℝ qq (Θ x)) / t + t * (‖w - x‖ ^ 2 / (2 * α)) := by
              intro g qq vv x hqq ⟨hxU, hmin⟩
              have hxJ : J x ≠ ⊤ := by
                intro hx
                have := hmin a0 ha0U
                rw [hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at this
                have h2 : ((inner ℝ g a0 + inner ℝ qq (Θ a0) + ‖a0 - vv‖ ^ 2 / (2 * α) : ℝ) : EReal) + J a0 ≠ ⊤ := by
                  rw [← EReal.coe_toReal ha0J (hJbot a0), ← EReal.coe_add]; exact EReal.coe_ne_top _
                exact h2 (top_le_iff.mp this)
              refine ⟨hxU, hxJ, fun w hwU hwJ t ht0 ht1 => ?_⟩
              set y := x + t • (w - x) with hy
              have hy' : y = t • w + (1 - t) • x := by
                rw [hy]; exact hcomb x w t
              have hyU : y ∈ U := by
                rw [hy']; exact hUcv hwU hxU ht0.le (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
              have hJy := hJconv x hxJ w hwJ t ht0.le ht1
              rw [← hy'] at hJy
              have hm := hmin y hyU
              have hyJ : J y ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hJy
              rw [← EReal.coe_toReal hxJ (hJbot x), ← EReal.coe_toReal hyJ (hJbot y), ← EReal.coe_add,
                ← EReal.coe_add, EReal.coe_le_coe_iff] at hm
              rw [← EReal.coe_toReal hyJ (hJbot y), EReal.coe_le_coe_iff] at hJy
              have hq : ‖y - vv‖ ^ 2 = ‖x - vv‖ ^ 2 + 2 * t * inner ℝ (x - vv) (w - x) + t ^ 2 * ‖w - x‖ ^ 2 := by
                have : y - vv = (x - vv) + t • (w - x) := by rw [hy]; abel
                rw [this, norm_add_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, abs_of_pos ht0]
                ring
              have hg : inner ℝ g y = inner ℝ g x + t * inner ℝ g (w - x) := by
                rw [hy, inner_add_right, inner_smul_right]
              rw [hq, hg] at hm
              have e : (‖x - vv‖ ^ 2 + 2 * t * inner ℝ (x - vv) (w - x) + t ^ 2 * ‖w - x‖ ^ 2) / (2 * α)
                  = ‖x - vv‖ ^ 2 / (2 * α) + t * (inner ℝ (x - vv) (w - x) / α) + t * (t * (‖w - x‖ ^ 2 / (2 * α))) := by
                ring
              rw [e] at hm
              have h1 : t * ((J x).toReal - (J w).toReal) ≤ t * (inner ℝ g (w - x) + inner ℝ (x - vv) (w - x) / α
                  + t * (‖w - x‖ ^ 2 / (2 * α))) + (inner ℝ qq (Θ y) - inner ℝ qq (Θ x)) := by
                linarith only [hm, hJy]
              have h2 : (J x).toReal - (J w).toReal - (inner ℝ g (w - x) + inner ℝ (x - vv) (w - x) / α
                  + t * (‖w - x‖ ^ 2 / (2 * α))) ≤ (inner ℝ qq (Θ y) - inner ℝ qq (Θ x)) / t := by
                rw [le_div_iff₀ ht0]; linarith only [h1]
              linarith only [h2]
            have hsub2 : ∀ (g : E) (qq : F) (vv x : E), qq ∈ (ProperCone.innerDual (C : Set F) : Set F) →
                ALAVI.IsSubproblemSol U J Θ α g qq vv x →
                x ∈ U ∧ J x ≠ ⊤ ∧ ∀ w ∈ U, J w ≠ ⊤ →
                  (J x).toReal - (J w).toReal ≤ inner ℝ g (w - x) + inner ℝ (x - vv) (w - x) / α +
                    (inner ℝ qq (Θ w) - inner ℝ qq (Θ x)) := by
              intro g qq vv x hqq hs
              obtain ⟨hxU, hxJ, h⟩ := hsub g qq vv x hqq hs
              refine ⟨hxU, hxJ, fun w hwU hwJ => ?_⟩
              have := hlim ((J x).toReal - (J w).toReal - (inner ℝ g (w - x) + inner ℝ (x - vv) (w - x) / α +
                    (inner ℝ qq (Θ w) - inner ℝ qq (Θ x)))) (‖w - x‖ ^ 2 / (2 * α)) (fun t ht0 ht1 => by
                have h1 := h w hwU hwJ t ht0 ht1
                have h2 := hψcv qq hqq x hxU w hwU t ht0.le ht1
                have e := hcomb x w t
                rw [e] at h1
                have h3 : (inner ℝ qq (Θ (t • w + (1 - t) • x)) - inner ℝ qq (Θ x)) / t ≤
                    inner ℝ qq (Θ w) - inner ℝ qq (Θ x) := by
                  rw [div_le_iff₀ ht0]; linarith only [h2]
                linarith only [h1, h3])
              linarith only [this]
            -- run facts
            have hrunU : ∀ m : ℕ, u (m + 2) ∈ U ∧ J (u (m + 2)) ≠ ⊤ := by
              intro m
              obtain ⟨_, hq, hs, _⟩ := hrun (m + 1) (Nat.succ_le_succ (Nat.zero_le _))
              have hqS : q (m + 1) ∈ (ProperCone.innerDual (C : Set F) : Set F) := by
                rw [hq]; exact (hproj _).1
              obtain ⟨h1, h2, _⟩ := hsub2 _ _ _ _ hqS hs
              exact ⟨h1, h2⟩
            have hrunP : ∀ m : ℕ, p (m + 2) ∈ (ProperCone.innerDual (C : Set F) : Set F) := by
              intro m
              obtain ⟨_, _, _, hp⟩ := hrun (m + 1) (Nat.succ_le_succ (Nat.zero_le _))
              rw [hp]; exact (hproj _).1
            have hrunQ : ∀ m : ℕ, q (m + 1) ∈ (ProperCone.innerDual (C : Set F) : Set F) := by
              intro m
              obtain ⟨_, hq, _, _⟩ := hrun (m + 1) (Nat.succ_le_succ (Nat.zero_le _))
              rw [hq]; exact (hproj _).1
            -- nonexpansive projection
            have hnexp : ∀ x y : F, ‖CalamaiMore.Convergence.proj S x - CalamaiMore.Convergence.proj S y‖ ≤ ‖x - y‖ := by
              intro x y
              obtain ⟨hx1, hx2⟩ := hproj x
              obtain ⟨hy1, hy2⟩ := hproj y
              have a1 := hx2 _ hy1
              have a2 := hy2 _ hx1
              set P := CalamaiMore.Convergence.proj S x
              set Q := CalamaiMore.Convergence.proj S y
              have h3 : ‖P - Q‖ ^ 2 ≤ inner ℝ (x - y) (P - Q) := by
                have e1 : inner ℝ (x - P) (Q - P) + inner ℝ (y - Q) (P - Q) = ‖P - Q‖ ^ 2 - inner ℝ (x - y) (P - Q) := by
                  rw [← real_inner_self_eq_norm_sq]
                  simp only [inner_sub_left, inner_sub_right]; rw [real_inner_comm P Q]; ring
                linarith only [a1, a2, e1]
              have h4 := real_inner_le_norm (x - y) (P - Q)
              by_cases h0 : ‖P - Q‖ = 0
              · rw [h0]; exact norm_nonneg _
              · have hpos : 0 < ‖P - Q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
                have e := sq ‖P - Q‖
                have h5 : ‖P - Q‖ * ‖P - Q‖ ≤ ‖x - y‖ * ‖P - Q‖ := by linarith only [h3, h4, e]
                exact le_of_mul_le_mul_right h5 hpos
            have hdesc : ∀ m : ℕ,
                ρ * (‖v (m + 2) - v (m + 3)‖ ^ 2 + ‖u (m + 2) - u (m + 3)‖ ^ 2 + ‖p (m + 2) - p (m + 3)‖ ^ 2) ≤
                (γ * η * ‖v (m + 3) - a0‖ ^ 2 + α * γ * η * (1 - η) * (γ * τ ^ 2 + L + τ) * ‖u (m + 2) - u (m + 3)‖ ^ 2
                  + α * η * (1 - η) * ‖p (m + 2) - b0‖ ^ 2) -
                (γ * η * ‖v (m + 4) - a0‖ ^ 2 + α * γ * η * (1 - η) * (γ * τ ^ 2 + L + τ) * ‖u (m + 3) - u (m + 4)‖ ^ 2
                  + α * η * (1 - η) * ‖p (m + 3) - b0‖ ^ 2) := by
              intro m
              obtain ⟨hv3, hq3, hs3, -⟩ := hrun (m + 3) (Nat.succ_le_succ (Nat.zero_le _))
              obtain ⟨hv4, -, -, -⟩ := hrun (m + 4) (Nat.succ_le_succ (Nat.zero_le _))
              obtain ⟨-, hq2, hs2, hp3⟩ := hrun (m + 2) (Nat.succ_le_succ (Nat.zero_le _))
              have hv3' : v (m + 3) = (1 - η) • u (m + 3) + η • v (m + 2) := hv3
              have hv4' : v (m + 4) = (1 - η) • u (m + 4) + η • v (m + 3) := hv4
              obtain ⟨hXU, hXJ⟩ := hrunU (m + 2)
              obtain ⟨hYU, hYJ⟩ := hrunU (m + 1)
              obtain ⟨hZU, -⟩ := hrunU m
              have hA1 := (hsub2 _ _ _ _ (hrunQ (m + 2)) hs3).2.2 a0 ha0U ha0J
              have hB1 := (hsub2 _ _ _ _ (hrunQ (m + 1)) hs2).2.2 (u (m + 4)) hXU hXJ
              have hP2 := (hproj (p (m + 2) + γ • Θ (u (m + 3)))).2 b0 hb0
              rw [← hp3] at hP2
              have hP1 := (hproj (p (m + 3) + γ • Θ (u (m + 3)))).2 (p (m + 3)) (hrunP (m + 1))
              rw [← hq3] at hP1
              have hNE := hnexp (p (m + 2) + γ • Θ (u (m + 2))) (p (m + 3) + γ • Θ (u (m + 3)))
              rw [← hq2, ← hq3] at hNE
              exact hvec (u (m + 4)) (u (m + 3)) (u (m + 2)) (v (m + 3)) (v (m + 2)) (v (m + 4)) a0
                (G (u (m + 3))) (G (u (m + 2))) (p (m + 3)) (p (m + 2)) (q (m + 3)) (q (m + 2)) b0
                (Θ (u (m + 4))) (Θ (u (m + 3))) (Θ (u (m + 2))) (Θ a0) _ _ _ hA1 hB1
                (hM1 _ hYU hYJ) (hM2 _ (hrunQ (m + 2))) hP2 hP1 (hGL _ hZU _ hYU) (hΘL _ hXU _ hYU)
                (hΘL _ hZU _ hYU) hNE hv3' hv4'
            have hc1 : 0 ≤ γ * η := mul_nonneg hγ.le hη0.le
            have hc2 : 0 ≤ α * γ * η * (1 - η) * (γ * τ ^ 2 + L + τ) :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hα.le hγ.le) hη0.le) h1η.le)
                (add_nonneg (add_nonneg (mul_nonneg hγ.le (sq_nonneg τ)) hL0) hτ.le)
            have hc3 : 0 ≤ α * η * (1 - η) := mul_nonneg (mul_nonneg hα.le hη0.le) h1η.le
            obtain ⟨Sq, hSq⟩ : ∃ Sq : ℕ → ℝ, ∀ k, Sq k =
                ‖v (k - 1) - v k‖ ^ 2 + ‖u (k - 1) - u k‖ ^ 2 + ‖p (k - 1) - p k‖ ^ 2 := ⟨_, fun _ => rfl⟩
            obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℕ → ℝ, ∀ m, Λ m = γ * η * ‖v (m + 3) - a0‖ ^ 2 +
                α * γ * η * (1 - η) * (γ * τ ^ 2 + L + τ) * ‖u (m + 2) - u (m + 3)‖ ^ 2 +
                α * η * (1 - η) * ‖p (m + 2) - b0‖ ^ 2 := ⟨_, fun _ => rfl⟩
            have hSq0 : ∀ k, 0 ≤ Sq k := fun k => by
              rw [hSq]; exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
            have hΛ0 : ∀ m, 0 ≤ Λ m := fun m => by
              rw [hΛ]
              exact add_nonneg (add_nonneg (mul_nonneg hc1 (sq_nonneg _)) (mul_nonneg hc2 (sq_nonneg _)))
                (mul_nonneg hc3 (sq_nonneg _))
            have hstep : ∀ m : ℕ, ρ * Sq (m + 3) ≤ Λ m - Λ (m + 1) := fun m => by
              rw [hSq, hΛ, hΛ]; exact hdesc m
            have hsum : ∀ n : ℕ, ρ * ∑ i ∈ Finset.range n, Sq (i + 3) ≤ Λ 0 - Λ n := by
              intro n
              induction n with
              | zero => rw [Finset.sum_range_zero, mul_zero, sub_self]
              | succ n ih =>
                rw [Finset.sum_range_succ, mul_add]
                linarith only [ih, hstep n]
            have hsS : Summable (fun i : ℕ => Sq (i + 3)) :=
              summable_of_sum_range_le (c := Λ 0 / ρ) (fun n => hSq0 _)
                (fun n => (le_div_iff₀' hρpos).mpr ((hsum n).trans (by linarith only [hΛ0 n])))
            have hfreq0 : ∀ ε : ℝ, 0 < ε → ∃ᶠ k : ℕ in Filter.atTop, Real.sqrt (k : ℝ) * Real.sqrt (Sq k) < ε := by
              intro ε hε
              rw [Filter.frequently_atTop]
              intro N
              by_contra hcon
              push Not at hcon
              have hshift := (summable_nat_add_iff N).mpr hsS
              have hg : Summable (fun i : ℕ => ε ^ 2 * (1 / ((i + N + 3 : ℕ) : ℝ))) := by
                refine Summable.of_nonneg_of_le
                  (fun i => mul_nonneg (sq_nonneg ε) (one_div_nonneg.mpr (Nat.cast_nonneg _))) (fun i => ?_) hshift
                have hb := hcon (i + N + 3) (Nat.le_add_left N i |>.trans (Nat.le_add_right _ 3))
                have hbpos : (0:ℝ) < ((i + N + 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
                have hsq : ε ^ 2 ≤ ((i + N + 3 : ℕ) : ℝ) * Sq (i + N + 3) := by
                  have h1 := pow_le_pow_left₀ hε.le hb 2
                  rwa [mul_pow, Real.sq_sqrt hbpos.le, Real.sq_sqrt (hSq0 _)] at h1
                rw [mul_one_div, div_le_iff₀ hbpos]
                linarith only [hsq]
              have hg2 := (summable_mul_left_iff (pow_pos hε 2).ne').mp hg
              have hg3 : Summable (fun i : ℕ => 1 / ((i + (N + 3) : ℕ) : ℝ)) := hg2
              exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (N + 3)).mp hg3)
            refine ⟨fun ε hε => (hfreq0 ε hε).mono (fun k hk => by rwa [hSq] at hk), ?_⟩
            rintro ⟨O, hO, hUO, hLipO⟩ ε hε
            have hDcv : Convex ℝ (U ∩ GoldenRatioVI.Fixed.effDom J) := by
              intro a ha b hb s t hs ht hst
              refine ⟨hUcv ha.1 hb.1 hs ht hst, ?_⟩
              obtain rfl : t = 1 - s := eq_sub_of_add_eq' hst
              have h := hJconv b hb.2 a ha.2 s hs (sub_nonneg.mp ht)
              exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h
            have hjcv : ∀ a ∈ U ∩ GoldenRatioVI.Fixed.effDom J, ∀ b ∈ U ∩ GoldenRatioVI.Fixed.effDom J,
                ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
                (J (t • a + (1 - t) • b)).toReal ≤ t * (J a).toReal + (1 - t) * (J b).toReal := by
              intro a ha b hb t ht0 ht1
              have h := hJconv b hb.2 a ha.2 t ht0 ht1
              have h2 := EReal.toReal_le_toReal h (hJbot _) (EReal.coe_ne_top _)
              rwa [EReal.toReal_coe] at h2
            have hjlsc : LowerSemicontinuousOn (fun w => (J w).toReal) (U ∩ GoldenRatioVI.Fixed.effDom J) := by
              intro x hx y hy
              have h1 : (y : EReal) < J x := by
                rw [← EReal.coe_toReal hx.2 (hJbot x)]; exact EReal.coe_lt_coe_iff.mpr hy
              have h2 := hJlsc x y h1
              filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with z hz hzD
              rw [← EReal.coe_toReal hzD.2 (hJbot z)] at hz
              exact EReal.coe_lt_coe_iff.mp hz
            have hKc : 0 < (L + γ * τ ^ 2) + 1 / α * (1 / (1 - η)) + 1 / γ :=
              add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg hL0 (mul_nonneg hγ.le (sq_nonneg τ))) (mul_pos (one_div_pos.mpr hα) (one_div_pos.mpr h1η)).le) (one_div_pos.mpr hγ)
            have hmain : ∀ m : ℕ, ∃ z ∈ KKTMap U C G J Θ (u (m + 3)) (p (m + 3)),
                Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ≤ ((L + γ * τ ^ 2) + 1 / α * (1 / (1 - η)) + 1 / γ) *
                  Real.sqrt (Sq (m + 3)) := by
              intro m
              obtain ⟨-, hq2, hs2, hp3⟩ := hrun (m + 2) (Nat.succ_le_succ (Nat.zero_le _))
              obtain ⟨hv3, -, -, -⟩ := hrun (m + 3) (Nat.succ_le_succ (Nat.zero_le _))
              have hv3' : v (m + 3) = (1 - η) • (u (m + 3)) + η • v (m + 2) := hv3
              obtain ⟨hxU, hxJ, hopt⟩ := hsub _ _ _ _ (hrunQ (m + 1)) hs2
              obtain ⟨hZU, -⟩ := hrunU m
              obtain ⟨M, hM, hMn, hMopt⟩ := hclarke O hO Θ τ hτ hLipO (U ∩ GoldenRatioVI.Fixed.effDom J) hDcv
                (fun y hy => hUO hy.1) (q (m + 2)) (fun w => (J w).toReal)
                (G (u (m + 2)) + (1 / α) • (u (m + 3) - v (m + 2))) (u (m + 3)) ⟨hxU, hxJ⟩ hjcv hjlsc
                (fun y hy => ⟨‖y - (u (m + 3))‖ ^ 2 / (2 * α), fun t ht0 ht1 => by
                  have h := hopt y hy.1 hy.2 t ht0 ht1
                  rw [inner_add_left, real_inner_smul_left, one_div_mul_eq_div]
                  linarith only [h]⟩)
              obtain ⟨hf, hf1, hf2, hf3⟩ : ∃ hf : F → E, (∀ w d, inner ℝ (hf w) d = inner ℝ w (M d)) ∧
                  (∀ w, ‖hf w‖ ≤ τ * ‖w‖) ∧ (∀ w w', hf w - hf w' = hf (w - w')) :=
                ⟨fun w => ContinuousLinearMap.adjoint M w, fun w d => ContinuousLinearMap.adjoint_inner_left M d w,
                  fun w => ((ContinuousLinearMap.adjoint M).le_opNorm w).trans (by
                    rw [LinearIsometryEquiv.norm_map]; exact mul_le_mul_of_nonneg_right hMn (norm_nonneg w)),
                  fun w w' => (map_sub (ContinuousLinearMap.adjoint M) w w').symm⟩
              refine ⟨(G (u (m + 3)) + -(G (u (m + 2)) + (1 / α) • (u (m + 3) - v (m + 2)) + hf (q (m + 2))) + hf (p (m + 3)),
                -Θ (u (m + 3)) + γ⁻¹ • (p (m + 2) + γ • Θ (u (m + 3)) - p (m + 3))), ⟨⟨_, _, ⟨hxU, hxJ, ?_⟩,
                ⟨M, hM, fun d => hf1 (p (m + 3)) d⟩, rfl⟩,
                ⟨_, ⟨hrunP (m + 1), ?_⟩, rfl⟩⟩, ?_⟩
              · intro y hyU
                by_cases hyJ : J y = ⊤
                · rw [hyJ]; exact le_top
                have h1 := hMopt y ⟨hyU, hyJ⟩
                have h2 : inner ℝ (-(G (u (m + 2)) + (1 / α) • (u (m + 3) - v (m + 2)) + hf (q (m + 2)))) (y - (u (m + 3))) =
                    -inner ℝ (G (u (m + 2)) + (1 / α) • (u (m + 3) - v (m + 2))) (y - (u (m + 3))) - inner ℝ (q (m + 2)) (M (y - (u (m + 3)))) := by
                  rw [inner_neg_left, inner_add_left, hf1]; ring
                rw [← EReal.coe_toReal hxJ (hJbot _), ← EReal.coe_toReal hyJ (hJbot _), ← EReal.coe_add,
                  EReal.coe_le_coe_iff]
                linarith only [h1, h2]
              · intro p' hp'
                rw [real_inner_smul_left]
                have h := (hproj (p (m + 2) + γ • Θ (u (m + 3)))).2 p' hp'
                rw [← hp3] at h
                exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hγ.le) h
              · -- norm bound
                have hz1 : G (u (m + 3)) + -(G (u (m + 2)) + (1 / α) • (u (m + 3) - v (m + 2)) + hf (q (m + 2))) + hf (p (m + 3)) =
                    (G (u (m + 3)) - G (u (m + 2))) + (-((1 / α) • (u (m + 3) - v (m + 2)))) + hf (p (m + 3) - q (m + 2)) := by
                  rw [← hf3]; abel
                have hz2 : -Θ (u (m + 3)) + γ⁻¹ • (p (m + 2) + γ • Θ (u (m + 3)) - p (m + 3)) = γ⁻¹ • (p (m + 2) - p (m + 3)) := by
                  rw [add_sub_right_comm, smul_add, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]; abel
                have hdv : v (m + 2) - v (m + 3) = (1 - η) • (v (m + 2) - (u (m + 3))) := by
                  rw [hv3']; simp only [smul_sub, sub_smul, one_smul]; abel
                have hdvn : ‖v (m + 2) - v (m + 3)‖ = (1 - η) * ‖(u (m + 3)) - v (m + 2)‖ := by
                  rw [hdv, norm_smul, Real.norm_eq_abs, abs_of_pos h1η, norm_sub_rev]
                have hpq : ‖p (m + 3) - q (m + 2)‖ ≤ γ * τ * ‖u (m + 2) - (u (m + 3))‖ := by
                  have h := hnexp (p (m + 2) + γ • Θ (u (m + 3))) (p (m + 2) + γ • Θ (u (m + 2)))
                  rw [← hp3, ← hq2, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
                    abs_of_pos hγ] at h
                  have h2 := hΘL (u (m + 3)) hxU (u (m + 2)) hZU
                  rw [norm_sub_rev (u (m + 3)) (u (m + 2))] at h2
                  have h3 := mul_le_mul_of_nonneg_left h2 hγ.le
                  linarith only [h, h3]
                have hS : 0 ≤ ‖v (m + 2) - v (m + 3)‖ ^ 2 + ‖u (m + 2) - (u (m + 3))‖ ^ 2 + ‖p (m + 2) - p (m + 3)‖ ^ 2 :=
                  add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
                have hle3 : ∀ a b c : ℝ, a ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ∧ b ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ∧
                    c ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c =>
                  ⟨Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg b, sq_nonneg c]),
                    Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg a, sq_nonneg c]),
                    Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg a, sq_nonneg b])⟩
                obtain ⟨hdVR, hdUR, hdPR⟩ := hle3 ‖v (m + 2) - v (m + 3)‖ ‖u (m + 2) - (u (m + 3))‖ ‖p (m + 2) - p (m + 3)‖
                have hn1 : ‖G (u (m + 3)) + -(G (u (m + 2)) + (1 / α) • (u (m + 3) - v (m + 2)) + hf (q (m + 2))) + hf (p (m + 3))‖ ≤
                    ((L + γ * τ ^ 2) + 1 / α * (1 / (1 - η))) * Real.sqrt (‖v (m + 2) - v (m + 3)‖ ^ 2 + ‖u (m + 2) - (u (m + 3))‖ ^ 2 + ‖p (m + 2) - p (m + 3)‖ ^ 2) := by
                  rw [hz1]
                  have e1 := hGL (u (m + 3)) hxU (u (m + 2)) hZU
                  rw [norm_sub_rev (u (m + 3)) (u (m + 2))] at e1
                  have e2 : ‖-((1 / α) • (u (m + 3) - v (m + 2)))‖ = 1 / α * ‖(u (m + 3)) - v (m + 2)‖ := by
                    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hα)]
                  have e2b : ‖(u (m + 3)) - v (m + 2)‖ ≤ 1 / (1 - η) * Real.sqrt (‖v (m + 2) - v (m + 3)‖ ^ 2 + ‖u (m + 2) - (u (m + 3))‖ ^ 2 + ‖p (m + 2) - p (m + 3)‖ ^ 2) := by
                    rw [one_div_mul_eq_div, le_div_iff₀ h1η]
                    linarith only [hdvn, hdVR]
                  have e2c := mul_le_mul_of_nonneg_left e2b (one_div_pos.mpr hα).le
                  have e3 := (hf2 (p (m + 3) - q (m + 2))).trans (mul_le_mul_of_nonneg_left hpq hτ.le)
                  have e4 : ‖(G (u (m + 3)) - G (u (m + 2))) + (-((1 / α) • (u (m + 3) - v (m + 2)))) + hf (p (m + 3) - q (m + 2))‖ ≤
                      ‖G (u (m + 3)) - G (u (m + 2))‖ + ‖-((1 / α) • (u (m + 3) - v (m + 2)))‖ + ‖hf (p (m + 3) - q (m + 2))‖ :=
                    norm_add₃_le
                  have f1 := mul_le_mul_of_nonneg_left hdUR (add_nonneg hL0 (mul_nonneg hγ.le (sq_nonneg τ)))
                  have e5 : τ * (γ * τ * ‖u (m + 2) - (u (m + 3))‖) = γ * τ ^ 2 * ‖u (m + 2) - (u (m + 3))‖ := by ring
                  rw [e2] at e4
                  linarith only [e1, e3, e4, f1, e2c, e5]
                have hn2 : ‖-Θ (u (m + 3)) + γ⁻¹ • (p (m + 2) + γ • Θ (u (m + 3)) - p (m + 3))‖ ≤ 1 / γ * Real.sqrt (‖v (m + 2) - v (m + 3)‖ ^ 2 + ‖u (m + 2) - (u (m + 3))‖ ^ 2 + ‖p (m + 2) - p (m + 3)‖ ^ 2) := by
                  rw [hz2, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hγ), ← one_div]
                  exact mul_le_mul_of_nonneg_left hdPR (le_of_lt (one_div_pos.mpr hγ))
                have hsq : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a ^ 2 + b ^ 2) ≤ a + b := by
                  intro a b ha hb
                  rw [show a + b = Real.sqrt ((a + b) ^ 2) from (Real.sqrt_sq (add_nonneg ha hb)).symm]
                  have hab := mul_nonneg ha hb
                  exact Real.sqrt_le_sqrt (by linarith only [hab])
                rw [hSq]
                refine (hsq _ _ (norm_nonneg _) (norm_nonneg _)).trans ?_
                show _ ≤ _ * Real.sqrt (‖v (m + 2) - v (m + 3)‖ ^ 2 + ‖u (m + 2) - (u (m + 3))‖ ^ 2 + ‖p (m + 2) - p (m + 3)‖ ^ 2)
                linarith only [hn1, hn2]
            have hf := hfreq0 (ε / ((L + γ * τ ^ 2) + 1 / α * (1 / (1 - η)) + 1 / γ)) (div_pos hε hKc)
            refine (hf.and_eventually (Filter.eventually_ge_atTop 3)).mono ?_
            rintro k ⟨hk, hk3⟩
            obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, (Nat.sub_add_cancel hk3).symm⟩
            obtain ⟨z, hz, hzn⟩ := hmain m
            refine ⟨z, hz, ?_⟩
            rw [lt_div_iff₀ hKc] at hk
            have h0 := Real.sqrt_nonneg ((m + 3 : ℕ) : ℝ)
            have h1 := mul_le_mul_of_nonneg_left hzn h0
            push_cast at hk h1 ⊢
            linarith only [h1, hk]
