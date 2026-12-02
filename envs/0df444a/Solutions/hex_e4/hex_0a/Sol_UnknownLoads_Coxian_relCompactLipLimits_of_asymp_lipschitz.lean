-- Prove2me | solution 1 for UnknownLoads.Coxian.relCompactLipLimits_of_asymp_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:46:51.29694+00:00
-- url     : https://prove2.me/submissions/9625434c-d591-4cef-80b7-60ca5d34953c

import Mathlib
import Definitions.hex_bf.hex_6e.Def_UnknownLoads_Coxian_NicePaths

-- ===== D_Compact =====

open MeasureTheory Filter Topology

namespace UnknownLoads.Coxian

/-- Limits of eventually `ε`-Lipschitz sequences are Lipschitz. -/
lemma lipschitz_of_limit {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {S : Set ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hconv : ∀ t ∈ S, Tendsto (fun k => f k t) atTop (𝓝 (g t)))
    (hlip : ∀ ε > 0, ∀ᶠ k in atTop, ∀ t ∈ S, ∀ t' ∈ S, |f k t - f k t'| ≤ L * |t - t'| + ε) :
    LipschitzOnWith ⟨L, hL⟩ g S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht t' ht'
  simp only [Real.dist_eq]
  apply le_of_forall_pos_le_add
  intro ε hε
  have hlim : Tendsto (fun k => |f k t - f k t'|) atTop (𝓝 (|g t - g t'|)) :=
    ((hconv t ht).sub (hconv t' ht')).abs
  apply le_of_tendsto hlim
  filter_upwards [hlip ε hε] with k hk
  exact hk t ht t' ht'

/-- **Arzelà–Ascoli for asymptotically Lipschitz sequences.** A sequence of paths
`F n : ℝ → X → ℝ` (with `X` countable) whose coordinates are uniformly bounded on `[0, T]` and
asymptotically Lipschitz (for every `ε > 0`, eventually `|F n t x - F n t' x| ≤ L |t - t'| + ε`)
is relatively compact with respect to coordinatewise uniform convergence on `[0, T]`, and every
subsequential limit has Lipschitz coordinates. -/
theorem relCompactLipLimits_of_asymp_lipschitz {X : Type*} [Countable X] (F : ℕ → ℝ → X → ℝ)
    (T : ℝ) (hbdd : ∀ x, ∃ M : ℝ, ∀ n, ∀ t ∈ Set.Icc 0 T, |F n t x| ≤ M)
    (hlip : ∀ x, ∃ L : ℝ, 0 ≤ L ∧ ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 T,
      ∀ t' ∈ Set.Icc 0 T, |F n t x - F n t' x| ≤ L * |t - t'| + ε) :
    RelCompactLipLimits F T := by
  constructor
  · intro φ hφ
    rcases lt_or_ge T 0 with hT | hT
    · refine ⟨id, strictMono_id, fun _ _ => 0, fun x => ?_⟩
      have : Set.Icc (0 : ℝ) T = ∅ := Set.Icc_eq_empty (by linarith)
      rw [this]; exact tendstoUniformlyOn_empty
    choose M hM using hbdd
    let c : ℚ → ℝ := fun r => max 0 (min (r : ℝ) T)
    have hc : ∀ r, c r ∈ Set.Icc 0 T := fun r => ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
    let a : ℕ → (ℚ × X → ℝ) := fun n y => F (φ n) (c y.1) y.2
    let K : Set (ℚ × X → ℝ) := Set.pi Set.univ (fun y => Set.Icc (-M y.2) (M y.2))
    have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
    have haK : ∀ n, a n ∈ K := by
      intro n y _
      have := hM y.2 (φ n) (c y.1) (hc y.1)
      exact abs_le.mp this
    obtain ⟨b, -, ψ, hψ, hab⟩ := hK.tendsto_subseq haK
    have hab' : ∀ y, Tendsto (fun k => a (ψ k) y) atTop (𝓝 (b y)) := fun y =>
      (continuous_apply y).continuousAt.tendsto.comp hab
    -- uniform Cauchy property, coordinatewise
    have hcauchy : ∀ x, UniformCauchySeqOn (fun k t => F (φ (ψ k)) t x) atTop (Set.Icc 0 T) := by
      intro x
      obtain ⟨L, hL0, hLx⟩ := hlip x
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      set δ : ℝ := ε / (5 * (L + 1)) with hδ
      have hδpos : 0 < δ := by positivity
      have hLδ : L * δ < ε / 5 := by
        rw [hδ]
        have : L * (ε / (5 * (L + 1))) = ε / 5 * (L / (L + 1)) := by field_simp
        rw [this]
        have : L / (L + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
        nlinarith
      -- finite rational δ-net of [0, T]
      obtain ⟨R, hR⟩ := isCompact_Icc.elim_finite_subcover (fun r : ℚ => Metric.ball (r : ℝ) δ)
        (fun _ => Metric.isOpen_ball) (by
          intro t _
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - δ < t + δ by linarith)
          refine Set.mem_iUnion.mpr ⟨q, ?_⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith)
      -- eventual Cauchy on the net
      have hnet : ∀ r ∈ R, ∀ᶠ N in atTop, ∀ m ≥ N, ∀ n ≥ N,
          |a (ψ m) (r, x) - a (ψ n) (r, x)| < ε / 5 := by
        intro r _
        have hcs := (hab' (r, x)).cauchySeq
        rw [Metric.cauchySeq_iff] at hcs
        obtain ⟨N, hN⟩ := hcs (ε / 5) (by positivity)
        filter_upwards [eventually_ge_atTop N] with N' hN' m hm n hn
        have := hN m (le_trans hN' hm) n (le_trans hN' hn)
        rwa [Real.dist_eq] at this
      have hnet' := (Finset.eventually_all R).mpr hnet
      have hlipk : ∀ᶠ k in atTop, ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T,
          |F (φ (ψ k)) t x - F (φ (ψ k)) t' x| ≤ L * |t - t'| + ε / 5 :=
        ((hφ.comp hψ).tendsto_atTop).eventually (hLx (ε / 5) (by positivity))
      obtain ⟨N1, hN1⟩ := eventually_atTop.mp hnet'
      obtain ⟨N2, hN2⟩ := eventually_atTop.mp hlipk
      refine ⟨max N1 N2, fun m hm n hn t ht => ?_⟩
      have hm1 : N1 ≤ m := le_trans (le_max_left _ _) hm
      have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
      have hm2 : N2 ≤ m := le_trans (le_max_right _ _) hm
      have hn2 : N2 ≤ n := le_trans (le_max_right _ _) hn
      obtain ⟨r, hrR, hr⟩ := Set.mem_iUnion₂.mp (hR ht)
      rw [Metric.mem_ball, Real.dist_eq] at hr
      have hct : |c r - t| < δ := by
        have h1 : c r - t ≤ (r : ℝ) - t ∨ c r = 0 := by
          by_cases h : (r : ℝ) ≤ T
          · by_cases h' : 0 ≤ (r : ℝ)
            · left; simp [c, min_eq_left h, max_eq_right h']
            · right; simp only [c, min_eq_left h]; exact max_eq_left (by linarith)
          · left
            have : c r = T := by simp only [c]; rw [min_eq_right (by linarith), max_eq_right hT]
            rw [this]; linarith
        have h2 : (r : ℝ) - t ≤ c r - t ∨ c r = T := by
          by_cases h : 0 ≤ (r : ℝ)
          · by_cases h' : (r : ℝ) ≤ T
            · left; simp [c, min_eq_left h', max_eq_right h]
            · right; simp only [c]; rw [min_eq_right (by linarith), max_eq_right hT]
          · left
            have : c r = 0 := by
              simp only [c]; exact max_eq_left (le_trans (min_le_left _ _) (by linarith))
            rw [this]; linarith
        rw [abs_lt] at hr ⊢
        constructor
        · rcases h2 with h2 | h2
          · linarith
          · rw [h2]; linarith [ht.2]
        · rcases h1 with h1 | h1
          · linarith
          · rw [h1]; linarith [ht.1]
      have e1 := hN2 m hm2 t ht (c r) (hc r)
      have e2 := hN2 n hn2 (c r) (hc r) t ht
      have e3 := hN1 N1 le_rfl r hrR m hm1 n hn1
      have habs : |t - c r| < δ := by rw [abs_sub_comm]; exact hct
      have hLt : L * |t - c r| ≤ L * δ := mul_le_mul_of_nonneg_left habs.le hL0
      have hLt' : L * |c r - t| ≤ L * δ := by rw [abs_sub_comm]; exact hLt
      rw [Real.dist_eq]
      simp only [a] at e3
      calc |F (φ (ψ m)) t x - F (φ (ψ n)) t x|
          ≤ |F (φ (ψ m)) t x - F (φ (ψ m)) (c r) x| +
            |F (φ (ψ m)) (c r) x - F (φ (ψ n)) (c r) x| +
            |F (φ (ψ n)) (c r) x - F (φ (ψ n)) t x| := by
            have := abs_sub_le (F (φ (ψ m)) t x) (F (φ (ψ m)) (c r) x) (F (φ (ψ n)) t x)
            have := abs_sub_le (F (φ (ψ m)) (c r) x) (F (φ (ψ n)) (c r) x) (F (φ (ψ n)) t x)
            linarith
        _ < ε := by linarith
    refine ⟨ψ, hψ, fun t x => limUnder atTop (fun k => F (φ (ψ k)) t x), fun x => ?_⟩
    apply (hcauchy x).tendstoUniformlyOn_of_tendsto
    intro t ht
    exact ((hcauchy x).cauchySeq ht).tendsto_limUnder
  · intro φ hφ g hg x
    obtain ⟨L, hL0, hLx⟩ := hlip x
    refine ⟨⟨L, hL0⟩, lipschitz_of_limit hL0 (fun t ht => (hg x).tendsto_at ht) ?_⟩
    intro ε hε
    exact hφ.tendsto_atTop.eventually (hLx ε hε)

end UnknownLoads.Coxian

open MeasureTheory Filter Topology

theorem solution {X : Type*} [Countable X]
    (F : ℕ → ℝ → X → ℝ) (T : ℝ) (hbdd : ∀ x, ∃ M : ℝ, ∀ n, ∀ t ∈ Set.Icc 0 T, |F n t x| ≤ M)
    (hlip : ∀ x, ∃ L : ℝ, 0 ≤ L ∧ ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 T,
      ∀ t' ∈ Set.Icc 0 T, |F n t x - F n t' x| ≤ L * |t - t'| + ε) :
    UnknownLoads.Coxian.RelCompactLipLimits F T :=
  UnknownLoads.Coxian.relCompactLipLimits_of_asymp_lipschitz F T hbdd hlip
