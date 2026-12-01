-- Prove2me | solution 1 for MonotoneMVJump.Compare.theorem_7
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:42:15.116444+00:00
-- url     : https://prove2.me/submissions/ba76715c-a7b0-49ea-80ad-10d8f868e46f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_0a.hex_e6.Def_MonotoneMVJump_Compare_PDE
import Theorems.hex_74.hex_7a.Thm_MonotoneMVJump_Compare_theorem_6
import Theorems.hex_08.hex_99.Thm_MonotoneMVJump_Compare_rep_37

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

open MonotoneMVJump.Compare

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Market Ω) (hM : M.Standing)
    (hP1 : PropOneConditions M) (G : ℝ → ℝ → ℝ) (hG : IsGSolution M G)
    (t : ℝ≥0) (ht : t < M.T) (z : ℝ) (Z : ℝ≥0 → Ω → ℝ) (hZ : M.IsFactor t z Z)
    (θ : ℝ) (hθ : 0 < θ) (x : ℝ) (R : ℝ≥0 → Ω → ℝ) (hR : IsRProcess M G t Z R)
    (hER : ∫ ω, R M.T ω ∂M.P ≠ 1) (hVar : 0 < variance (R M.T) M.P) :
    let ER := ∫ ω, R M.T ω ∂M.P
    let cstar : ℝ → ℝ := fun A => (A - x) * (ER / (1 - ER))
    let Pair : ℝ → (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → Prop := fun D π X =>
      (∀ᵐ ω ∂M.P, ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → π s ω = problem3Strategy M G D Z X s ω) ∧
        M.AdmB t x Z π X
    (∀ D : ℝ, ∃ π X : ℝ≥0 → Ω → ℝ, Pair D π X) ∧
      (∀ (A c : ℝ) (π X : ℝ≥0 → Ω → ℝ), Pair (A + c) π X →
        (∫ ω, X M.T ω ∂M.P = A ↔ c = cstar A)) ∧
      ∀ Astar : ℝ,
        (∀ (A : ℝ) (π X π' X' : ℝ≥0 → Ω → ℝ), Pair (A + cstar A) π X →
            Pair (Astar + cstar Astar) π' X' → M.mvU θ (X M.T) ≤ M.mvU θ (X' M.T)) ↔
          Astar + cstar Astar = x + 1 / θ * ((1 - ER) / variance (R M.T) M.P) := by
  intro ER cstar Pair
  have hP : IsProbabilityMeasure M.P := hM.prob
  set V := variance (R M.T) M.P with hV
  have h1E : 1 - ER ≠ 0 := fun h => hER (by simp only [ER] at h; linarith)
  -- `R_T ∈ L²`
  have hmeas : AEStronglyMeasurable (R M.T) M.P :=
    ((hR.1 M.T).mono (M.filt.le M.T)).aestronglyMeasurable
  have hL2 : MemLp (R M.T) 2 M.P := by
    rw [← evariance_lt_top_iff_memLp hmeas]
    by_contra h
    rw [not_lt, top_le_iff] at h
    have : V = 0 := by simp only [V, variance, h, ENNReal.toReal_top]
    linarith
  have hint : Integrable (R M.T) M.P := hL2.integrable one_le_two
  -- every pair has terminal wealth `D + (x − D) R_T`
  have hrep : ∀ D π X, Pair D π X →
      ∫ ω, X M.T ω ∂M.P = D + (x - D) * ER ∧ variance (X M.T) M.P = (x - D) ^ 2 * V := by
    intro D π X ⟨hπ, hX⟩
    have hae := rep_37 M hM hP1 G hG t ht z Z hZ x D π X hπ hX R hR M.T ht.le le_rfl
    constructor
    · rw [integral_congr_ae hae, integral_add (integrable_const _) (hint.const_mul _),
        integral_const, integral_const_mul]
      simp [ER]
    · rw [variance_congr hae]
      rw [variance_const_add (hmeas.const_mul _), variance_const_mul]
  have hU : ∀ D π X, Pair D π X →
      M.mvU θ (X M.T) = D + (x - D) * ER - θ / 2 * ((x - D) ^ 2 * V) := by
    intro D π X h
    obtain ⟨h1, h2⟩ := hrep D π X h
    unfold Market.mvU; rw [h1, h2]
  have hex : ∀ D : ℝ, ∃ π X : ℝ≥0 → Ω → ℝ, Pair D π X := fun D =>
    (theorem_6 M hM hP1 G hG t ht z Z hZ x D).1
  refine ⟨hex, ?_, ?_⟩
  · intro A c π X h
    rw [(hrep _ _ _ h).1]
    simp only [cstar]
    constructor
    · intro h'
      field_simp
      linear_combination h'
    · intro h'
      rw [h']
      field_simp
      ring
  · intro Astar
    -- the utility of the target `A` is the concave quadratic `q A`
    have hk : 0 < θ * V / (1 - ER) ^ 2 := by
      have : 0 < (1 - ER) ^ 2 := by positivity
      positivity
    set k := θ * V / (1 - ER) ^ 2 with hkdef
    have hq : ∀ A π X, Pair (A + cstar A) π X →
        M.mvU θ (X M.T) = A - k / 2 * (A - x) ^ 2 := by
      intro A π X h
      rw [hU _ _ _ h]
      simp only [cstar, k]
      field_simp
      ring
    have hD : ∀ A : ℝ, A + cstar A = x + (A - x) / (1 - ER) := by
      intro A; simp only [cstar]; field_simp; ring
    constructor
    · intro hmax
      obtain ⟨π', X', h'⟩ := hex (Astar + cstar Astar)
      set A0 := x + 1 / k
      obtain ⟨π, X, h⟩ := hex (A0 + cstar A0)
      have := hmax A0 π X π' X' h h'
      rw [hq _ _ _ h, hq _ _ _ h'] at this
      have hsq : k * (Astar - x - 1 / k) ^ 2 ≤ 0 := by
        have hk' : k ≠ 0 := hk.ne'
        have e : k * (Astar - x - 1 / k) ^ 2
            = 2 * ((A0 - k / 2 * (A0 - x) ^ 2) - (Astar - k / 2 * (Astar - x) ^ 2)) := by
          simp only [A0]; field_simp; ring
        rw [e]; linarith
      have h0 : (Astar - x - 1 / k) ^ 2 = 0 := by
        have := (mul_nonpos_iff.mp hsq)
        rcases this with ⟨_, h⟩ | ⟨h, _⟩
        · exact le_antisymm h (sq_nonneg _)
        · exact absurd h (not_le.mpr hk)
      have hA : Astar = x + 1 / k := by
        have := pow_eq_zero_iff (two_ne_zero) |>.mp h0
        linarith
      rw [hD, hA]
      simp only [k]
      field_simp
      ring
    · intro hform A π X π' X' h h'
      rw [hq _ _ _ h, hq _ _ _ h']
      rw [hD] at hform
      have hA : Astar = x + 1 / k := by
        simp only [k]
        have e : (Astar - x) / (1 - ER) = 1 / θ * ((1 - ER) / V) := by linarith
        field_simp at e ⊢
        linear_combination e
      have hk' : k ≠ 0 := hk.ne'
      have e : (Astar - k / 2 * (Astar - x) ^ 2) - (A - k / 2 * (A - x) ^ 2)
          = k / 2 * (A - Astar) ^ 2 := by
        rw [hA]; field_simp; ring
      nlinarith [sq_nonneg (A - Astar)]
