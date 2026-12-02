-- Prove2me | solution 1 for WassInvCov.Shrinkage.phi16b_unique_root
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T14:33:41.895719+00:00
-- url     : https://prove2.me/submissions/984451ff-f977-4015-b5ee-0e20b1098f36

import Mathlib
import Definitions.hex_6a.hex_0c.Def_WassInvCov_Shrinkage_Setting

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

open WassInvCov.Shrinkage
set_option linter.unusedVariables false

private theorem sqrt_delta_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    Real.sqrt (u^2 + 4*u) - u ≤ Real.sqrt (v^2 + 4*v) - v := by
  have hv := hu.trans huv
  let s := Real.sqrt (u^2 + 4*u)
  let t := Real.sqrt (v^2 + 4*v)
  let d := v - u
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hd0 : 0 ≤ d := sub_nonneg.mpr huv
  have hs : s^2 = u^2 + 4*u := Real.sq_sqrt (by positivity)
  have ht : t^2 = v^2 + 4*v := Real.sq_sqrt (by positivity)
  have hsbound : s ≤ u+2 := le_of_sq_le_sq (by rw [hs]; nlinarith) (by positivity)
  have hprod := mul_le_mul_of_nonneg_right hsbound hd0
  have hsq : (s + d)^2 ≤ t^2 := calc
    (s+d)^2 = s^2 + 2*(s*d) + d^2 := by ring
    _ ≤ s^2 + 2*((u+2)*d) + d^2 := by linarith only [hprod]
    _ = t^2 := by rw [hs,ht]; dsimp [d]; ring
  have hsdt := (sq_le_sq₀ (add_nonneg hs0 hd0) ht0).mp hsq
  change s-u ≤ t-v
  dsimp [d] at hsdt
  linarith only [hsdt]

theorem solution {p : ℕ} (hp : 0 < p) (ρ : ℝ) (hρ : 0 < ρ)
    (lam : Fin p → ℝ) (hlam : ∀ i, 0 ≤ lam i) :
    (∃! γ : ℝ, 0 ≤ γ ∧ phi16b ρ lam γ = 0) ∧
      ∀ γ : ℝ, 0 ≤ γ → phi16b ρ lam γ = 0 → 0 < γ := by
  let d (i : Fin p) (x : ℝ) :=
    Real.sqrt ((lam i * x)^2 + 4*(lam i*x)) - lam i * x
  have hsplit (x : ℝ) : phi16b ρ lam x =
      ρ^2*x - (p : ℝ) + (1/2) * ∑ i, d i x := by
    unfold phi16b
    have hrad (i : Fin p) : lam i ^ 2 * x ^ 2 + 4 * lam i * x =
        (lam i * x)^2 + 4*(lam i*x) := by ring
    simp only [d, hrad, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  have h0 : phi16b ρ lam 0 = -(p : ℝ) := by
    simp [hsplit, d]
  have hmono (i : Fin p) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : d i a ≤ d i b :=
    sqrt_delta_mono (mul_nonneg (hlam i) ha) (mul_le_mul_of_nonneg_left hab (hlam i))
  have hstrict : StrictMonoOn (phi16b ρ lam) (Set.Ici 0) := by
    intro a ha b hb hab
    have hsums : (∑ i, d i a) ≤ ∑ i, d i b := Finset.sum_le_sum (fun i _ => hmono i ha hab.le)
    have hlin := mul_lt_mul_of_pos_left hab (sq_pos_of_pos hρ)
    rw [hsplit a, hsplit b]
    linarith only [hsums,hlin]
  have hcont : Continuous (phi16b ρ lam) := by
    unfold phi16b
    fun_prop
  let B : ℝ := ((p : ℝ) + 1) / ρ^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hρ2 : 0 < ρ^2 := sq_pos_of_pos hρ
  have hmul : ρ^2 * B = (p : ℝ) + 1 := by
    dsimp [B]
    field_simp
  have hsumB : 0 ≤ ∑ i, d i B := Finset.sum_nonneg (fun i _ => by
    have h := hmono i (a := 0) (b := B) le_rfl hB
    simpa [d] using h)
  have hphB : 0 ≤ phi16b ρ lam B := by
    rw [hsplit,hmul]
    linarith only [hsumB]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hph0 : phi16b ρ lam 0 ≤ 0 := by rw [h0]; linarith only [hpR]
  obtain ⟨γ, hγ, hγroot⟩ := intermediate_value_Icc hB hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (phi16b ρ lam 0) (phi16b ρ lam B) from ⟨hph0,hphB⟩)
  constructor
  · refine ⟨γ, ⟨hγ.1,hγroot⟩, ?_⟩
    intro y hy
    exact hstrict.injOn hy.1 hγ.1 (hy.2.trans hγroot.symm)
  · intro y hy hyr
    by_contra! h
    have hyz : y = 0 := le_antisymm h hy
    rw [hyz,h0] at hyr
    linarith only [hpR,hyr]

