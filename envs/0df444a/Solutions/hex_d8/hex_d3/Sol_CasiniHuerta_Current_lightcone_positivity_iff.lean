-- Prove2me | solution 1 for CasiniHuerta.Current.lightcone_positivity_iff
-- status  : ACCEPTED   (prove)
-- author  : @naimengye
-- created : 2026-11-25T18:41:17.497444+00:00
-- url     : https://prove2.me/submissions/9cec572a-0ba7-4139-916e-660663f86523

import Mathlib
import Definitions.hex_16.hex_bc.Def_CasiniHuerta_Current_biCurrent

open CasiniHuerta.Current

namespace CHLightconeAux

/-- spatial indicator -/
def spInd {D : ℕ} (μ : Fin D) : ℝ := if μ.val = 0 then 0 else 1

/-- spatial inner product -/
def sp {D : ℕ} (a b : Fin D → ℝ) : ℝ := ∑ μ, spInd μ * a μ * b μ

lemma mink_eq {D : ℕ} [NeZero D] (a b : Fin D → ℝ) :
    minkowski a b = -(a 0 * b 0) + sp a b := by
  unfold minkowski sp
  have : ∀ μ : Fin D, metricSign μ * a μ * b μ =
      spInd μ * a μ * b μ - (if (0 : Fin D) = μ then a 0 * b 0 else 0) := by
    intro μ
    unfold metricSign spInd
    by_cases h : μ.val = 0
    · have : μ = 0 := Fin.ext h
      subst this; simp
    · have : (0 : Fin D) ≠ μ := fun e => h (by rw [← e]; rfl)
      simp [h, this]
  rw [Finset.sum_congr rfl (fun μ _ => this μ), Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp; ring

lemma sp_cs {D : ℕ} (a b : Fin D → ℝ) : (sp a b) ^ 2 ≤ sp a a * sp b b := by
  unfold sp
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun μ => spInd μ * a μ)
    (fun μ => spInd μ * b μ)
  have hsq : ∀ μ : Fin D, spInd μ * spInd μ = spInd μ := by
    intro μ; unfold spInd; split_ifs <;> norm_num
  have e1 : ∀ μ : Fin D, spInd μ * a μ * (spInd μ * b μ) = spInd μ * a μ * b μ := by
    intro μ; unfold spInd; split_ifs <;> ring
  have e2 : ∀ (c : Fin D → ℝ) (μ : Fin D), (spInd μ * c μ) ^ 2 = spInd μ * c μ * c μ := by
    intro c μ; unfold spInd; split_ifs <;> ring
  simp only [e1, e2] at h
  exact h

lemma sp_self_nonneg {D : ℕ} (a : Fin D → ℝ) : 0 ≤ sp a a := by
  unfold sp
  apply Finset.sum_nonneg
  intro μ _
  unfold spInd; split_ifs <;> nlinarith [sq_nonneg (a μ)]

lemma sp_add_left {D : ℕ} (a a' b : Fin D → ℝ) : sp (a + a') b = sp a b + sp a' b := by
  unfold sp; rw [← Finset.sum_add_distrib]; congr 1; funext μ; simp; ring

lemma sp_smul_left {D : ℕ} (r : ℝ) (a b : Fin D → ℝ) : sp (r • a) b = r * sp a b := by
  unfold sp; rw [Finset.mul_sum]; congr 1; funext μ; simp; ring

lemma sp_comm {D : ℕ} (a b : Fin D → ℝ) : sp a b = sp b a := by
  unfold sp; congr 1; funext μ; ring

/-- two future causal vectors have nonpositive product -/
lemma mink_nonpos {D : ℕ} [NeZero D] (u w : Fin D → ℝ) (hu0 : 0 ≤ u 0) (hw0 : 0 ≤ w 0)
    (hu : minkowski u u ≤ 0) (hw : minkowski w w ≤ 0) : minkowski u w ≤ 0 := by
  rw [mink_eq] at *
  have h := sp_cs u w
  have h1 : sp u u ≤ u 0 ^ 2 := by nlinarith
  have h2 : sp w w ≤ w 0 ^ 2 := by nlinarith
  have hpu := sp_self_nonneg u
  have hpw := sp_self_nonneg w
  have h3 : sp u w ^ 2 ≤ (u 0 * w 0) ^ 2 := by
    calc sp u w ^ 2 ≤ sp u u * sp w w := h
      _ ≤ u 0 ^ 2 * w 0 ^ 2 := mul_le_mul h1 h2 hpw (sq_nonneg _)
      _ = (u 0 * w 0) ^ 2 := by ring
  have h4 : sp u w ≤ u 0 * w 0 := by
    by_contra hc
    push_neg at hc
    have : 0 ≤ u 0 * w 0 := mul_nonneg hu0 hw0
    nlinarith
  linarith


lemma mink_comm {D : ℕ} (a b : Fin D → ℝ) : minkowski a b = minkowski b a := by
  unfold minkowski; congr 1; funext μ; ring

lemma mink_sub_smul_right {D : ℕ} (t v s : Fin D → ℝ) (r : ℝ) :
    minkowski t (v - r • s) = minkowski t v - r * minkowski t s := by
  unfold minkowski; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; congr 1; funext μ; simp; ring

lemma refl_props {D : ℕ} [NeZero D] (s v : Fin D → ℝ) (hL : 0 < minkowski s s)
    (hv0 : 0 ≤ v 0) (hv : minkowski v v ≤ 0) :
    let w := v - (2 * minkowski v s / minkowski s s) • s
    0 ≤ w 0 ∧ minkowski w w = minkowski v v ∧
      (∀ t, minkowski t w = minkowski t v - 2 * minkowski v s * minkowski t s / minkowski s s) ∧
      minkowski w s = - minkowski v s := by
  intro w
  set L := minkowski s s with hLdef
  have hLne : L ≠ 0 := hL.ne'
  have ht : ∀ t, minkowski t w = minkowski t v - 2 * minkowski v s * minkowski t s / L := by
    intro t
    simp only [w]
    rw [mink_sub_smul_right]; ring
  have hws : minkowski w s = - minkowski v s := by
    rw [mink_comm, ht, mink_comm s v, ← hLdef]; field_simp; ring
  refine ⟨?_, ?_, ht, hws⟩
  · -- time component
    have hw0 : w 0 = v 0 - 2 * minkowski v s / L * s 0 := by simp [w, hLdef]
    rw [hw0]
    have hS := mink_eq s s
    have hV := mink_eq v s
    have hvv := mink_eq v v
    have hcs := sp_cs v s
    have hpS := sp_self_nonneg s
    have hpv := sp_self_nonneg v
    rw [← hLdef] at hS
    have key : 0 ≤ v 0 * L - 2 * minkowski v s * s 0 := by
      rw [hV, hS]
      have h1 : sp v v ≤ v 0 ^ 2 := by nlinarith
      have h2 : sp v s ^ 2 ≤ v 0 ^ 2 * sp s s := by
        calc sp v s ^ 2 ≤ sp v v * sp s s := hcs
          _ ≤ v 0 ^ 2 * sp s s := mul_le_mul_of_nonneg_right h1 hpS
      rcases hv0.lt_or_eq with hpos | hzero
      · have : 0 ≤ v 0 * (v 0 * (-(s 0 * s 0) + sp s s) - 2 * (-(v 0 * s 0) + sp v s) * s 0) := by
          nlinarith [sq_nonneg (sp v s - v 0 * s 0)]
        exact (mul_nonneg_iff_of_pos_left hpos).mp this
      · rw [← hzero] at h2 ⊢
        have : sp v s = 0 := by nlinarith [sq_nonneg (sp v s)]
        rw [this]; ring_nf; rfl
    have : v 0 - 2 * minkowski v s / L * s 0 = (v 0 * L - 2 * minkowski v s * s 0) / L := by
      field_simp
    rw [this]; exact div_nonneg key hL.le
  · rw [ht, mink_comm w v, ht, hws]
    field_simp; ring


lemma sign_sq {D : ℕ} (μ : Fin D) : metricSign μ * metricSign μ = 1 := by
  unfold metricSign; split_ifs <;> norm_num

lemma contraction {D : ℕ} (F G : ℝ → ℝ) (s u v : Fin D → ℝ) :
    ∑ μ, ∑ ν, lower u μ * biCurrent D F G s μ ν * lower v ν =
      minkowski u s * minkowski v s / (minkowski s s) ^ D * G (lorentzLength s)
        - minkowski u v / (minkowski s s) ^ (D - 1) * F (lorentzLength s) := by
  set A := (minkowski s s) ^ D
  set B := (minkowski s s) ^ (D - 1)
  set g := G (lorentzLength s)
  set f := F (lorentzLength s)
  have h1 : ∀ μ ν, lower u μ * biCurrent D F G s μ ν * lower v ν =
      (metricSign μ * u μ * s μ) * (metricSign ν * v ν * s ν) * (g / A)
        - (if μ = ν then metricSign μ * u μ * v μ * (f / B) else 0) := by
    intro μ ν
    unfold biCurrent lower metric
    split_ifs with h
    · subst h
      have := sign_sq μ
      linear_combination (-(metricSign μ * u μ * v μ * f / B)) * this
    · simp only [A, B, g, f]; ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have T1 : ∑ μ, ∑ ν, metricSign μ * u μ * s μ * (metricSign ν * v ν * s ν) * (g / A) =
      (∑ μ, metricSign μ * u μ * s μ) * (∑ ν, metricSign ν * v ν * s ν) / A * g := by
    rw [Finset.sum_mul_sum, Finset.sum_div, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro μ _
    rw [Finset.sum_div, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro ν _
    ring
  have T2 : ∑ μ, metricSign μ * u μ * v μ * (f / B) = (∑ μ, metricSign μ * u μ * v μ) / B * f := by
    rw [Finset.sum_div, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro μ _
    ring
  rw [T1, T2]
  rfl

end CHLightconeAux

open CHLightconeAux in
theorem solution (D : ℕ) [NeZero D] (hD : 2 ≤ D) (F G : ℝ → ℝ)
    (s : Fin D → ℝ) (hs : IsSpacelike s) :
    IsLightConePositiveAt D F G s ↔
      (G (lorentzLength s) ≤ 2 * F (lorentzLength s) ∧ 0 ≤ G (lorentzLength s)) := by
  have hL : 0 < minkowski s s := hs
  set L := minkowski s s with hLdef
  set g := G (lorentzLength s) with hgdef
  set f := F (lorentzLength s) with hfdef
  have hB : 0 < L ^ (D - 1) := pow_pos hL _
  have hAB : L ^ D = L * L ^ (D - 1) := by
    rw [← pow_succ']; congr 1; omega
  -- numerator form
  have hnum : ∀ u v : Fin D → ℝ,
      ∑ μ, ∑ ν, lower u μ * biCurrent D F G s μ ν * lower v ν =
        (minkowski u s * minkowski v s * g - L * minkowski u v * f) / L ^ D := by
    intro u v
    rw [contraction, ← hLdef, ← hgdef, ← hfdef, hAB]
    field_simp
  have hA : 0 < L ^ D := pow_pos hL _
  have hpos_iff : ∀ u v : Fin D → ℝ,
      0 ≤ ∑ μ, ∑ ν, lower u μ * biCurrent D F G s μ ν * lower v ν ↔
        0 ≤ minkowski u s * minkowski v s * g - L * minkowski u v * f := by
    intro u v
    rw [hnum]
    exact div_nonneg_iff.trans ⟨fun h => h.elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hA)),
      fun h => Or.inl ⟨h, hA.le⟩⟩
  constructor
  · intro hpos
    -- a future null vector with nonzero product with s
    set S := sp s s with hSdef
    have hSL := mink_eq s s
    rw [← hLdef, ← hSdef] at hSL
    have hS0 : 0 ≤ S := sp_self_nonneg s
    set r := Real.sqrt S with hrdef
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hrr : r * r = S := Real.mul_self_sqrt hS0
    let v : Fin D → ℝ := fun μ => if μ.val = 0 then r else s μ
    have hv0 : v 0 = r := by simp [v]
    have hspv : ∀ t, sp v t = sp s t := by
      intro t; unfold sp; congr 1; funext μ
      simp only [v, spInd]; split_ifs <;> simp
    have hvv : minkowski v v = 0 := by
      rw [mink_eq, hv0, hspv, sp_comm, hspv, hrr]; ring
    have hvs : minkowski v s = -(r * s 0) + S := by
      rw [mink_eq, hv0, hspv]
    have hrpos : s 0 < r := by
      by_contra hc; push_neg at hc
      nlinarith [sq_nonneg (s 0)]
    have hrp : 0 < r := by
      rcases hr0.lt_or_eq with h | h
      · exact h
      · rw [← h] at hrr; nlinarith [sq_nonneg (s 0)]
    have hvsne : minkowski v s ≠ 0 := by
      rw [hvs, ← hrr]; nlinarith [mul_pos hrp (sub_pos.mpr hrpos)]
    have hvcone : v ∈ futureLightCone D := ⟨by rw [hv0]; exact hr0, by rw [hvv]⟩
    obtain ⟨hw0, hww, hwt, hws⟩ := refl_props s v hL (by rw [hv0]; exact hr0) (by rw [hvv])
    set w := v - (2 * minkowski v s / minkowski s s) • s
    have hwcone : w ∈ futureLightCone D := ⟨hw0, by rw [hww, hvv]⟩
    have e1 := (hpos_iff v v).mp (hpos v hvcone v hvcone)
    have e2 := (hpos_iff w v).mp (hpos w hwcone v hvcone)
    rw [hvv] at e1
    rw [hws, mink_comm w v, hwt, hvv] at e2
    have hsq : 0 < minkowski v s ^ 2 := by positivity
    have hLne : L ≠ 0 := hL.ne'
    have e2' : 0 ≤ minkowski v s ^ 2 * (2 * f - g) := by
      have : -minkowski v s * minkowski v s * g -
          L * (0 - 2 * minkowski v s * minkowski v s / L) * f = minkowski v s ^ 2 * (2 * f - g) := by
        field_simp; ring
      linarith
    constructor
    · have := (mul_nonneg_iff_of_pos_left hsq).mp e2'; linarith
    · have : 0 ≤ minkowski v s ^ 2 * g := by nlinarith
      exact (mul_nonneg_iff_of_pos_left hsq).mp this
  · rintro ⟨hgf, hg⟩ u hu v hv
    rw [hpos_iff]
    obtain ⟨hu0, huu⟩ := hu
    obtain ⟨hv0, hvv⟩ := hv
    obtain ⟨hw0, hww, hwt, _⟩ := refl_props s v hL hv0 hvv
    set w := v - (2 * minkowski v s / minkowski s s) • s
    have huv : minkowski u v ≤ 0 := mink_nonpos u v hu0 hv0 huu hvv
    have huw : minkowski u w ≤ 0 := mink_nonpos u w hu0 hw0 huu (by rw [hww]; exact hvv)
    rw [hwt] at huw
    have hLne : L ≠ 0 := hL.ne'
    have key : 0 ≤ 2 * (minkowski u s * minkowski v s) - L * minkowski u v := by
      have : L * (minkowski u v - 2 * minkowski v s * minkowski u s / L) =
          L * minkowski u v - 2 * (minkowski u s * minkowski v s) := by
        field_simp
      nlinarith [mul_nonneg hL.le (neg_nonneg.mpr huw)]
    have h1 : 0 ≤ (-(L * minkowski u v)) * (2 * f - g) :=
      mul_nonneg (by nlinarith) (by linarith)
    have h2 : 0 ≤ g * (2 * (minkowski u s * minkowski v s) - L * minkowski u v) :=
      mul_nonneg hg key
    nlinarith
