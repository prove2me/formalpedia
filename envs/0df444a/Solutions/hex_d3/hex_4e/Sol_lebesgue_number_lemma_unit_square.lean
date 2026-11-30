-- Prove2me | solution 1 for lebesgue_number_lemma_unit_square
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:10:05.540851+00:00
-- url     : https://prove2.me/submissions/d2d3ce9c-b980-41bb-be80-bcd815665722

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UnitInterval
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma
import Theorems.hex_56.hex_ff.Thm_mid_point_Icc
import Theorems.hex_22.hex_c0.Thm_mid_point_I
import Theorems.hex_58.hex_77.Thm_compact_unitSquare
import Theorems.hex_16.hex_4d.Thm_Fraction_Fraction_coe
import Theorems.hex_29.hex_e6.Thm_Fraction_ofPos_coe
attribute [local simp] Fraction.Fraction_coe
attribute [local simp] Fraction.ofPos_coe



set_option autoImplicit true
universe u
open scoped unitInterval
theorem _root_.solution {ι : Sort u} {c : ι → Set (I × I)}
  (hc₁ : ∀ (i : ι), IsOpen (c i)) (hc₂ : UnitSquare ⊆ (⋃ (i : ι), c i)) :
    ∃ (n : ℕ), ∀ (i j : ℕ) (hi : i < n.succ) (hj : j < n.succ), ∃ (a : ι), UnitSubrectangle hi hj ⊆ c a := by
  rcases (lebesgue_number_lemma_of_metric (compact_unitSquare) hc₁ hc₂) with ⟨δ, δ_pos, hδ⟩
  rcases Real.instArchimedean.arch 2 δ_pos with ⟨n, hn⟩

  use n
  have n_pos : 0 < n.succ := Nat.succ_pos n
  have n_cast_pos : 0 < (n.succ : ℝ) := Nat.cast_pos.mpr n_pos

  intros i j hi hj
  let mp_h : ℝ := (2 * i + 1 : ℝ)/(2 * n.succ : ℝ)
  let mp_v : ℝ := (2 * j + 1 : ℝ)/(2 * n.succ : ℝ)

  have mid_point_h_Icc : mp_h ∈ Set.Icc ((i:ℝ)/n.succ) ((i+1)/n.succ) := mid_point_Icc n_pos
  have mid_point_h_I : mp_h ∈ I := mid_point_I hi
  have mid_point_v_Icc : mp_v ∈ Set.Icc ((j:ℝ)/(n.succ:ℝ)) ((j+1:ℝ)/(n.succ:ℝ)) := mid_point_Icc n_pos
  have mid_point_v_I : mp_v ∈ I := mid_point_I hj

  rcases hδ (⟨mp_h, mid_point_h_I⟩, ⟨mp_v, mid_point_v_I⟩) (Set.mem_univ _) with ⟨a, ha⟩
  use a
  apply subset_trans _ ha
  intros x hx
  show dist x _ < δ
  have : dist _ _ ≤ dist _ _ + dist _ _ := dist_triangle x (x.1, ⟨mp_v, mid_point_v_I⟩)  (⟨mp_h, mid_point_h_I⟩, ⟨mp_v, mid_point_v_I⟩)
  apply lt_of_le_of_lt this
  have : 1/(n.succ : ℝ) < δ/2 := by
    apply (div_lt_iff₀ n_cast_pos).mpr
    have hn' : (2 : ℝ) ≤ (n : ℝ) * δ := by simpa [nsmul_eq_mul] using hn
    have hsucc : (2 : ℝ) < (n.succ : ℝ) * δ := by
      rw [Nat.cast_succ]
      nlinarith [δ_pos, hn']
    calc
      1 < ((n.succ : ℝ) * δ) / 2 := by nlinarith [hsucc]
      _ = δ / 2 * (n.succ : ℝ) := by ring
  have h₁ : dist x (x.1, ⟨mp_v, mid_point_v_I⟩) < (δ/2) := by
    apply lt_of_le_of_lt _ this
    have : x = (x.1, x.2) := by ext <;> rfl
    rw [this, dist_prod_same_left]
    have hx2 : (x.2 : ℝ) ∈ Set.Icc ((j : ℝ) / (n.succ : ℝ)) ((j + 1 : ℝ) / (n.succ : ℝ)) :=
      ⟨by simpa [Fraction.Fraction_coe] using Subtype.coe_le_coe.mpr hx.2.1,
       by simpa [Fraction.Fraction_coe, Nat.cast_add, Nat.cast_one] using Subtype.coe_le_coe.mpr hx.2.2⟩
    have hdist := Real.dist_le_of_mem_Icc hx2 mid_point_v_Icc
    have hsub : (j + 1 : ℝ) / (n.succ : ℝ) - (j : ℝ) / (n.succ : ℝ) = 1 / (n.succ : ℝ) := by
      rw [div_sub_div_same]; ring
    exact hdist.trans_eq hsub

  have h₂ : dist (x.1, (⟨mp_v, mid_point_v_I⟩ : I)) ((⟨mp_h, mid_point_h_I⟩ :I), (⟨mp_v, mid_point_v_I⟩ : I)) < (δ/2) := by
    apply lt_of_le_of_lt _ this
    rw [dist_prod_same_right]
    have hx1 : (x.1 : ℝ) ∈ Set.Icc ((i : ℝ) / (n.succ : ℝ)) ((i + 1 : ℝ) / (n.succ : ℝ)) :=
      ⟨by simpa [Fraction.Fraction_coe] using Subtype.coe_le_coe.mpr hx.1.1,
       by simpa [Fraction.Fraction_coe, Nat.cast_add, Nat.cast_one] using Subtype.coe_le_coe.mpr hx.1.2⟩
    have hdist := Real.dist_le_of_mem_Icc hx1 mid_point_h_Icc
    have hsub : (i + 1 : ℝ) / (n.succ : ℝ) - (i : ℝ) / (n.succ : ℝ) = 1 / (n.succ : ℝ) := by
      rw [div_sub_div_same]; ring
    exact hdist.trans_eq hsub
  linarith
