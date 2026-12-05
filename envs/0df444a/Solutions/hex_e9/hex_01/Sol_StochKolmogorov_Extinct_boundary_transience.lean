-- Prove2me | solution 1 for StochKolmogorov.Extinct.boundary_transience
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T07:00:54.140232+00:00
-- url     : https://prove2.me/submissions/6c62703b-220b-408e-ba31-119dc8701507
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_45.hex_22.Def_StochKolmogorov_Extinct_Extinction
import Theorems.hex_73.hex_27.Thm_StochKolmogorov_Extinct_inequalities_5_1_5_2
import Theorems.hex_b7.hex_8a.Thm_StochKolmogorov_Extinct_lemma_5_2
import Theorems.hex_75.hex_4a.Thm_StochKolmogorov_Extinct_proposition_5_1
import Theorems.hex_ef.hex_9e.Thm_StochKolmogorov_Extinct_one_step_5_11_5_12
import Theorems.hex_4a.hex_4a.Thm_StochKolmogorov_Extinct_excessive_grid_maximal
import Theorems.hex_42.hex_f4.Thm_StochKolmogorov_Extinct_uniform_box_persistence
import Theorems.hex_f4.hex_17.Thm_StochKolmogorov_Extinct_hitting_to_grid_box
import Theorems.hex_83.hex_82.Thm_StochKolmogorov_Extinct_exists_not_mem_supp

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace StochKolmogorov.Extinct
open EthierKurtz

/-! Glue lemmas. The four child theorems are imported from the platform (Open). -/

theorem bt_gg_le {n : ℕ} (g : Fin n → ℝ) (i j : Fin n) : |g i * g j| ≤ ∑ k, g k ^ 2 := by
  have hi : g i ^ 2 ≤ ∑ k, g k ^ 2 :=
    Finset.single_le_sum (f := fun k => g k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  have hj : g j ^ 2 ≤ ∑ k, g k ^ 2 :=
    Finset.single_le_sum (f := fun k => g k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  rw [abs_mul]
  nlinarith [sq_nonneg (|g i| - |g j|), sq_abs (g i), sq_abs (g j), abs_nonneg (g i),
    abs_nonneg (g j)]

theorem bt_exists_delta0 {n : ℕ} (C : Coeffs n) {γb : ℝ} (hγ : 0 < γb) :
    ∃ δ₀ : ℝ, IsDelta0 C γb δ₀ := by
  set S : ℝ := ∑ i, ∑ j, |C.sig i j| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  set m : ℝ := min (γb / 2) 1 with hm
  have hm0 : 0 < m := lt_min (by linarith) one_pos
  have hmγ : m ≤ γb / 2 := min_le_left _ _
  have hD : 0 < 2 * (3 * S + 1) := by positivity
  refine ⟨m / (2 * (3 * S + 1)), div_pos hm0 hD, ?_, ?_⟩
  · rw [div_lt_iff₀ hD]; nlinarith
  · intro x _
    set G : ℝ := ∑ i, C.g i x ^ 2
    have hG0 : 0 ≤ G := Finset.sum_nonneg fun i _ => sq_nonneg _
    have key : ∑ i, ∑ j, |C.g i x * C.g j x * C.sig i j| ≤ G * S := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (bt_gg_le (fun k => C.g k x) i j) (abs_nonneg _)
    have hδ0 : 0 ≤ m / (2 * (3 * S + 1)) := (div_pos hm0 hD).le
    have h1 : m / (2 * (3 * S + 1)) * (3 * S + 1) = m / 2 := by field_simp
    calc 3 * (m / (2 * (3 * S + 1))) * ∑ i, ∑ j, |C.g i x * C.g j x * C.sig i j|
          + m / (2 * (3 * S + 1)) * G
        ≤ 3 * (m / (2 * (3 * S + 1))) * (G * S) + m / (2 * (3 * S + 1)) * G := by
          gcongr
      _ = (m / (2 * (3 * S + 1)) * (3 * S + 1)) * G := by ring
      _ = m / 2 * G := by rw [h1]
      _ ≤ γb * G := by nlinarith


theorem bt_exists_radius {n : ℕ} {C : Coeffs n} {c : SDEState n} {γb : ℝ}
    (hA : Assumption11 C c γb) : ∃ M : ℝ, IsRadiusM C c γb M := by
  obtain ⟨-, -, -, -, ε, hε, R, hR⟩ := hA
  refine ⟨max R 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun x hx hM => ?_⟩
  have := hR x hx (le_trans (le_max_left _ _) hM)
  linarith

theorem bt_exists_ne {H γb : ℝ} (hγ : 0 < γb) : ∃ ne : ℕ, 1 ≤ ne ∧ H < γb * ((ne : ℝ) - 1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (|H| / γb + 1)
  refine ⟨N + 1, by omega, ?_⟩
  have h1 : |H| / γb * γb = |H| := div_mul_cancel₀ _ hγ.ne'
  push_cast
  have : |H| < γb * N := by nlinarith
  linarith [le_abs_self H]


theorem bt_cx_nonneg {n : ℕ} {c x : SDEState n} (hc : c ∈ openOrthant n) (hx : x ∈ openOrthant n) :
    0 ≤ ∑ i, c i * x i :=
  Finset.sum_nonneg fun i _ => (mul_pos (hc i) (hx i)).le

theorem bt_CU_bdd {n : ℕ} {c : SDEState n} (hc : c ∈ openOrthant n) (mu : Measure (SDEState n))
    {phat : Fin n → ℝ} (hp : ∀ i ∈ supp mu, 0 < phat i) (hsum : ∑ i ∈ supp mu, phat i ≤ 1) :
    BddAbove ((fun x : SDEState n => (∏ i ∈ supp mu, x i ^ phat i) /
      (1 + ∑ i, c i * x i)) '' openOrthant n) := by
  set κ : ℝ := 1 + ∑ j, (c j)⁻¹ with hκ
  have hκj : ∀ j, (c j)⁻¹ ≤ κ := fun j => by
    have := Finset.single_le_sum (f := fun j => (c j)⁻¹) (fun k _ => (inv_pos.2 (hc k)).le)
      (Finset.mem_univ j)
    simp only at this; linarith
  have hκ1 : 1 ≤ κ := by
    have : 0 ≤ ∑ j, (c j)⁻¹ := Finset.sum_nonneg fun k _ => (inv_pos.2 (hc k)).le
    linarith
  refine ⟨κ, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  set s : ℝ := 1 + ∑ i, c i * x i with hs
  have hs1 : 1 ≤ s := by linarith [bt_cx_nonneg hc hx]
  have hs0 : 0 < s := by linarith
  have hxj : ∀ j, x j ≤ κ * s := fun j => by
    have h1 : c j * x j ≤ s := by
      have := Finset.single_le_sum (f := fun k => c k * x k)
        (fun k _ => (mul_pos (hc k) (hx k)).le) (Finset.mem_univ j)
      simp only at this; linarith
    have h2 : x j ≤ s * (c j)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (hc j)]; linarith
    calc x j ≤ s * (c j)⁻¹ := h2
      _ ≤ s * κ := mul_le_mul_of_nonneg_left (hκj j) hs0.le
      _ = κ * s := mul_comm _ _
  have hb1 : 1 ≤ κ * s := by nlinarith
  have hb0 : 0 < κ * s := by linarith
  have hprod : ∏ i ∈ supp mu, x i ^ phat i ≤ κ * s := by
    calc ∏ i ∈ supp mu, x i ^ phat i ≤ ∏ i ∈ supp mu, (κ * s) ^ phat i :=
          Finset.prod_le_prod (fun i _ => Real.rpow_nonneg (hx i).le _)
            (fun i hi => Real.rpow_le_rpow (hx i).le (hxj i) (hp i hi).le)
      _ = (κ * s) ^ (∑ i ∈ supp mu, phat i) := (Real.rpow_sum_of_pos hb0 _ _).symm
      _ ≤ (κ * s) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 hsum
      _ = κ * s := Real.rpow_one _
  show (∏ i ∈ supp mu, x i ^ phat i) / s ≤ κ
  rw [div_le_iff₀ hs0]; exact hprod

theorem bt_ones_mem {n : ℕ} : (WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ)) : SDEState n) ∈ openOrthant n :=
  fun _ => by simp

theorem bt_CU_pos {n : ℕ} {c : SDEState n} (hc : c ∈ openOrthant n) (mu : Measure (SDEState n))
    {phat : Fin n → ℝ} (hp : ∀ i ∈ supp mu, 0 < phat i) (hsum : ∑ i ∈ supp mu, phat i ≤ 1) :
    0 < CU c mu phat := by
  unfold CU
  set e : SDEState n := WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))
  have hval : 0 < (∏ i ∈ supp mu, e i ^ phat i) / (1 + ∑ i, c i * e i) := by
    apply div_pos
    · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (bt_ones_mem i) _
    · linarith [bt_cx_nonneg hc bt_ones_mem]
  exact lt_of_lt_of_le hval (le_csSup (bt_CU_bdd hc mu hp hsum) ⟨e, bt_ones_mem, rfl⟩)

theorem bt_varsigma_pos {n : ℕ} {c : SDEState n} (hc : c ∈ openOrthant n) (mu : Measure (SDEState n))
    {phat : Fin n → ℝ} (hp : ∀ i ∈ supp mu, 0 < phat i) (hsum : ∑ i ∈ supp mu, phat i ≤ 1)
    (pcheck θ δe : ℝ) (hδe : 0 < δe) : 0 < varsigma c mu phat pcheck θ δe := by
  unfold varsigma
  exact div_pos (Real.rpow_pos_of_pos hδe _) (Real.rpow_pos_of_pos (bt_CU_pos hc mu hp hsum) _)


theorem bt_Utilde_meas {n : ℕ} (c : SDEState n) (mu : Measure (SDEState n)) (phat : Fin n → ℝ)
    (pcheck θ δe : ℝ) : Measurable (Utilde c mu phat pcheck θ δe) := by
  unfold Utilde Utheta Ui
  fun_prop

theorem bt_Ui_pos {n : ℕ} {c : SDEState n} (hc : c ∈ openOrthant n) (mu : Measure (SDEState n))
    (phat : Fin n → ℝ) (pcheck : ℝ) (i : Fin n) {x : SDEState n} (hx : x ∈ openOrthant n) :
    0 < Ui c mu phat pcheck i x := by
  unfold Ui
  have h1 : 0 < 1 + ∑ j, c j * x j := by
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (mul_pos (hc j) (hx j)).le]
  exact div_pos (mul_pos h1 (Real.rpow_pos_of_pos (hx i) _))
    (Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hx j) _)

theorem bt_Utheta_nonneg {n : ℕ} {c : SDEState n} (hc : c ∈ openOrthant n)
    (mu : Measure (SDEState n)) (phat : Fin n → ℝ) (pcheck θ : ℝ) {x : SDEState n}
    (hx : x ∈ openOrthant n) : 0 ≤ Utheta c mu phat pcheck θ x :=
  Finset.sum_nonneg fun i _ => Real.rpow_nonneg (bt_Ui_pos hc mu phat pcheck i hx).le _


/-- On the box `[λ, 1/λ]ⁿ`, `Uθ` is bounded below by a positive constant, once some coordinate
lies outside `supp mu`. -/
theorem bt_Utheta_box {n : ℕ} {c : SDEState n} (hc : c ∈ openOrthant n)
    (mu : Measure (SDEState n)) {phat : Fin n → ℝ} (hp : ∀ i ∈ supp mu, 0 < phat i)
    {pcheck θ : ℝ} (hpc : 0 < pcheck) (hθ : 0 < θ) {i0 : Fin n} (hi0 : i0 ∉ supp mu)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ u : ℝ, 0 < u ∧ ∀ y : SDEState n, (∀ i, lam ≤ y i ∧ y i ≤ lam⁻¹) →
      u ≤ Utheta c mu phat pcheck θ y := by
  set D : ℝ := ∏ j ∈ supp mu, lam⁻¹ ^ phat j
  have hD : 0 < D := Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (inv_pos.2 hlam) _
  set u0 : ℝ := lam ^ pcheck / D
  have hu0 : 0 < u0 := div_pos (Real.rpow_pos_of_pos hlam _) hD
  refine ⟨u0 ^ θ, Real.rpow_pos_of_pos hu0 _, fun y hy => ?_⟩
  have hy0 : y ∈ openOrthant n := fun i => lt_of_lt_of_le hlam (hy i).1
  have hU : u0 ≤ Ui c mu phat pcheck i0 y := by
    unfold Ui
    have hs : 1 ≤ 1 + ∑ j, c j * y j := by
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (mul_pos (hc j) (hy0 j)).le]
    have hnum : lam ^ pcheck ≤ (1 + ∑ j, c j * y j) * y i0 ^ pcheck := by
      have := Real.rpow_le_rpow hlam.le (hy i0).1 hpc.le
      nlinarith [Real.rpow_pos_of_pos hlam pcheck]
    have hden : ∏ j ∈ supp mu, y j ^ phat j ≤ D :=
      Finset.prod_le_prod (fun j _ => Real.rpow_nonneg (hy0 j).le _)
        (fun j hj => Real.rpow_le_rpow (hy0 j).le (hy j).2 (hp j hj).le)
    have hden0 : 0 < ∏ j ∈ supp mu, y j ^ phat j :=
      Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hy0 j) _
    calc u0 = lam ^ pcheck / D := rfl
      _ ≤ lam ^ pcheck / ∏ j ∈ supp mu, y j ^ phat j :=
          div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hlam _).le hden0 hden
      _ ≤ (1 + ∑ j, c j * y j) * y i0 ^ pcheck / ∏ j ∈ supp mu, y j ^ phat j :=
          div_le_div_of_nonneg_right hnum hden0.le
  have hmem : i0 ∈ Finset.univ.filter (fun i : Fin n => i ∉ supp mu) := by simpa using hi0
  calc u0 ^ θ ≤ (Ui c mu phat pcheck i0 y) ^ θ := Real.rpow_le_rpow hu0.le hU hθ.le
    _ ≤ Utheta c mu phat pcheck θ y := by
      unfold Utheta
      exact Finset.single_le_sum
        (f := fun i => (Ui c mu phat pcheck i y) ^ θ)
        (fun i _ => Real.rpow_nonneg (by
          unfold Ui
          have h1 : 0 < 1 + ∑ j, c j * y j := by
            linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
              (mul_pos (hc j) (hy0 j)).le]
          exact (div_pos (mul_pos h1 (Real.rpow_pos_of_pos (hy0 i) _))
            (Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hy0 j) _)).le) _) hmem


theorem bt_Utheta_small {n : ℕ} {c : SDEState n} (hc : c ∈ openOrthant n)
    (mu : Measure (SDEState n)) (phat : Fin n → ℝ) {pcheck θ : ℝ} (hpc : 0 < pcheck)
    (hθ : 0 < θ) {η : ℝ} (hη : 0 < η) :
    ∃ x ∈ openOrthant n, Utheta c mu phat pcheck θ x < η := by
  set A : ℝ := 1 + ∑ j, c j with hA
  have hA0 : 0 ≤ A := by
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (hc j).le]
  set g : ℝ → ℝ := fun s => (n : ℝ) * (A * s ^ pcheck) ^ θ with hg
  have hcont : ContinuousAt g 0 := by
    have h1 : ContinuousAt (fun s : ℝ => s ^ pcheck) 0 :=
      Real.continuousAt_rpow_const 0 pcheck (Or.inr hpc.le)
    have h2 : ContinuousAt (fun t : ℝ => t ^ θ) (A * (0 : ℝ) ^ pcheck) :=
      Real.continuousAt_rpow_const _ θ (Or.inr hθ.le)
    have h3 : ContinuousAt (fun s : ℝ => A * s ^ pcheck) 0 := continuousAt_const.mul h1
    have h4 : ContinuousAt (fun s : ℝ => (A * s ^ pcheck) ^ θ) 0 :=
      ContinuousAt.comp (g := fun t : ℝ => t ^ θ) h2 h3
    exact continuousAt_const.mul h4
  have hg0 : g 0 = 0 := by
    simp [hg, Real.zero_rpow hpc.ne', Real.zero_rpow hθ.ne']
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), g s < η ∧ s < 1 := by
    have t1 : ∀ᶠ s in 𝓝 (0 : ℝ), g s < η := by
      have := hcont.tendsto
      rw [hg0] at this
      exact this.eventually (gt_mem_nhds hη)
    have t2 : ∀ᶠ s in 𝓝 (0 : ℝ), s < 1 := gt_mem_nhds one_pos
    exact nhdsWithin_le_nhds (t1.and t2)
  obtain ⟨s, ⟨hgs, hs1⟩, hs0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hs0' : (0 : ℝ) < s := hs0
  set x : SDEState n := WithLp.toLp 2 (fun j => if j ∈ supp mu then (1 : ℝ) else s) with hx
  have hxv : ∀ j, x j = if j ∈ supp mu then (1 : ℝ) else s := fun j => rfl
  have hxpos : x ∈ openOrthant n := fun j => by
    rw [hxv]; split_ifs <;> linarith
  have hxle : ∀ j, x j ≤ 1 := fun j => by rw [hxv]; split_ifs <;> linarith
  refine ⟨x, hxpos, lt_of_le_of_lt ?_ hgs⟩
  have hprod : ∏ j ∈ supp mu, x j ^ phat j = 1 :=
    Finset.prod_eq_one fun j hj => by rw [hxv, if_pos hj, Real.one_rpow]
  have hsum : 1 + ∑ j, c j * x j ≤ A := by
    have : ∑ j, c j * x j ≤ ∑ j, c j := Finset.sum_le_sum fun j _ => by
      nlinarith [hc j, hxle j]
    linarith
  have hcx : 0 ≤ 1 + ∑ j, c j * x j := by
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (mul_pos (hc j) (hxpos j)).le]
  have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ supp mu),
      (Ui c mu phat pcheck i x) ^ θ ≤ (A * s ^ pcheck) ^ θ := by
    intro i hi
    have hi' : i ∉ supp mu := (Finset.mem_filter.1 hi).2
    have hU : Ui c mu phat pcheck i x = (1 + ∑ j, c j * x j) * s ^ pcheck := by
      unfold Ui; rw [hprod, div_one, hxv i, if_neg hi']
    rw [hU]
    exact Real.rpow_le_rpow (mul_nonneg hcx (Real.rpow_nonneg hs0'.le _))
      (mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hs0'.le _)) hθ.le
  unfold Utheta
  calc ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ supp mu), (Ui c mu phat pcheck i x) ^ θ
      ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ supp mu), (A * s ^ pcheck) ^ θ :=
        Finset.sum_le_sum hterm
    _ = ((Finset.univ.filter (fun i : Fin n => i ∉ supp mu)).card : ℝ) * (A * s ^ pcheck) ^ θ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (A * s ^ pcheck) ^ θ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg
          (mul_nonneg hA0 (Real.rpow_nonneg hs0'.le _)) _)
        have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => i ∉ supp mu)
        rw [Finset.card_univ, Fintype.card_fin] at this
        exact_mod_cast this


theorem bt_main {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (C : Coeffs n) (B : ℝ≥0 → Ω → SDEState n)
    (X : SDEState n → ℝ≥0 → Ω → SDEState n) (hX : IsSolutionFamily P C B X)
    (c : SDEState n) (γb : ℝ) (hA : Assumption11 C c γb)
    (mu : Measure (SDEState n)) (h13 : Assumption13 P C X mu) :
    ∀ K : Set (SDEState n), IsCompact K → (interior K).Nonempty →
      K ⊆ openOrthant n →
      ∃ x ∈ openOrthant n, P {ω | ∃ t : ℝ≥0, X x t ω ∈ K} < 1 := by
  intro K hK _ hKo
  have hγ : 0 < γb := hA.2.2.2.1
  have hc : c ∈ openOrthant n := hA.2.2.1
  obtain ⟨δ₀, hδ₀⟩ := bt_exists_delta0 C hγ
  obtain ⟨M, hM⟩ := bt_exists_radius hA
  obtain ⟨ne, hne1, hne⟩ := bt_exists_ne (H := Hconst C c γb δ₀) hγ
  obtain ⟨phat, hphat1, hphat2, pcheck, hp0, hp1, ρe, hρe, h52⟩ :=
    inequalities_5_1_5_2 hn P C B X hX c γb hA mu h13 δ₀ hδ₀
  obtain ⟨Te, hTe, δe, hδe, h53⟩ :=
    lemma_5_2 hn P C B X hX c γb hA mu h13 M hM δ₀ hδ₀ phat ⟨hphat1, hphat2⟩ pcheck
      ⟨hp0, hp1⟩ ρe hρe h52 ne hne
  obtain ⟨θ, hθ0, hθ1, hcon⟩ :=
    proposition_5_1 hn P C B X hX c γb hA mu h13 M hM δ₀ hδ₀ phat ⟨hphat1, hphat2⟩ pcheck
      ⟨hp0, hp1⟩ ρe hρe ne hne Te δe hTe hδe h53
  have hone := one_step_5_11_5_12 hn P C B X hX c γb hA mu h13 M hM δ₀ hδ₀ phat
    ⟨hphat1, hphat2⟩ pcheck ⟨hp0, hp1⟩ ρe hρe ne hne Te δe θ hTe hδe ⟨hθ0, hθ1⟩ hcon
  set T : ℝ≥0 := ((ne : ℝ) * Te).toNNReal with hT
  have hT0 : 0 < T := by
    rw [hT]
    exact Real.toNNReal_pos.2 (mul_pos (Nat.cast_pos.2 (by omega)) hTe)
  have hp : ∀ i ∈ supp mu, 0 < phat i := fun i hi => (hphat1 i hi).1
  have hsum1 : ∑ i ∈ supp mu, phat i ≤ 1 :=
    hphat2.trans (lt_of_lt_of_le hδ₀.2.1 (min_le_right _ _)).le
  obtain ⟨i0, hi0⟩ := exists_not_mem_supp hn P C B X hX c γb hA mu h13.1
  obtain ⟨lam, hlam, hstay⟩ :=
    uniform_box_persistence hn P C B X hX c γb hA K hK hKo T (1 / 2) (by norm_num)
  have hgrid := hitting_to_grid_box hn P C B X hX c γb hA K hK hKo T hT0 (1 / 2) lam
    (by norm_num) hlam hstay
  obtain ⟨u, hu, hbox⟩ := bt_Utheta_box hc mu hp hp0 hθ0 hi0 hlam
  set η : ℝ := min (varsigma c mu phat pcheck θ δe) u with hηdef
  have hη : 0 < η := lt_min (bt_varsigma_pos hc mu hp hsum1 pcheck θ δe hδe) hu
  have hboxη : ∀ y : SDEState n, (∀ i, lam ≤ y i ∧ y i ≤ lam⁻¹) →
      η ≤ Utilde c mu phat pcheck θ δe y := fun y hy => by
    unfold Utilde; exact min_le_min le_rfl (hbox y hy)
  have hnn : ∀ y ∈ openOrthant n, 0 ≤ Utilde c mu phat pcheck θ δe y := fun y hy =>
    le_min (bt_varsigma_pos hc mu hp hsum1 pcheck θ δe hδe).le
      (bt_Utheta_nonneg hc mu phat pcheck θ hy)
  obtain ⟨x, hx, hxs⟩ := bt_Utheta_small hc mu phat hp0 hθ0 (η := η / 2) (by positivity)
  have hmax := excessive_grid_maximal hn P C B X hX c γb hA (Utilde c mu phat pcheck θ δe)
    (bt_Utilde_meas c mu phat pcheck θ δe) hnn T hT0 hone x hx η hη
  refine ⟨x, hx, ?_⟩
  have hsub : {ω | ∃ k : ℕ, ∀ i, lam ≤ X x ((k : ℝ≥0) * T) ω i ∧
      X x ((k : ℝ≥0) * T) ω i ≤ lam⁻¹} ⊆
      {ω | ∃ k : ℕ, η ≤ Utilde c mu phat pcheck θ δe (X x ((k : ℝ≥0) * T) ω)} :=
    fun ω ⟨k, hk⟩ => ⟨k, hboxη _ hk⟩
  have hUx : Utilde c mu phat pcheck θ δe x ≤ Utheta c mu phat pcheck θ x := min_le_right _ _
  have hratio : Utilde c mu phat pcheck θ δe x / η < 1 / 2 := by
    rw [div_lt_iff₀ hη]; linarith
  have hr0 : 0 ≤ Utilde c mu phat pcheck θ δe x / η := div_nonneg (hnn x hx) hη.le
  calc P {ω | ∃ t : ℝ≥0, X x t ω ∈ K}
      ≤ P {ω | ∃ k : ℕ, ∀ i, lam ≤ X x ((k : ℝ≥0) * T) ω i ∧
          X x ((k : ℝ≥0) * T) ω i ≤ lam⁻¹} + ENNReal.ofReal (1 / 2) := hgrid x hx
    _ ≤ P {ω | ∃ k : ℕ, η ≤ Utilde c mu phat pcheck θ δe (X x ((k : ℝ≥0) * T) ω)}
          + ENNReal.ofReal (1 / 2) := by gcongr
    _ ≤ ENNReal.ofReal (Utilde c mu phat pcheck θ δe x / η) + ENNReal.ofReal (1 / 2) := by
          gcongr
    _ < 1 := by
          rw [← ENNReal.ofReal_add hr0 (by norm_num), ENNReal.ofReal_lt_one]
          linarith


end StochKolmogorov.Extinct

open StochKolmogorov.Extinct EthierKurtz

/-- Theorem 5.1 interior transience (Hening and Nguyen, arXiv:1704.06984v1, p. 24),
reduced to the four imported child theorems and the four proved milestone lemmas. -/
theorem solution {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (C : Coeffs n) (B : ℝ≥0 → Ω → SDEState n)
    (X : SDEState n → ℝ≥0 → Ω → SDEState n) (hX : IsSolutionFamily P C B X)
    (c : SDEState n) (γb : ℝ) (hA : Assumption11 C c γb)
    (mu : Measure (SDEState n)) (h13 : Assumption13 P C X mu) :
    ∀ K : Set (SDEState n), IsCompact K → (interior K).Nonempty →
      K ⊆ openOrthant n →
      ∃ x ∈ openOrthant n, P {ω | ∃ t : ℝ≥0, X x t ω ∈ K} < 1 :=
  StochKolmogorov.Extinct.bt_main hn P C B X hX c γb hA mu h13
