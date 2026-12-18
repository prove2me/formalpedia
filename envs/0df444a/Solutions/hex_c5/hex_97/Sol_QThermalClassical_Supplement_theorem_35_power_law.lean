-- Prove2me | solution 1 for QThermalClassical.Supplement.theorem_35_power_law
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:25:18.809927+00:00
-- url     : https://prove2.me/submissions/1ecd5fdc-d8c5-4b01-8634-c485c5cacabb

import Mathlib
import Definitions.hex_87.hex_3f.Def_QThermalClassical_Supplement_powerLawJ
import Definitions.hex_75.hex_04.Def_QThermalClassical_ham
import Definitions.hex_ed.hex_63.Def_QThermalClassical_gibbs
import Definitions.hex_7c.hex_eb.Def_QThermalClassical_IsSeparable
import Definitions.hex_2d.hex_18.Def_QThermalClassical_ent35Coeff
import Theorems.hex_6c.hex_c5.Thm_QThermalClassical_theorem_35

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

open QThermalClassical.Supplement

namespace PL

lemma abs_le_norm2 {D : ℕ} (v : Fin D → ℝ) (j : Fin D) : |v j| ≤ Real.sqrt (∑ i, v i ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => v i ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ j))

lemma J_nonneg {D L : ℕ} (α : ℝ) (x y : Fin D → Fin L) : 0 ≤ powerLawJ D L α x y := by
  unfold powerLawJ
  split_ifs
  · exact le_refl _
  · exact Real.rpow_nonneg (by positivity) _

lemma J_symm {D L : ℕ} (α : ℝ) (x y : Fin D → Fin L) : powerLawJ D L α x y = powerLawJ D L α y x := by
  unfold powerLawJ
  by_cases h : x = y
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]
    congr 3
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

lemma J_le_prod {D L : ℕ} (hD : 1 ≤ D) (α : ℝ) (hα : 0 ≤ α) (x y : Fin D → Fin L) :
    powerLawJ D L α x y ≤ ∏ i, (1 + |((x i : ℕ) : ℝ) - ((y i : ℕ) : ℝ)|) ^ (-(α / D)) := by
  unfold powerLawJ
  split_ifs with h
  · exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _
  · set v : Fin D → ℝ := fun i => ((x i : ℕ) : ℝ) - ((y i : ℕ) : ℝ) with hv
    set N := Real.sqrt (∑ i, v i ^ 2) with hN
    have hN0 : 0 ≤ N := Real.sqrt_nonneg _
    have hprod : ∏ i, (1 + |v i|) ≤ (1 + N) ^ D := by
      calc ∏ i, (1 + |v i|) ≤ ∏ _i : Fin D, (1 + N) :=
            Finset.prod_le_prod (fun i _ => by positivity)
              (fun i _ => by linarith [abs_le_norm2 v i])
        _ = (1 + N) ^ D := by simp
    have hpos : 0 < ∏ i, (1 + |v i|) := Finset.prod_pos fun i _ => by positivity
    have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
    rw [Real.finsetProd_rpow _ _ (fun i _ => by positivity)]
    calc (1 + N) ^ (-α) = ((1 + N) ^ (D : ℝ)) ^ (-(α / D)) := by
          rw [← Real.rpow_mul (by positivity)]; congr 1; field_simp
      _ ≤ (∏ i, (1 + |v i|)) ^ (-(α / D)) :=
          Real.rpow_le_rpow_of_nonpos hpos (by rw [Real.rpow_natCast]; exact hprod)
            (by have : 0 ≤ α / D := div_nonneg hα hDpos.le; linarith)

lemma f_summable {s : ℝ} (hs : 1 < s) : Summable (fun n : ℕ => (1 + (n : ℝ)) ^ (-s)) := by
  have h := (Real.summable_one_div_nat_add_rpow 1 s).mpr hs
  refine h.congr fun n => ?_
  rw [Real.rpow_neg (by positivity), one_div, abs_of_pos (by positivity), add_comm]

lemma one_dim {L : ℕ} (x : ℕ) {s : ℝ} (hs : 1 < s) :
    ∑ t : Fin L, (1 + |(x : ℝ) - ((t : ℕ) : ℝ)|) ^ (-s) ≤
      2 * ∑' n : ℕ, (1 + (n : ℝ)) ^ (-s) := by
  set f : ℕ → ℝ := fun n => (1 + (n : ℝ)) ^ (-s) with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => Real.rpow_nonneg (by positivity) _
  have hsum := f_summable hs
  rw [Fin.sum_univ_eq_sum_range (fun t => (1 + |(x : ℝ) - (t : ℝ)|) ^ (-s)) L]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range L) (fun t => t ≤ x)]
  have h1 : ∑ t ∈ (Finset.range L).filter (fun t => t ≤ x), (1 + |(x : ℝ) - (t : ℝ)|) ^ (-s) ≤
      ∑' n, f n := by
    have e : ∀ t ∈ (Finset.range L).filter (fun t => t ≤ x),
        (1 + |(x : ℝ) - (t : ℝ)|) ^ (-s) = f (x - t) := by
      intro t ht
      have htx : t ≤ x := (Finset.mem_filter.mp ht).2
      simp only [hf]
      rw [Nat.cast_sub htx, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast htx))]
    rw [Finset.sum_congr rfl e, ← Finset.sum_image (g := fun t => x - t) (f := f)]
    · exact hsum.sum_le_tsum _ (fun i _ => hf0 i)
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      simp only at hab
      omega
  have h2 : ∑ t ∈ (Finset.range L).filter (fun t => ¬ t ≤ x), (1 + |(x : ℝ) - (t : ℝ)|) ^ (-s) ≤
      ∑' n, f n := by
    have e : ∀ t ∈ (Finset.range L).filter (fun t => ¬ t ≤ x),
        (1 + |(x : ℝ) - (t : ℝ)|) ^ (-s) = f (t - x) := by
      intro t ht
      have htx : x < t := not_le.mp (Finset.mem_filter.mp ht).2
      simp only [hf]
      rw [Nat.cast_sub htx.le, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast htx.le))]
    rw [Finset.sum_congr rfl e, ← Finset.sum_image (g := fun t => t - x) (f := f)]
    · exact hsum.sum_le_tsum _ (fun i _ => hf0 i)
    · intro a ha b hb hab
      have ha' := not_le.mp (Finset.mem_filter.mp ha).2
      have hb' := not_le.mp (Finset.mem_filter.mp hb).2
      simp only at hab
      omega
  linarith

/-- Uniform bound on the lattice sums for `α > D`. -/
lemma upper {D : ℕ} (hD : 1 ≤ D) (α : ℝ) (hα : (D : ℝ) < α) :
    ∃ C : ℝ, ∀ (L : ℕ) (x : Fin D → Fin L), ∑ y, powerLawJ D L α x y ≤ C := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  set s := α / D with hs
  have hs1 : 1 < s := by rw [hs, lt_div_iff₀ hDpos]; linarith
  set B := 2 * ∑' n : ℕ, (1 + (n : ℝ)) ^ (-s) with hB
  refine ⟨B ^ D, fun L x => ?_⟩
  have hα0 : 0 ≤ α := by linarith
  calc ∑ y, powerLawJ D L α x y
      ≤ ∑ y : Fin D → Fin L, ∏ i, (1 + |((x i : ℕ) : ℝ) - ((y i : ℕ) : ℝ)|) ^ (-s) :=
        Finset.sum_le_sum fun y _ => J_le_prod hD α hα0 x y
    _ = ∏ i, ∑ t : Fin L, (1 + |((x i : ℕ) : ℝ) - ((t : ℕ) : ℝ)|) ^ (-s) := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ ≤ ∏ _i : Fin D, B :=
        Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun t _ => Real.rpow_nonneg (by positivity) _)
          (fun i _ => one_dim (x i : ℕ) hs1)
    _ = B ^ D := by simp

end PL

namespace PL

lemma card_A {D' L : ℕ} (r : ℕ) (hr : r < L) :
    (Finset.univ.filter (fun z : Fin D' → Fin L => ∀ i, (z i : ℕ) ≤ r)).card = (r + 1) ^ D' := by
  have e : Finset.univ.filter (fun z : Fin D' → Fin L => ∀ i, (z i : ℕ) ≤ r) =
      Fintype.piFinset (fun _ : Fin D' => Finset.univ.filter (fun t : Fin L => (t : ℕ) ≤ r)) := by
    ext z; simp [Fintype.mem_piFinset]
  rw [e, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have e2 : Finset.univ.filter (fun t : Fin L => (t : ℕ) ≤ r) = Finset.Iic ⟨r, hr⟩ := by
    ext t; simp [Fin.le_iff_val_le_val]
  rw [e2, Fin.card_Iic]

/-- Divergence at a corner for `α ≤ D`. -/
lemma lower {D : ℕ} (hD : 1 ≤ D) (α : ℝ) (hα : α ≤ (D : ℝ)) (T : ℝ) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ x₀ : Fin D → Fin L, (∀ i, (x₀ i : ℕ) = 0) →
      T < ∑ y, powerLawJ D L α x₀ y := by
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  set K : ℝ := (D' : ℝ) + 2 with hK
  have hK0 : 0 < K := by positivity
  set E : ℝ := ((D' + 1 : ℕ) : ℝ) with hE
  have hE0 : 0 ≤ E := by positivity
  set c : ℝ := K ^ (-E) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hK0 _
  obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.mp
    ((Filter.tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop) (T / c + 2))
  refine ⟨max L₁ 1, le_max_right _ _, fun L hL x₀ hx₀ => ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hL)
  let φ : ℕ → (Fin D' → Fin L) → (Fin (D' + 1) → Fin L) := fun r z =>
    Fin.cons (⟨r % L, Nat.mod_lt _ hL0⟩ : Fin L) z
  let A : ℕ → Finset (Fin D' → Fin L) := fun r =>
    Finset.univ.filter (fun z => ∀ i, (z i : ℕ) ≤ r)
  have hφinj : ∀ r, Set.InjOn (φ r) (A r : Set (Fin D' → Fin L)) := by
    intro r z _ z' _ h
    have := congrArg Fin.tail h
    simpa [φ] using this
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico 1 L) : Set ℕ) (fun r => (A r).image (φ r)) := by
    intro r hr r' hr' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z', _, hzz⟩ := Finset.mem_image.mp hy'
    have h0 := congrFun hzz 0
    simp only [φ, Fin.cons_zero, Fin.mk.injEq] at h0
    have hr1 := (Finset.mem_Ico.mp (Finset.mem_coe.mp hr)).2
    have hr1' := (Finset.mem_Ico.mp (Finset.mem_coe.mp hr')).2
    rw [Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr1'] at h0
    exact hne h0.symm
  have hterm : ∀ r ∈ Finset.Ico 1 L, ∀ z ∈ A r,
      c * ((r : ℝ) + 1) ^ (-E) ≤ powerLawJ (D' + 1) L α x₀ (φ r z) := by
    intro r hr z hz
    have hr1 := Finset.mem_Ico.mp hr
    have hrL : r % L = r := Nat.mod_eq_of_lt hr1.2
    have hzr : ∀ i, (z i : ℕ) ≤ r := (Finset.mem_filter.mp hz).2
    have hne : x₀ ≠ φ r z := by
      intro h
      have := congrArg (fun y => ((y 0 : Fin L) : ℕ)) h
      simp only [φ, Fin.cons_zero, hx₀ 0, hrL] at this
      omega
    have hyr : ∀ i, (((φ r z) i : Fin L) : ℕ) ≤ r := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [φ, hrL]
      · simp [φ, hzr j]
    unfold powerLawJ
    rw [if_neg hne]
    set N := Real.sqrt (∑ i, (((x₀ i : ℕ) : ℝ) - (((φ r z) i : ℕ) : ℝ)) ^ 2) with hN
    have hN0 : 0 ≤ N := Real.sqrt_nonneg _
    have hNle : N ≤ ((D' + 1 : ℕ) : ℝ) * r := by
      rw [hN, Real.sqrt_le_left (by positivity)]
      calc ∑ i, (((x₀ i : ℕ) : ℝ) - (((φ r z) i : ℕ) : ℝ)) ^ 2
          ≤ ∑ _i : Fin (D' + 1), (r : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [hx₀ i, Nat.cast_zero, zero_sub, neg_sq]
            have h1 : (((φ r z) i : ℕ) : ℝ) ≤ r := by exact_mod_cast hyr i
            have h2 : (0 : ℝ) ≤ (((φ r z) i : ℕ) : ℝ) := by positivity
            nlinarith
        _ = ((D' + 1 : ℕ) : ℝ) * (r : ℝ) ^ 2 := by simp
        _ ≤ (((D' + 1 : ℕ) : ℝ) * r) ^ 2 := by
            have h1 : (1 : ℝ) ≤ ((D' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D'
            nlinarith [sq_nonneg (r : ℝ)]
    have hbase : 1 + N ≤ K * ((r : ℝ) + 1) := by
      rw [hK]; push_cast at hNle ⊢
      have : (0 : ℝ) ≤ r := by positivity
      nlinarith
    calc c * ((r : ℝ) + 1) ^ (-E) = (K * ((r : ℝ) + 1)) ^ (-E) := by
          rw [hc, Real.mul_rpow hK0.le (by positivity)]
      _ ≤ (1 + N) ^ (-E) := Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith)
      _ ≤ (1 + N) ^ (-α) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  -- assemble
  have hsub : (Finset.Ico 1 L).biUnion (fun r => (A r).image (φ r)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hmain : c * ∑ r ∈ Finset.Ico 1 L, (1 / ((r : ℝ) + 1)) ≤ ∑ y, powerLawJ (D' + 1) L α x₀ y := by
    calc c * ∑ r ∈ Finset.Ico 1 L, (1 / ((r : ℝ) + 1))
        = ∑ r ∈ Finset.Ico 1 L, ((A r).card : ℝ) * (c * ((r : ℝ) + 1) ^ (-E)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr1 := Finset.mem_Ico.mp hr
          rw [card_A r hr1.2, hE, Real.rpow_neg (by positivity), Real.rpow_natCast]
          push_cast
          field_simp
          ring
      _ ≤ ∑ r ∈ Finset.Ico 1 L, ∑ z ∈ A r, powerLawJ (D' + 1) L α x₀ (φ r z) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun z hz => hterm r hr z hz
      _ = ∑ r ∈ Finset.Ico 1 L, ∑ y ∈ (A r).image (φ r), powerLawJ (D' + 1) L α x₀ y := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_image (hφinj r)]
      _ = ∑ y ∈ (Finset.Ico 1 L).biUnion (fun r => (A r).image (φ r)), powerLawJ (D' + 1) L α x₀ y := by
          rw [Finset.sum_biUnion hdisj]
      _ ≤ ∑ y, powerLawJ (D' + 1) L α x₀ y :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => J_nonneg α x₀ y)
  have hharm : T / c + 1 ≤ ∑ r ∈ Finset.Ico 1 L, (1 / ((r : ℝ) + 1)) := by
    have h1 := hL₁ L (le_trans (le_max_left _ _) hL)
    have h2 : ∑ i ∈ Finset.range L, (1 / ((i : ℝ) + 1)) = 1 + ∑ r ∈ Finset.Ico 1 L, (1 / ((r : ℝ) + 1)) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hL0]
      simp
    linarith
  have h3 : c * (T / c + 1) ≤ c * ∑ r ∈ Finset.Ico 1 L, (1 / ((r : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hharm hc0.le
  have h4 : c * (T / c + 1) = T + c := by field_simp
  linarith

end PL

namespace PL

open QThermalClassical

variable {D L : ℕ}

lemma tanh_gt_half (u : ℝ) (hu : 1 ≤ u) : 1 / 2 < Real.tanh u := by
  rw [Real.tanh_eq_sinh_div_cosh, lt_div_iff₀ (Real.cosh_pos u), Real.sinh_eq, Real.cosh_eq,
    Real.exp_neg]
  have h1 : 2 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h2 : Real.exp u * (Real.exp u)⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_pos u).ne'
  have h3 : 0 < (Real.exp u)⁻¹ := inv_pos.mpr (Real.exp_pos u)
  nlinarith

lemma mem_supp_QZ_inl (x y : Fin D → Fin L) (i : Fin 2) (x' : Fin D → Fin L)
    (p : {p : Fin 2 × Fin 2 // p.1 < p.2}) (ℓ : Fin 2) :
    (Sum.inl (x', p, ℓ) : Ent35Qubit D L 2) ∈ pauliSupport (ent35WordQZ x y i) ↔
      x' = x ∧ (p.1.2 = i ∨ p.1.1 = i) := by
  rw [pauliSupport, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  show ent35WordQ x i (Sum.inl (x', p, ℓ)) ≠ 0 ↔ _
  simp only [ent35WordQ]
  constructor
  · intro h
    by_cases h1 : x' = x ∧ p.1.2 = i
    · exact ⟨h1.1, Or.inl h1.2⟩
    · by_cases h2 : x' = x ∧ p.1.1 = i
      · exact ⟨h2.1, Or.inr h2.2⟩
      · rw [if_neg h1, if_neg h2] at h; exact absurd rfl h
  · rintro ⟨hx, hp⟩
    rcases hp with hp | hp
    · rw [if_pos ⟨hx, hp⟩]; decide
    · by_cases h1 : x' = x ∧ p.1.2 = i
      · rw [if_pos h1]; decide
      · rw [if_neg h1, if_pos ⟨hx, hp⟩]; decide

lemma mem_supp_QZ_inr (x y : Fin D → Fin L) (i : Fin 2) (y' : Fin D → Fin L) (i' : Fin 2) :
    (Sum.inr (y', i') : Ent35Qubit D L 2) ∈ pauliSupport (ent35WordQZ x y i) ↔ y' = y ∧ i' = i := by
  rw [pauliSupport, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  show (if y' = y ∧ i' = i then (3 : Fin 4) else 0) ≠ 0 ↔ _
  constructor
  · intro h; by_contra hc; rw [if_neg hc] at h; exact h rfl
  · intro h; rw [if_pos h]; decide

/-- The pair `(0, 1)`. -/
def p01 : {p : Fin 2 × Fin 2 // p.1 < p.2} := ⟨(0, 1), by decide⟩

lemma QZ_inj (x y x' y' : Fin D → Fin L) (i i' : Fin 2)
    (h : ent35WordQZ x y i = ent35WordQZ x' y' i') : x = x' ∧ y = y' ∧ i = i' := by
  have hc : (Sum.inr (y, i) : Ent35Qubit D L 2) ∈ pauliSupport (ent35WordQZ x' y' i') := by
    rw [← h, mem_supp_QZ_inr]; exact ⟨rfl, rfl⟩
  rw [mem_supp_QZ_inr] at hc
  have hd : (Sum.inl (x, p01, 0) : Ent35Qubit D L 2) ∈ pauliSupport (ent35WordQZ x' y' i') := by
    rw [← h, mem_supp_QZ_inl]
    refine ⟨rfl, ?_⟩
    fin_cases i <;> simp [p01]
  rw [mem_supp_QZ_inl] at hd
  exact ⟨hd.1, hc.1, hc.2⟩

lemma coeff_QZ (J : (Fin D → Fin L) → (Fin D → Fin L) → ℝ) (x y : Fin D → Fin L) (i : Fin 2) :
    ent35Coeff D L 2 0 J (ent35WordQZ x y i) = -J x y := by
  unfold ent35Coeff
  have e1 : (∑ x', ∑ i' : Fin 2, if ent35WordQZ x y i = ent35WordQ x' i' then -(0 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by split_ifs <;> simp
  rw [e1, zero_add]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single i]
      · rw [if_pos rfl]
      · intro i' _ hi'; rw [if_neg]; intro h; exact hi' (QZ_inj x y x y i i' h).2.2.symm
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro y' _ hy'
      exact Finset.sum_eq_zero fun i' _ => by
        rw [if_neg]; intro h; exact hy' (QZ_inj x y x y' i i' h).2.1.symm
    · intro h; exact absurd (Finset.mem_univ y) h
  · intro x' _ hx'
    exact Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun i' _ => by
      rw [if_neg]; intro h; exact hx' (QZ_inj x y x' y' i i' h).1.symm
  · intro h; exact absurd (Finset.mem_univ x) h

lemma abs_coeff_le (J : (Fin D → Fin L) → (Fin D → Fin L) → ℝ) (hJ : ∀ x y, 0 ≤ J x y)
    (P : PauliWord (Ent35Qubit D L 2)) :
    |ent35Coeff D L 2 0 J P| ≤ ∑ x, ∑ y, ∑ i : Fin 2, if P = ent35WordQZ x y i then J x y else 0 := by
  unfold ent35Coeff
  have e1 : (∑ x', ∑ i' : Fin 2, if P = ent35WordQ x' i' then -(0 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by split_ifs <;> simp
  rw [e1, zero_add]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  split_ifs <;> simp [abs_of_nonneg (hJ x y)]

end PL

open QThermalClassical QThermalClassical.Supplement PL in
open Classical in
lemma hloc (D L : ℕ) (α : ℝ) (q : Ent35Qubit D L 2) :
      ∑ P ∈ Finset.univ.filter (fun P : PauliWord (Ent35Qubit D L 2) => q ∈ pauliSupport P),
        |ent35Coeff D L 2 0 (powerLawJ D L α) P| ≤
      ∑ x, ∑ y, ∑ i : Fin 2, if q ∈ pauliSupport (ent35WordQZ x y i) then powerLawJ D L α x y else 0 := by
  refine le_trans (Finset.sum_le_sum fun P _ => abs_coeff_le _ (J_nonneg α) P) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_ite_eq']
  split_ifs with h1 h2 h2
  · exact le_refl _
  · exact absurd (Finset.mem_filter.mp h1).2 h2
  · exact J_nonneg α x y
  · exact le_refl _

open QThermalClassical QThermalClassical.Supplement PL in
open Classical in
theorem solution (D : ℕ) (hD : 1 ≤ D) :
    (∀ β : ℝ, 0 < β → ∀ α : ℝ, α ≤ (D : ℝ) → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ¬ IsSeparable (gibbs (ham (ent35Coeff D L 2 0 (powerLawJ D L α))) β)) ∧
    (∀ α : ℝ, (D : ℝ) < α → ∃ C : ℝ, ∀ (L : ℕ) (q : Ent35Qubit D L 2),
      ∑ P ∈ Finset.univ.filter (fun P : PauliWord (Ent35Qubit D L 2) => q ∈ pauliSupport P),
        |ent35Coeff D L 2 0 (powerLawJ D L α) P| ≤ C) ∧
    (∀ α : ℝ, α ≤ (D : ℝ) → Filter.Tendsto (fun L : ℕ => ⨆ q : Ent35Qubit D L 2,
      ∑ P ∈ Finset.univ.filter (fun P : PauliWord (Ent35Qubit D L 2) => q ∈ pauliSupport P),
        |ent35Coeff D L 2 0 (powerLawJ D L α) P|) Filter.atTop Filter.atTop) := by
  refine ⟨?_, ?_, ?_⟩
  · -- part 1: entanglement for large `L`
    intro β hβ α hα
    obtain ⟨L₀, hL₀1, hL₀⟩ := lower hD α hα (1 / β)
    refine ⟨L₀, fun L hL => ?_⟩
    have hL0 : 0 < L := by omega
    set x₀ : Fin D → Fin L := fun _ => ⟨0, hL0⟩ with hx₀
    have hS := hL₀ L hL x₀ (fun i => rfl)
    have h35 := (QThermalClassical.theorem_35 D L 2 (le_refl 2) 0 (le_refl 0) (powerLawJ D L α)
      (J_symm α) (J_nonneg α)).2.2 β
    apply h35
    refine ⟨x₀, ?_⟩
    have hu : 1 ≤ β * (0 + ∑ y, powerLawJ D L α x₀ y) := by
      rw [zero_add]
      have := mul_lt_mul_of_pos_left hS hβ
      rw [mul_one_div_cancel hβ.ne'] at this
      linarith
    have ht := tanh_gt_half _ hu
    push_cast
    linarith
  · -- part 2: bounded strength for `α > D`
    intro α hα
    obtain ⟨C₀, hC₀⟩ := upper hD α hα
    refine ⟨2 * max C₀ 0, fun L q => (hloc D L α q).trans ?_⟩
    rcases q with ⟨x', p, ℓ⟩ | ⟨y', i'⟩
    · calc ∑ x, ∑ y, ∑ i : Fin 2, (if (Sum.inl (x', p, ℓ) : Ent35Qubit D L 2) ∈
            pauliSupport (ent35WordQZ x y i) then powerLawJ D L α x y else 0)
          ≤ ∑ x, ∑ y, ∑ i : Fin 2, (if x = x' then powerLawJ D L α x y else 0) := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
              Finset.sum_le_sum fun i _ => ?_
            by_cases hmem : (Sum.inl (x', p, ℓ) : Ent35Qubit D L 2) ∈ pauliSupport (ent35WordQZ x y i)
            · have hx : x = x' := ((mem_supp_QZ_inl x y i x' p ℓ).mp hmem).1.symm
              rw [if_pos hmem, if_pos hx]
            · rw [if_neg hmem]; split_ifs <;> first | exact le_refl _ | exact J_nonneg α x y
        _ = 2 * ∑ y, powerLawJ D L α x' y := by
            rw [Finset.sum_eq_single x']
            · simp only [if_pos rfl, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
              rw [← Finset.mul_sum]; push_cast; ring
            · intro x _ hx
              exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun i _ => if_neg hx
            · intro h; exact absurd (Finset.mem_univ x') h
        _ ≤ 2 * max C₀ 0 := by
            have := hC₀ L x'
            have : ∑ y, powerLawJ D L α x' y ≤ max C₀ 0 := this.trans (le_max_left _ _)
            linarith
    · calc ∑ x, ∑ y, ∑ i : Fin 2, (if (Sum.inr (y', i') : Ent35Qubit D L 2) ∈
            pauliSupport (ent35WordQZ x y i) then powerLawJ D L α x y else 0)
          = ∑ x, powerLawJ D L α x y' := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single y']
            · rw [Finset.sum_eq_single i']
              · rw [if_pos ((mem_supp_QZ_inr x y' i' y' i').mpr ⟨rfl, rfl⟩)]
              · intro i _ hi
                rw [if_neg (fun h => hi ((mem_supp_QZ_inr x y' i y' i').mp h).2.symm)]
              · intro h; exact absurd (Finset.mem_univ i') h
            · intro y _ hy
              exact Finset.sum_eq_zero fun i _ =>
                if_neg (fun h => hy ((mem_supp_QZ_inr x y i y' i').mp h).1.symm)
            · intro h; exact absurd (Finset.mem_univ y') h
        _ = ∑ x, powerLawJ D L α y' x := Finset.sum_congr rfl fun x _ => J_symm α x y'
        _ ≤ max C₀ 0 := (hC₀ L y').trans (le_max_left _ _)
        _ ≤ 2 * max C₀ 0 := by have := le_max_right C₀ 0; linarith
  · -- part 3: divergence for `α ≤ D`
    intro α hα
    rw [Filter.tendsto_atTop]
    intro T
    obtain ⟨L₀, hL₀1, hL₀⟩ := lower hD α hα T
    rw [Filter.eventually_atTop]
    refine ⟨L₀, fun L hL => ?_⟩
    have hL0 : 0 < L := by omega
    set x₀ : Fin D → Fin L := fun _ => ⟨0, hL0⟩ with hx₀
    set q₀ : Ent35Qubit D L 2 := Sum.inr (x₀, 0) with hq₀
    have hS := hL₀ L hL x₀ (fun i => rfl)
    refine le_trans hS.le (le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove q₀))
    have hinj : Set.InjOn (fun x => ent35WordQZ x x₀ (0 : Fin 2))
        (Finset.univ : Finset (Fin D → Fin L)) := fun x _ x' _ h =>
      (QZ_inj x x₀ x' x₀ 0 0 h).1
    have e1 : ∑ x, powerLawJ D L α x₀ x =
        ∑ P ∈ Finset.univ.image (fun x => ent35WordQZ x x₀ (0 : Fin 2)),
          |ent35Coeff D L 2 0 (powerLawJ D L α) P| := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [coeff_QZ, abs_neg, abs_of_nonneg (J_nonneg α x x₀), J_symm]
    rw [e1]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro P hP
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hP
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (mem_supp_QZ_inr x x₀ 0 x₀ 0).mpr ⟨rfl, rfl⟩⟩
    · intro _ _ _; exact abs_nonneg _
