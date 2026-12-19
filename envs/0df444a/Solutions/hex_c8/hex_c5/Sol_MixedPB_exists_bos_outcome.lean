-- Prove2me | solution 1 for MixedPB.exists_bos_outcome
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:28:53.088321+00:00
-- url     : https://prove2.me/submissions/0a5b985d-bd24-496b-8350-660d327d6302

import Theorems.hex_c9.hex_fb.Thm_MixedPB_bos_run_properties
set_option autoImplicit false
open MixedPB

namespace BOSExistAux
variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

noncomputable def g (I : Instance n P) (b : Fin n → ℝ) (q : P) (x : ℝ) : ℝ :=
  ∑ i ∈ supporters I q, min (b i) x

noncomputable def h (I : Instance n P) (b : Fin n → ℝ) (q : P) (x : ℝ) : ℝ :=
  x / (g I b q x) ^ 2

lemma g_cont (I : Instance n P) (b : Fin n → ℝ) (q : P) : Continuous (g I b q) := by
  unfold g
  exact continuous_finsetSum _ fun i _ => continuous_const.min continuous_id

lemma g_le_card (I : Instance n P) (b : Fin n → ℝ) (q : P) (x : ℝ) :
    g I b q x ≤ (supporters I q).card * x := by
  unfold g
  calc ∑ i ∈ supporters I q, min (b i) x ≤ ∑ _i ∈ supporters I q, x :=
        Finset.sum_le_sum fun i _ => min_le_right _ _
    _ = _ := by simp

lemma g_le_F (I : Instance n P) (b : Fin n → ℝ) (q : P) (x : ℝ) :
    g I b q x ≤ ∑ i ∈ supporters I q, b i :=
  Finset.sum_le_sum fun i _ => min_le_left _ _

lemma g_pos (I : Instance n P) (b : Fin n → ℝ) (q : P) (hb : ∀ i, 0 ≤ b i)
    {j : Fin n} (hj : j ∈ supporters I q) (hbj : 0 < b j) {x : ℝ} (hx : 0 < x) :
    0 < g I b q x := by
  unfold g
  have h1 : min (b j) x ≤ ∑ i ∈ supporters I q, min (b i) x :=
    Finset.single_le_sum (f := fun i => min (b i) x) (fun i _ => le_min (hb i) hx.le) hj
  have h2 : 0 < min (b j) x := lt_min hbj hx
  linarith

lemma exists_min (I : Instance n P) (b : Fin n → ℝ) (q : P) (hb : ∀ i, 0 ≤ b i)
    (hpos : ∃ j ∈ supporters I q, 0 < b j) :
    ∃ x, 0 < x ∧ g I b q x ≤ I.cost q ∧
      ∀ y, 0 < y → g I b q y ≤ I.cost q → h I b q x ≤ h I b q y := by
  obtain ⟨j, hj, hbj⟩ := hpos
  set N : ℝ := ((supporters I q).card : ℝ) with hNdef
  have hN : 0 < N := by
    have := Finset.card_pos.mpr ⟨j, hj⟩
    rw [hNdef]; exact_mod_cast this
  set F := ∑ i ∈ supporters I q, b i with hFdef
  have hc := I.cost_pos q
  have gpos : ∀ y, 0 < y → 0 < g I b q y := fun y hy => g_pos I b q hb hj hbj hy
  set x0 := I.cost q / N with hx0def
  have hx0 : 0 < x0 := div_pos hc hN
  have hgx0 : g I b q x0 ≤ I.cost q := by
    have := g_le_card I b q x0
    rw [← hNdef] at this
    calc g I b q x0 ≤ N * x0 := this
      _ = I.cost q := by rw [hx0def]; field_simp
  have hFpos : 0 < F := lt_of_lt_of_le (gpos x0 hx0) (g_le_F I b q x0)
  have hlow : ∀ y, 0 < y → 1 / (N ^ 2 * y) ≤ h I b q y := by
    intro y hy
    have h1 := g_le_card I b q y
    rw [← hNdef] at h1
    have h2 := gpos y hy
    unfold h
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : (g I b q y) ^ 2 ≤ (N * y) ^ 2 := pow_le_pow_left₀ h2.le h1 2
    nlinarith
  have hup : ∀ y, 0 < y → y / F ^ 2 ≤ h I b q y := by
    intro y hy
    have h1 := g_le_F I b q y
    rw [← hFdef] at h1
    have h2 := gpos y hy
    unfold h
    exact div_le_div_of_nonneg_left hy.le (by positivity) (pow_le_pow_left₀ h2.le h1 2)
  set H := h I b q x0 with hHdef
  have hHpos : 0 < H := div_pos hx0 (by have := gpos x0 hx0; positivity)
  set a := 1 / (N ^ 2 * H) with hadef
  set B' := H * F ^ 2 with hB'def
  have hapos : 0 < a := by positivity
  set K := Set.Icc a B' ∩ {y | g I b q y ≤ I.cost q} with hKdef
  have hK : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_le (g_cont I b q) continuous_const)
  have hx0K : x0 ∈ K := by
    refine ⟨⟨?_, ?_⟩, hgx0⟩
    · have := hlow x0 hx0
      rw [hadef, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at this
      nlinarith
    · have := hup x0 hx0
      rw [div_le_iff₀ (by positivity)] at this
      rw [hB'def]; linarith
  have hcont : ContinuousOn (h I b q) K := by
    unfold h
    apply ContinuousOn.div continuousOn_id ((g_cont I b q).pow 2).continuousOn
    intro y hy
    exact pow_ne_zero 2 (gpos y (lt_of_lt_of_le hapos hy.1.1)).ne'
  obtain ⟨x, hxK, hxmin⟩ := hK.exists_isMinOn ⟨x0, hx0K⟩ hcont
  refine ⟨x, lt_of_lt_of_le hapos hxK.1.1, hxK.2, fun y hy hgy => ?_⟩
  have hxH : h I b q x ≤ H := hxmin hx0K
  by_cases hya : y < a
  · have hlt : H < 1 / (N ^ 2 * y) := by
      rw [lt_div_iff₀ (by positivity)]
      have h1 : N ^ 2 * y < N ^ 2 * a := mul_lt_mul_of_pos_left hya (by positivity)
      have h2 : H * (N ^ 2 * a) = 1 := by rw [hadef]; field_simp
      nlinarith
    linarith [hlow y hy]
  by_cases hyB : B' < y
  · have hlt : H < y / F ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]; rw [hB'def] at hyB; linarith
    linarith [hup y hy]
  · exact hxmin ⟨⟨not_lt.mp hya, not_lt.mp hyB⟩, hgy⟩

lemma pair_of_x (I : Instance n P) (b : Fin n → ℝ) (q : P) {x : ℝ} (hx : 0 < x)
    (hg : g I b q x ≤ I.cost q) (hgp : 0 < g I b q x) :
    BOSAffordable I b q (g I b q x / I.cost q) (x / g I b q x) ∧
      (x / g I b q x) / (g I b q x / I.cost q) = I.cost q * h I b q x := by
  have hc := I.cost_pos q
  refine ⟨⟨div_pos hgp hc, (div_le_one hc).mpr hg, (div_pos hx hgp).le, ?_⟩, ?_⟩
  · have e1 : g I b q x / I.cost q * (x / g I b q x) * I.cost q = x := by
      field_simp
    have e2 : g I b q x / I.cost q * I.cost q = g I b q x := by field_simp
    rw [e1, e2]; rfl
  · unfold h; field_simp

lemma x_of_pair (I : Instance n P) (b : Fin n → ℝ) (q : P) {α ρ : ℝ}
    (hp : BOSAffordable I b q α ρ) :
    0 < α * ρ * I.cost q ∧ g I b q (α * ρ * I.cost q) ≤ I.cost q ∧
      0 < g I b q (α * ρ * I.cost q) ∧ ρ / α = I.cost q * h I b q (α * ρ * I.cost q) := by
  obtain ⟨hα0, hα1, hρ, heq⟩ := hp
  have hc := I.cost_pos q
  have hgeq : g I b q (α * ρ * I.cost q) = α * I.cost q := heq.symm
  have hgp : 0 < g I b q (α * ρ * I.cost q) := by rw [hgeq]; positivity
  refine ⟨?_, by rw [hgeq]; nlinarith, hgp, ?_⟩
  · by_contra hle
    rw [not_lt] at hle
    have := g_le_card I b q (α * ρ * I.cost q)
    have hcard : (0 : ℝ) ≤ (supporters I q).card := by positivity
    nlinarith
  · unfold h; rw [hgeq]; field_simp

lemma exists_step (I : Instance n P) (B : ℝ) (S : Finset P) (b : Fin n → ℝ)
    (hb : ∀ i, 0 ≤ b i)
    (hns : ∃ q, AffordableAt I B S q ∧ ∃ j ∈ supporters I q, 0 < b j) :
    ∃ p α ρ, AffordableAt I B S p ∧ BOSAffordable I b p α ρ ∧
      ∀ q α' ρ', AffordableAt I B S q → BOSAffordable I b q α' ρ' → ρ / α ≤ ρ' / α' := by
  classical
  let A := Finset.univ.filter fun q => AffordableAt I B S q ∧ ∃ j ∈ supporters I q, 0 < b j
  have hA : A.Nonempty := by
    obtain ⟨q, hq⟩ := hns
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
  let xs : P → ℝ := fun q =>
    if hq : ∃ j ∈ supporters I q, 0 < b j then Classical.choose (exists_min I b q hb hq) else 1
  have xs_spec : ∀ q (hq : ∃ j ∈ supporters I q, 0 < b j),
      0 < xs q ∧ g I b q (xs q) ≤ I.cost q ∧
        ∀ y, 0 < y → g I b q y ≤ I.cost q → h I b q (xs q) ≤ h I b q y := by
    intro q hq
    have := Classical.choose_spec (exists_min I b q hb hq)
    simp only [xs, dif_pos hq]
    exact this
  let val : P → ℝ := fun q => I.cost q * h I b q (xs q)
  obtain ⟨p, hpA, hpmin⟩ := Finset.exists_min_image A val hA
  obtain ⟨haffp, hposp⟩ := (Finset.mem_filter.mp hpA).2
  obtain ⟨hx, hgx, hxmin⟩ := xs_spec p hposp
  obtain ⟨j, hj, hbj⟩ := hposp
  have hgp : 0 < g I b p (xs p) := g_pos I b p hb hj hbj hx
  obtain ⟨hpair, hratio⟩ := pair_of_x I b p hx hgx hgp
  refine ⟨p, _, _, haffp, hpair, fun q α' ρ' haffq hq => ?_⟩
  obtain ⟨hx', hgx', hgp', hratio'⟩ := x_of_pair I b q hq
  have hposq : ∃ j ∈ supporters I q, 0 < b j := by
    by_contra hnone
    simp only [not_exists, not_and, not_lt] at hnone
    have : g I b q (α' * ρ' * I.cost q) ≤ 0 := by
      unfold g
      exact Finset.sum_nonpos fun i hi => (min_le_left _ _).trans (hnone i hi)
    linarith
  have hqA : q ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, haffq, hposq⟩
  have h1 : val p ≤ val q := hpmin q hqA
  have h2 : val q ≤ I.cost q * h I b q (α' * ρ' * I.cost q) :=
    mul_le_mul_of_nonneg_left ((xs_spec q hposq).2.2 _ hx' hgx') (I.cost_pos q).le
  rw [hratio, hratio']
  exact h1.trans h2

lemma update_nonneg (I : Instance n P) (b : Fin n → ℝ) (p : P) (ρ : ℝ)
    (hb : ∀ i, 0 ≤ b i) : ∀ i, 0 ≤ bosUpdate I b p ρ i := by
  intro i; unfold bosUpdate; split_ifs
  · exact le_max_left _ _
  · exact hb i

lemma exists_run (I : Instance n P) (B : ℝ) :
    ∀ (k : ℕ) (b : Fin n → ℝ) (S : Finset P), (∀ i, 0 ≤ b i) → (Finset.univ \ S).card = k →
      ∃ bf T, BOSRun I B b S bf T := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro b S hb hk
    by_cases hstop : ExhaustiveAt I B S ∨
        ∀ q, AffordableAt I B S q → ∀ i ∈ supporters I q, b i ≤ 0
    · exact ⟨b, S, BOSRun.stop b S hstop⟩
    · rw [not_or] at hstop
      have hns : ∃ q, AffordableAt I B S q ∧ ∃ j ∈ supporters I q, 0 < b j := by
        have := hstop.2
        simp only [not_forall, not_le] at this
        obtain ⟨q, hq, j, hj, hbj⟩ := this
        exact ⟨q, hq, j, hj, hbj⟩
      obtain ⟨p, α, ρ, haff, hbos, hmin⟩ := exists_step I B S b hb hns
      have hlt : (Finset.univ \ insert p S).card < k := by
        rw [← hk]
        apply Finset.card_lt_card
        refine ⟨Finset.sdiff_subset_sdiff le_rfl (Finset.subset_insert p S), fun hsub => ?_⟩
        have hp : p ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, haff.1⟩
        have := hsub hp
        simp at this
      obtain ⟨bf, T, hrun⟩ :=
        ih _ hlt (bosUpdate I b p ρ) (insert p S) (update_nonneg I b p ρ hb) rfl
      exact ⟨bf, T, BOSRun.step b S bf T p α ρ haff hbos hmin hrun⟩

end BOSExistAux

open BOSExistAux in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) (P₀ : Finset P) :
    ∃ Pstar, IsBOSOutcome I B b P₀ Pstar ∧ P₀ ⊆ Pstar ∧
      (costSet I P₀ ≤ B → costSet I Pstar ≤ B) := by
  obtain ⟨bf, T, h⟩ := exists_run I B _ b P₀ hb rfl
  obtain ⟨hsub, hfeas, -, -⟩ := bos_run_properties I B b bf P₀ T h hb
  exact ⟨T, ⟨bf, h⟩, hsub, hfeas⟩
