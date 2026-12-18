-- Prove2me | solution 1 for GeneralQPA.lemma_S4_16
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:02:45.343877+00:00
-- url     : https://prove2.me/submissions/11c804cd-f853-4a09-aa14-11d77dde1ddf

import Mathlib
import Definitions.hex_3b.hex_f3.Def_GeneralQPA_Rates
import Definitions.hex_a6.hex_93.Def_GeneralQPA_Tableaux

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open GeneralQPA
open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

namespace S416

lemma rising_succ (x : ℝ) (n : ℕ) : rising x (n + 1) = rising x n * (x + n) := by
  unfold rising; rw [ascPochhammer_succ_eval]

lemma rising_zero (x : ℝ) : rising x 0 = 1 := by unfold rising; simp

lemma rising_pos (x : ℝ) (hx : 0 < x) (n : ℕ) : 0 < rising x n := by
  induction n with
  | zero => rw [rising_zero]; exact one_pos
  | succ n ih => rw [rising_succ]; exact mul_pos ih (by positivity)

lemma rising_add (x : ℝ) (a b : ℕ) : rising x (a + b) = rising x a * rising (x + a) b := by
  induction b with
  | zero => simp [rising_zero]
  | succ b ih =>
    rw [← add_assoc, rising_succ, ih, rising_succ]
    push_cast; ring

lemma rising_shift (x : ℝ) (n : ℕ) : x * rising (x + 1) n = (x + n) * rising x n := by
  induction n with
  | zero => simp [rising_zero]
  | succ n ih =>
    rw [rising_succ, rising_succ]
    push_cast
    have : x * (rising (x + 1) n * (x + 1 + n)) = (x * rising (x + 1) n) * (x + 1 + n) := by ring
    rw [this, ih]; ring

lemma rising_ratio (x : ℝ) (hx : 0 < x) (n : ℕ) :
    rising x n / rising (x + 1) n = x / (x + n) := by
  have h1 := rising_pos (x + 1) (by linarith) n
  have h2 : 0 < x + n := by positivity
  rw [div_eq_div_iff h1.ne' h2.ne']
  have := rising_shift x n
  linarith

/-- the telescoping identity for the overhang prefactor -/
lemma tele_rising (q : ℕ) (hq : 1 ≤ q) : ∀ (c : ℝ) (a : ℕ → ℕ) (M : ℕ), 0 ≤ c →
    (∀ s, s + 1 < q → a s ≤ a (s + 1)) → a (q - 1) ≤ M →
    rising ((a 0 : ℝ) + c + 1) (M - a 0) /
        ∏ s ∈ range q, rising ((a s : ℝ) + (s + 1 : ℕ) + c + 1)
          (if s + 1 < q then a (s + 1) - a s else M - a (q - 1)) =
      ∏ s ∈ range q, ((a s : ℝ) + (s + 1 : ℕ) + c) / ((M : ℝ) + (s + 1 : ℕ) + c) := by
  induction q, hq using Nat.le_induction with
  | base =>
    intro c a M hc _ hM
    simp only [range_one, prod_singleton, zero_add, lt_self_iff_false, if_false, Nat.cast_one]
    simp only [Nat.sub_self] at hM
    have hx : (0 : ℝ) < (a 0 : ℝ) + c + 1 := by positivity
    have := rising_ratio ((a 0 : ℝ) + c + 1) hx (M - a 0)
    rw [show (a 0 : ℝ) + 1 + c + 1 = (a 0 : ℝ) + c + 1 + 1 by ring, this]
    congr 1
    · ring
    · rw [Nat.cast_sub hM]; ring
  | succ q hq ih =>
    intro c a M hc ha hM
    have hq1 : 1 ≤ q := hq
    have ha01 : a 0 ≤ a 1 := ha 0 (by omega)
    -- monotone chain gives a 1 ≤ M
    have hchain' : ∀ j s, s + j ≤ q → a s ≤ a (s + j) := by
      intro j
      induction j with
      | zero => intro s _; simp
      | succ j ihj =>
        intro s hs
        exact le_trans (ihj s (by omega)) (ha (s + j) (by omega))
    have hchain : ∀ s, s ≤ q → a s ≤ a q := by
      intro s hs
      have := hchain' (q - s) s (by omega)
      rwa [Nat.add_sub_cancel' hs] at this
    have haq : a q ≤ M := by simpa using hM
    have ha1M : a 1 ≤ M := le_trans (hchain 1 hq1) haq
    have ih' := ih (c + 1) (fun s => a (s + 1)) M (by linarith)
      (fun s hs => ha (s + 1) (by omega)) (by
        show a (q - 1 + 1) ≤ M
        rw [Nat.sub_add_cancel hq1]; exact haq)
    -- split the numerator
    have hsplit : M - a 0 = (a 1 - a 0) + (M - a 1) := by omega
    rw [hsplit, rising_add]
    have hc1 : ((a 0 : ℝ) + c + 1) + ((a 1 - a 0 : ℕ) : ℝ) = (a 1 : ℝ) + c + 1 := by
      rw [Nat.cast_sub ha01]; ring
    rw [hc1]
    rw [prod_range_succ', prod_range_succ']
    simp only [zero_add, Nat.cast_one]
    rw [if_pos (by omega : 1 < q + 1)]
    have e1 : ∀ s ∈ range q, rising ((a (s + 1) : ℝ) + ((s + 1 + 1 : ℕ) : ℝ) + c + 1)
        (if s + 1 + 1 < q + 1 then a (s + 1 + 1) - a (s + 1) else M - a (q + 1 - 1)) =
        rising ((a (s + 1) : ℝ) + ((s + 1 : ℕ) : ℝ) + (c + 1) + 1)
        (if s + 1 < q then a (s + 1 + 1) - a (s + 1) else M - a (q - 1 + 1)) := by
      intro s _
      congr 1
      · push_cast; ring
      · have : q - 1 + 1 = q + 1 - 1 := by omega
        rw [this]
        by_cases hs : s + 1 < q
        · rw [if_pos hs, if_pos (by omega)]
        · rw [if_neg hs, if_neg (by omega)]
    have e2 : ∀ s ∈ range q, ((a (s + 1) : ℝ) + ((s + 1 + 1 : ℕ) : ℝ) + c) /
        ((M : ℝ) + ((s + 1 + 1 : ℕ) : ℝ) + c) =
        ((a (s + 1) : ℝ) + ((s + 1 : ℕ) : ℝ) + (c + 1)) / ((M : ℝ) + ((s + 1 : ℕ) : ℝ) + (c + 1)) := by
      intro s _
      push_cast; congr 1 <;> ring
    rw [prod_congr rfl e1, prod_congr rfl e2, ← ih']
    -- now a pure field identity
    set x0 : ℝ := (a 0 : ℝ) + c + 1 with hx0def
    set x1 : ℝ := (a 1 : ℝ) + c + 1 with hx1def
    have hx0 : (0 : ℝ) < x0 := by positivity
    have hx1 : (0 : ℝ) < x1 := by positivity
    have hMc : (0 : ℝ) < (M : ℝ) + c + 1 := by positivity
    have hr1 := rising_ratio x0 hx0 (a 1 - a 0)
    have hr2 := rising_ratio x1 hx1 (M - a 1)
    have hs1 : x0 + ((a 1 - a 0 : ℕ) : ℝ) = x1 := by rw [Nat.cast_sub ha01]; simp only [hx0def, hx1def]; ring
    have hs2 : x1 + ((M - a 1 : ℕ) : ℝ) = (M : ℝ) + c + 1 := by rw [Nat.cast_sub ha1M]; simp only [hx1def]; ring
    rw [hs1] at hr1
    rw [hs2] at hr2
    have hp1 := rising_pos (x0 + 1) (by linarith) (a 1 - a 0)
    have hp2 := rising_pos (x1 + 1) (by linarith) (M - a 1)
    have h1 : rising x0 (a 1 - a 0) = rising (x0 + 1) (a 1 - a 0) * (x0 / x1) := by
      rw [← hr1]; field_simp
    have h2 : rising x1 (M - a 1) = rising (x1 + 1) (M - a 1) * (x1 / ((M : ℝ) + c + 1)) := by
      rw [← hr2]; field_simp
    have e3 : (a 0 : ℝ) + 1 + c + 1 = x0 + 1 := by simp only [hx0def]; ring
    have e4 : (a 1 : ℝ) + (c + 1) + 1 = x1 + 1 := by simp only [hx1def]; ring
    have e5 : (a 0 : ℝ) + 1 + c = x0 := by simp only [hx0def]; ring
    have e6 : (M : ℝ) + 1 + c = (M : ℝ) + c + 1 := by ring
    rw [e3, e4, e5, e6, h1, h2]
    set P := ∏ s ∈ range q, rising ((a (s + 1) : ℝ) + ((s + 1 : ℕ) : ℝ) + (c + 1) + 1)
        (if s + 1 < q then a (s + 1 + 1) - a (s + 1) else M - a (q - 1 + 1)) with hP
    have hPpos : 0 < P := prod_pos (fun s _ => rising_pos _ (by positivity) _)
    field_simp

end S416

namespace S416

variable {d : ℕ}

lemma fact_rising (n k : ℕ) : (Nat.factorial n : ℝ) * rising ((n : ℝ) + 1) k = (Nat.factorial (n + k) : ℝ) := by
  induction k with
  | zero => simp [rising_zero]
  | succ k ih =>
    rw [rising_succ, ← mul_assoc, ih, ← add_assoc, Nat.factorial_succ]
    push_cast; ring

lemma prod_diff_le {ι : Type} [DecidableEq ι] (s : Finset ι) (a b c : ι → ℝ)
    (h : ∀ j ∈ s, |a j| ≤ c j ∧ |b j| ≤ c j) :
    |∏ j ∈ s, a j - ∏ j ∈ s, b j| ≤ ∑ t ∈ s, |a t - b t| * ∏ j ∈ s.erase t, c j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert l s hl ih =>
    have ih' := ih (fun j hj => h j (mem_insert_of_mem hj))
    have hl' := h l (mem_insert_self l s)
    have hA : |∏ j ∈ s, a j| ≤ ∏ j ∈ s, c j := by
      rw [Finset.abs_prod]
      exact prod_le_prod (fun j _ => abs_nonneg _) (fun j hj => (h j (mem_insert_of_mem hj)).1)
    rw [prod_insert hl, prod_insert hl, sum_insert hl, erase_insert hl]
    have e : ∀ t ∈ s, ∏ j ∈ (insert l s).erase t, c j = c l * ∏ j ∈ s.erase t, c j := by
      intro t ht
      have : (insert l s).erase t = insert l (s.erase t) := by
        rw [erase_insert_of_ne (fun h' => hl (by rw [h']; exact ht))]
      rw [this, prod_insert (fun h' => hl (mem_of_mem_erase h'))]
    rw [sum_congr rfl (fun t ht => by rw [e t ht])]
    have hcl : 0 ≤ c l := le_trans (abs_nonneg _) hl'.1
    calc |a l * ∏ j ∈ s, a j - b l * ∏ j ∈ s, b j|
        = |(a l - b l) * ∏ j ∈ s, a j + b l * (∏ j ∈ s, a j - ∏ j ∈ s, b j)| := by ring_nf
      _ ≤ |a l - b l| * |∏ j ∈ s, a j| + |b l| * |∏ j ∈ s, a j - ∏ j ∈ s, b j| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
      _ ≤ |a l - b l| * ∏ j ∈ s, c j + c l * ∑ t ∈ s, |a t - b t| * ∏ j ∈ s.erase t, c j := by
          gcongr
          exact hl'.2
      _ = |a l - b l| * ∏ j ∈ s, c j + ∑ t ∈ s, |a t - b t| * (c l * ∏ j ∈ s.erase t, c j) := by
          rw [Finset.mul_sum]
          congr 1
          apply sum_congr rfl
          intro t _
          ring

/-- the row `k + 1 + s` -/
def rowOf (k : Fin d) (s : ℕ) : Fin d := if h : k.val + 1 + s < d then ⟨k.val + 1 + s, h⟩ else k

lemma reindex (k t : Fin d) (hkt : k < t) (f : Fin d → ℝ) :
    ∏ ℓ ∈ univ.filter (fun ℓ => k < ℓ ∧ ℓ ≤ t), f ℓ =
      ∏ s ∈ range (t.val - k.val), f (rowOf k s) := by
  symm
  apply Finset.prod_nbij' (fun s => rowOf k s) (fun ℓ => ℓ.val - k.val - 1)
  · intro s hs
    rw [mem_range] at hs
    have h : k.val + 1 + s < d := by have := t.isLt; omega
    simp only [mem_filter, mem_univ, true_and, rowOf, dif_pos h, Fin.lt_iff_val_lt_val,
      Fin.le_iff_val_le_val]
    omega
  · intro ℓ hℓ
    simp only [mem_filter, mem_univ, true_and, Fin.lt_iff_val_lt_val, Fin.le_iff_val_le_val] at hℓ
    rw [mem_range]; omega
  · intro s hs
    rw [mem_range] at hs
    have h : k.val + 1 + s < d := by have := t.isLt; omega
    simp only [rowOf, dif_pos h]; omega
  · intro ℓ hℓ
    simp only [mem_filter, mem_univ, true_and, Fin.lt_iff_val_lt_val, Fin.le_iff_val_le_val] at hℓ
    have h : k.val + 1 + (ℓ.val - k.val - 1) < d := by have := ℓ.isLt; omega
    simp only [rowOf, dif_pos h]
    ext; simp only; omega
  · intro s _; rfl

end S416

open S416 in
theorem solution {d : ℕ} (p : Fin d → ℝ) (hp : IsNondegSpectrum p) (k : Fin d) (ϵ : ℝ)
    (hϵ : IsAdmissibleEps p ϵ) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, 1 ≤ m → ∀ ς ∈ partitionsOf d n,
      normalized ς n ∈ typicalRegion p ϵ →
        |intensivePrefactor ς k m -
            ∏ ℓ ∈ Finset.univ.filter (fun ℓ => k < ℓ ∧ ℓ ≤ terminalRow ς k m),
              nGap (normalized ς n) k ℓ / ((m : ℝ) / n)| ≤ K / n := by
  have hϵ0 : 0 < ϵ := hϵ.1
  refine ⟨(d : ℝ) ^ 2 / ϵ, 1, ?_⟩
  intro n hn m hm ς hς hx
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hanti : Antitone ς := (Finset.mem_filter.mp hς).2.1
  have hgap := hx.2.2.2.1
  have hK0 : 0 ≤ (d : ℝ) ^ 2 / ϵ / n := by positivity
  have hd0 : 0 < d := Fin.pos k
  -- terminal row facts
  have hne : (univ.filter (IsTerminalCandidate ς k m)).Nonempty := by
    refine ⟨⟨d - 1, by omega⟩, ?_⟩
    simp only [mem_filter, mem_univ, true_and, IsTerminalCandidate]
    intro h; omega
  set t := terminalRow ς k m with htdef
  have ht : t = (univ.filter (IsTerminalCandidate ς k m)).min' hne := by
    rw [htdef]; unfold terminalRow; rw [dif_pos hne]
  have htc : IsTerminalCandidate ς k m t := by
    rw [ht]; exact (mem_filter.mp (min'_mem _ hne)).2
  have htmin : ∀ i, IsTerminalCandidate ς k m i → t ≤ i := by
    intro i hi; rw [ht]; exact min'_le _ _ (mem_filter.mpr ⟨mem_univ _, hi⟩)
  have hkt0 : k ≤ t := by
    by_contra hlt
    push Not at hlt
    have h1 : t.val + 1 < d := by have := k.isLt; simp only [Fin.lt_iff_val_lt_val] at hlt; omega
    have := htc h1
    have h2 : ς k ≤ ς (nextRow t h1) := hanti (by
      simp only [nextRow, Fin.le_iff_val_le_val]; simp only [Fin.lt_iff_val_lt_val] at hlt; omega)
    omega
  have hT2 : ∀ ℓ : Fin d, k < ℓ → ℓ ≤ t → ς k - ς ℓ ≤ m := by
    intro ℓ hkl hlt
    have hl1 : ℓ.val - 1 < d := by have := ℓ.isLt; omega
    set i : Fin d := ⟨ℓ.val - 1, hl1⟩ with hi
    have hit : i < t := by
      simp only [hi, Fin.lt_iff_val_lt_val, Fin.le_iff_val_le_val] at hkl hlt ⊢; omega
    have hnc : ¬ IsTerminalCandidate ς k m i := fun hc => absurd (htmin i hc) (not_le.mpr hit)
    simp only [IsTerminalCandidate, not_forall, not_lt] at hnc
    obtain ⟨h1, h2⟩ := hnc
    have : nextRow i h1 = ℓ := by
      ext; simp only [nextRow, hi]; simp only [Fin.lt_iff_val_lt_val] at hkl; omega
    rw [this] at h2
    exact h2
  -- overhang values
  have hμ : ∀ ℓ : Fin d, overhangRemoval ς k m ℓ =
      if ℓ < k then ς ℓ
      else if ℓ < t then (if h : ℓ.val + 1 < d then ς (nextRow ℓ h) else ς ℓ)
      else if ℓ = t then ς k - m else ς ℓ := fun ℓ => rfl
  by_cases hkt : k < t
  · -- main case
    set q := t.val - k.val with hq
    have hq1 : 1 ≤ q := by simp only [Fin.lt_iff_val_lt_val] at hkt; omega
    have hrow : ∀ s, s < q → (rowOf k s).val = k.val + 1 + s := by
      intro s hs
      have h : k.val + 1 + s < d := by have := t.isLt; omega
      simp only [rowOf, dif_pos h]
    have hrow_k : ∀ s, s < q → k < rowOf k s := by
      intro s hs; simp only [Fin.lt_iff_val_lt_val, hrow s hs]; omega
    have hrow_t : ∀ s, s < q → rowOf k s ≤ t := by
      intro s hs; simp only [Fin.le_iff_val_le_val, hrow s hs]; omega
    set a : ℕ → ℕ := fun s => (ς k - ς (rowOf k s)).toNat with ha
    have hanon : ∀ s, s < q → 0 ≤ ς k - ς (rowOf k s) := by
      intro s hs; have := hanti (hrow_k s hs).le; omega
    have hacast : ∀ s, s < q → ((a s : ℕ) : ℝ) = ((ς k : ℝ) - ς (rowOf k s)) := by
      intro s hs
      simp only [ha]
      have := hanon s hs
      have e : ((ς k - ς (rowOf k s)).toNat : ℤ) = ς k - ς (rowOf k s) := Int.toNat_of_nonneg this
      have : (((ς k - ς (rowOf k s)).toNat : ℕ) : ℝ) = (((ς k - ς (rowOf k s)).toNat : ℤ) : ℝ) := by
        push_cast; rfl
      rw [this, e]; push_cast; ring
    have hamono : ∀ s, s + 1 < q → a s ≤ a (s + 1) := by
      intro s hs
      simp only [ha]
      have h1 : ς (rowOf k (s + 1)) ≤ ς (rowOf k s) := hanti (by
        simp only [Fin.le_iff_val_le_val, hrow s (by omega), hrow (s + 1) hs]; omega)
      omega
    have haM : a (q - 1) ≤ m := by
      have h1 : rowOf k (q - 1) = t := by
        ext; rw [hrow (q - 1) (by omega)]; omega
      simp only [ha, h1]
      have := hT2 t hkt le_rfl
      omega
    have hrow0 : rowOf k 0 = nextRow k (by have := t.isLt; simp only [Fin.lt_iff_val_lt_val] at hkt; omega) := by
      ext; rw [hrow 0 (by omega)]; simp [nextRow]
    -- the prefactor
    have hmk : (ς k - overhangRemoval ς k m k).toNat = a 0 := by
      rw [hμ k]
      have hk1 : k.val + 1 < d := by have := t.isLt; simp only [Fin.lt_iff_val_lt_val] at hkt; omega
      rw [if_neg (lt_irrefl k), if_pos hkt, dif_pos hk1]
      simp only [ha, hrow0]
    have hml : ∀ s ∈ range q, (ς (rowOf k s) - overhangRemoval ς k m (rowOf k s)).toNat =
        (if s + 1 < q then a (s + 1) - a s else m - a (q - 1)) := by
      intro s hs
      rw [mem_range] at hs
      rw [hμ (rowOf k s), if_neg (not_lt.mpr (hrow_k s hs).le)]
      by_cases hs1 : s + 1 < q
      · have hlt : rowOf k s < t := by
          simp only [Fin.lt_iff_val_lt_val, hrow s hs]; omega
        have h1 : (rowOf k s).val + 1 < d := by rw [hrow s hs]; have := t.isLt; omega
        rw [if_pos hlt, dif_pos h1, if_pos hs1]
        have e : nextRow (rowOf k s) h1 = rowOf k (s + 1) := by
          ext; simp only [nextRow]; rw [hrow s hs, hrow (s + 1) hs1]; omega
        rw [e]
        simp only [ha]
        have := hanon s hs
        have := hanon (s + 1) hs1
        have h2 : ς (rowOf k (s + 1)) ≤ ς (rowOf k s) := hanti (by
          simp only [Fin.le_iff_val_le_val, hrow s hs, hrow (s + 1) hs1]; omega)
        omega
      · have heq : rowOf k s = t := by
          ext; rw [hrow s hs]; omega
        rw [if_neg (by rw [heq]; exact lt_irrefl t), if_pos heq, if_neg hs1]
        have hq' : q - 1 = s := by omega
        rw [hq']
        simp only [ha, heq]
        have := hT2 t hkt le_rfl
        have h0 : 0 ≤ ς k - ς t := by have := hanti hkt.le; omega
        omega
    have hsg : ∀ s ∈ range q, ((shiftedGap ς k (rowOf k s) : ℤ) : ℝ) + 1 =
        (a s : ℝ) + ((s + 1 : ℕ) : ℝ) + 0 + 1 := by
      intro s hs
      rw [mem_range] at hs
      rw [hacast s hs]
      simp only [shiftedGap]
      push_cast
      rw [show ((rowOf k s : ℕ) : ℝ) = (k : ℕ) + 1 + s by exact_mod_cast hrow s hs]
      ring
    have hpref : intensivePrefactor ς k m =
        ∏ s ∈ range q, ((a s : ℝ) + ((s + 1 : ℕ) : ℝ) + 0) / ((m : ℝ) + ((s + 1 : ℕ) : ℝ) + 0) := by
      rw [← tele_rising q hq1 0 a m le_rfl hamono haM]
      unfold intensivePrefactor
      rw [hmk, reindex k t hkt]
      have ha0m : a 0 ≤ m := le_trans (by
        have h := fun j s (hs : s + j ≤ q - 1) => (show a s ≤ a (s + j) from by
          induction j with
          | zero => simp
          | succ j ihj => exact le_trans (ihj (by omega)) (hamono (s + j) (by omega)))
        have := h (q - 1) 0 (by omega)
        simpa using this) haM
      have hfr := fact_rising (a 0) (m - a 0)
      rw [Nat.add_sub_cancel' ha0m] at hfr
      have hfa : (0 : ℝ) < (Nat.factorial (a 0) : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have hnum : (Nat.factorial m : ℝ) / (Nat.factorial (a 0) : ℝ) =
          rising ((a 0 : ℝ) + 0 + 1) (m - a 0) := by
        rw [add_zero, ← hfr]; field_simp
      have hden : ∏ s ∈ range q, rising (((shiftedGap ς k (rowOf k s) : ℤ) : ℝ) + 1)
          (ς (rowOf k s) - overhangRemoval ς k m (rowOf k s)).toNat =
          ∏ s ∈ range q, rising ((a s : ℝ) + ((s + 1 : ℕ) : ℝ) + 0 + 1)
            (if s + 1 < q then a (s + 1) - a s else m - a (q - 1)) :=
        prod_congr rfl (fun s hs => by rw [hml s hs, hsg s hs])
      rw [div_eq_mul_inv (rising _ _), ← hnum, ← hden]
      simp only [one_div]
      rw [prod_inv_distrib]
    have happrox : ∏ ℓ ∈ Finset.univ.filter (fun ℓ => k < ℓ ∧ ℓ ≤ t),
        nGap (normalized ς n) k ℓ / ((m : ℝ) / n) = ∏ s ∈ range q, (a s : ℝ) / m := by
      rw [reindex k t hkt]
      apply prod_congr rfl
      intro s hs
      rw [mem_range] at hs
      simp only [nGap, normalized, hacast s hs]
      field_simp
    rw [hpref, happrox]
    -- error estimate
    have ha_le : ∀ s ∈ range q, (a s : ℝ) ≤ m := by
      intro s hs
      rw [mem_range] at hs
      have h := fun j s' (hs' : s' + j ≤ q - 1) => (show a s' ≤ a (s' + j) from by
          induction j with
          | zero => simp
          | succ j ihj => exact le_trans (ihj (by omega)) (hamono (s' + j) (by omega)))
      have := h (q - 1 - s) s (by omega)
      rw [show s + (q - 1 - s) = q - 1 by omega] at this
      exact_mod_cast le_trans this haM
    have hmlow : (n : ℝ) * ϵ ≤ m := by
      have h1 := hgap k (rowOf k 0) (hrow_k 0 (by omega))
      simp only [normalized] at h1
      rw [← sub_div, le_div_iff₀ hn0] at h1
      have h2 := ha_le 0 (by simp; omega)
      rw [hacast 0 (by omega)] at h2
      linarith
    have hterm : ∀ s ∈ range q, |((a s : ℝ) + ((s + 1 : ℕ) : ℝ) + 0) / ((m : ℝ) + ((s + 1 : ℕ) : ℝ) + 0) -
        (a s : ℝ) / m| ≤ d / (n * ϵ) := by
      intro s hs
      have hs' := mem_range.mp hs
      have hal := ha_le s hs
      have ha0 : (0 : ℝ) ≤ a s := Nat.cast_nonneg _
      have hsd : ((s + 1 : ℕ) : ℝ) ≤ d := by
        have : s + 1 ≤ d := by have := t.isLt; omega
        exact_mod_cast this
      have hs0 : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
      have e : ((a s : ℝ) + ((s + 1 : ℕ) : ℝ) + 0) / ((m : ℝ) + ((s + 1 : ℕ) : ℝ) + 0) - (a s : ℝ) / m =
          ((s + 1 : ℕ) : ℝ) * ((m : ℝ) - a s) / ((m : ℝ) * ((m : ℝ) + ((s + 1 : ℕ) : ℝ))) := by
        field_simp; ring
      rw [e, abs_of_nonneg (by apply div_nonneg <;> nlinarith)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : ((s + 1 : ℕ) : ℝ) * ((m : ℝ) - a s) * (n * ϵ) ≤ ((s + 1 : ℕ) : ℝ) * m * m := by
        have : ((m : ℝ) - a s) * (n * ϵ) ≤ m * m := by nlinarith
        nlinarith
      have h2 : ((s + 1 : ℕ) : ℝ) * m * m ≤ d * ((m : ℝ) * ((m : ℝ) + ((s + 1 : ℕ) : ℝ))) := by
        have : ((s + 1 : ℕ) : ℝ) * m * m ≤ d * (m * m) := by nlinarith
        nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hm0.le) hs0.le]
      linarith
    have hbound : ∀ j ∈ range q, |((a j : ℝ) + ((j + 1 : ℕ) : ℝ) + 0) / ((m : ℝ) + ((j + 1 : ℕ) : ℝ) + 0)| ≤ 1 ∧
        |(a j : ℝ) / m| ≤ 1 := by
      intro j hj
      have hal := ha_le j hj
      have ha0 : (0 : ℝ) ≤ a j := Nat.cast_nonneg _
      constructor
      · rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; linarith
      · rw [abs_of_nonneg (by positivity), div_le_one hm0]; exact hal
    refine (prod_diff_le _ _ _ (fun _ => (1 : ℝ)) hbound).trans ?_
    simp only [prod_const_one, mul_one]
    calc ∑ s ∈ range q, |((a s : ℝ) + ((s + 1 : ℕ) : ℝ) + 0) / ((m : ℝ) + ((s + 1 : ℕ) : ℝ) + 0) -
          (a s : ℝ) / m| ≤ ∑ s ∈ range q, (d : ℝ) / (n * ϵ) := sum_le_sum hterm
      _ = (q : ℝ) * (d / (n * ϵ)) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ (d : ℝ) * (d / (n * ϵ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : q ≤ d := by have := t.isLt; omega
          exact_mod_cast this
      _ = (d : ℝ) ^ 2 / ϵ / n := by field_simp
  · -- t = k: both sides are 1
    have htk : t = k := le_antisymm (not_lt.mp hkt) hkt0
    have hempty : univ.filter (fun ℓ : Fin d => k < ℓ ∧ ℓ ≤ t) = ∅ := by
      ext ℓ
      simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_and, not_le]
      intro h; rw [htk]; exact h
    have hmk : (ς k - overhangRemoval ς k m k).toNat = m := by
      rw [hμ k, if_neg (lt_irrefl k), if_neg (by rw [htk]; exact lt_irrefl k), if_pos htk.symm]
      omega
    unfold intensivePrefactor
    rw [← htdef, hempty, hmk, prod_empty, prod_empty]
    have : (Nat.factorial m : ℝ) / (Nat.factorial m : ℝ) * 1 - 1 = 0 := by
      have : (0 : ℝ) < Nat.factorial m := by exact_mod_cast Nat.factorial_pos m
      field_simp; ring
    rw [this, abs_zero]
    positivity
