-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.sideProb_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:24:25.470401+00:00
-- url     : https://prove2.me/submissions/0a111b35-f3e1-4c24-af75-f1a04ab4dcf2

import Mathlib
import Definitions.hex_20.hex_28.Def_OfflineStochMatch_Attenuation_Setting
import Definitions.hex_4a.hex_dc.Def_OfflineStochMatch_Attenuation_SideProb

namespace OfflineStochMatch.Attenuation.SideFormulaAux
open OfflineStochMatch.Attenuation

lemma sum4_prod {ι : Type} [Fintype ι] [DecidableEq ι] (h : ι → Bool → Bool → Bool → Bool → ℝ) :
    (∑ B : ι → Bool, ∑ Y : ι → Bool, ∑ A : ι → Bool, ∑ P : ι → Bool,
      ∏ i, h i (B i) (Y i) (A i) (P i)) =
    ∏ i, ∑ b : Bool, ∑ c : Bool, ∑ a : Bool, ∑ d : Bool, h i b c a d := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun B _ => ?_)
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun Y _ => ?_)
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  rw [Fintype.prod_sum]

/-- per-edge indicator used to decompose `SideOK` -/
def iota {ι : Type} [DecidableEq ι] (F D : Finset ι) (i : ι) (b c a d : Bool) : ℝ :=
  if i ∈ F then (if b = true ∧ c = true ∧ a = true ∧ d = false then 1 else 0)
  else if i ∈ D then (if ¬ (b = true ∧ c = true ∧ a = true) then 1 else 0) else 1

lemma prod_iota {ι : Type} [Fintype ι] [DecidableEq ι] (F D : Finset ι) (hF : F ⊆ D)
    (B Y A P : ι → Bool) :
    ∏ i, iota F D i (B i) (Y i) (A i) (P i) =
      if (∀ i ∈ D, ¬ (B i = true ∧ Y i = true ∧ A i = true ∧ P i = true)) ∧
          F = D.filter (fun i => B i = true ∧ Y i = true ∧ A i = true ∧ P i = false)
      then 1 else 0 := by
  split_ifs with h
  · apply Finset.prod_eq_one
    intro i _
    obtain ⟨h1, h2⟩ := h
    unfold iota
    by_cases hiF : i ∈ F
    · have : i ∈ D.filter (fun i => B i = true ∧ Y i = true ∧ A i = true ∧ P i = false) := h2 ▸ hiF
      rw [Finset.mem_filter] at this
      simp [hiF, this.2]
    · by_cases hiD : i ∈ D
      · have hnf : ¬ (B i = true ∧ Y i = true ∧ A i = true ∧ P i = false) := by
          intro hc; apply hiF; rw [h2]; exact Finset.mem_filter.mpr ⟨hiD, hc⟩
        have hns := h1 i hiD
        have : ¬ (B i = true ∧ Y i = true ∧ A i = true) := by
          rintro ⟨hb, hy, ha⟩
          cases hp : P i
          · exact hnf ⟨hb, hy, ha, hp⟩
          · exact hns ⟨hb, hy, ha, hp⟩
        simp [hiF, hiD, this]
      · simp [hiF, hiD]
  · rw [not_and_or] at h
    rcases h with h | h
    · push Not at h
      obtain ⟨i, hiD, hb, hy, ha, hp⟩ := h
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      unfold iota
      by_cases hiF : i ∈ F
      · simp [hiF, hp]
      · simp [hiF, hiD, hb, hy, ha]
    · -- F differs from the fail set
      obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ F ↔ i ∈ D.filter
          (fun i => B i = true ∧ Y i = true ∧ A i = true ∧ P i = false)) := by
        by_contra hc; push Not at hc; exact h (Finset.ext hc)
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      unfold iota
      rw [Finset.mem_filter] at hi
      by_cases hiF : i ∈ F
      · have : ¬ (B i = true ∧ Y i = true ∧ A i = true ∧ P i = false) := by
          intro hc; exact hi ⟨fun _ => ⟨hF hiF, hc⟩, fun _ => hiF⟩
        simp [hiF, this]
      · have hc : i ∈ D ∧ (B i = true ∧ Y i = true ∧ A i = true ∧ P i = false) := by
          by_contra hc; exact hi ⟨fun h' => absurd h' hiF, fun h' => absurd h' hc⟩
        simp [hiF, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1]


variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

open Classical in
lemma sideOK_indicator (G : EdmondsMatching65.Polyhedron.Graph V E) (t : V → ℕ∞) (e : E) (r : V)
    (B Y A P : E → Bool) :
    (if SideOK G t e r B Y A P then (1 : ℝ) else 0) =
      ∑ F ∈ (otherIncident G e r).powerset.filter (fun F => (F.card : ℕ∞) + 1 ≤ t r),
        ∏ i, iota F (otherIncident G e r) i (B i) (Y i) (A i) (P i) := by
  set D := otherIncident G e r with hD
  set Fc := D.filter (fun i => B i = true ∧ Y i = true ∧ A i = true ∧ P i = false) with hFc
  have hsum : ∑ F ∈ D.powerset.filter (fun F => (F.card : ℕ∞) + 1 ≤ t r),
        ∏ i, iota F D i (B i) (Y i) (A i) (P i) =
      ∑ F ∈ D.powerset.filter (fun F => (F.card : ℕ∞) + 1 ≤ t r),
        (if (∀ i ∈ D, ¬ (B i = true ∧ Y i = true ∧ A i = true ∧ P i = true)) then
          (if Fc = F then (1:ℝ) else 0) else 0) := by
    refine Finset.sum_congr rfl (fun F hF => ?_)
    have hFD : F ⊆ D := (Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1)
    rw [prod_iota F D hFD]
    by_cases h1 : ∀ i ∈ D, ¬ (B i = true ∧ Y i = true ∧ A i = true ∧ P i = true)
    · by_cases h2 : Fc = F
      · rw [if_pos ⟨h1, h2.symm.trans hFc⟩, if_pos h1, if_pos h2]
      · rw [if_neg (fun h => h2 (h.2.trans hFc.symm).symm), if_pos h1, if_neg h2]
    · rw [if_neg (fun h => h1 h.1), if_neg h1]
  rw [hsum]
  have hFcD : Fc ⊆ D := Finset.filter_subset _ _
  by_cases h1 : ∀ i ∈ D, ¬ (B i = true ∧ Y i = true ∧ A i = true ∧ P i = true)
  · simp only [if_pos h1]
    rw [Finset.sum_ite_eq]
    have hfil : D.filter (fun f => B f = true ∧ Y f = true ∧ A f = true) = Fc := by
      rw [hFc]
      apply Finset.filter_congr
      intro i hi
      constructor
      · rintro ⟨hb, hy, ha⟩
        refine ⟨hb, hy, ha, ?_⟩
        cases hp : P i
        · rfl
        · exact absurd ⟨hb, hy, ha, hp⟩ (h1 i hi)
      · rintro ⟨hb, hy, ha, _⟩; exact ⟨hb, hy, ha⟩
    have hok : SideOK G t e r B Y A P ↔ ((Fc.card : ℕ∞) + 1 ≤ t r) := by
      unfold SideOK
      rw [← hD, hfil]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; exact ⟨fun f hf hc => h1 f hf ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩, h⟩
    by_cases h2 : (Fc.card : ℕ∞) + 1 ≤ t r
    · have hmem : Fc ∈ D.powerset.filter (fun F => (F.card : ℕ∞) + 1 ≤ t r) := by
        simp [hFcD, h2]
      rw [if_pos (hok.mpr h2), if_pos hmem]
    · have hmem : Fc ∉ D.powerset.filter (fun F => (F.card : ℕ∞) + 1 ≤ t r) := by
        simp [h2]
      have : ¬ SideOK G t e r B Y A P := fun h => h2 (hok.mp h)
      rw [if_neg this, if_neg hmem]
  · have : ¬ SideOK G t e r B Y A P := by
      intro h; apply h1; intro i hi hc
      exact h.1 i hi ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
    simp only [if_neg h1, if_neg this, Finset.sum_const_zero]


lemma edge_sum (F D : Finset E) (i : E) (x q s u : ℝ) :
    ∑ b : Bool, ∑ c : Bool, ∑ a : Bool, ∑ d : Bool,
      bern x b * bern q c * bern s a * bern u d * iota F D i b c a d =
    if i ∈ F then x * q * s * (1 - u) else if i ∈ D then 1 - x * q * s else 1 := by
  unfold iota
  by_cases hF : i ∈ F
  · simp only [hF, if_true]
    simp [Fintype.sum_bool, bern]
  · by_cases hD : i ∈ D
    · simp only [hF, hD, if_true, if_false]
      simp [Fintype.sum_bool, bern]; ring
    · simp only [hF, hD, if_false]
      simp [Fintype.sum_bool, bern]; ring

lemma prod_piece (F D : Finset E) (hF : F ⊆ D) (u v : E → ℝ) :
    ∏ i, (if i ∈ F then u i else if i ∈ D then v i else 1) =
      (∏ i ∈ F, u i) * ∏ i ∈ D \ F, v i := by
  have : ∀ i, (if i ∈ F then u i else if i ∈ D then v i else 1) =
      (if i ∈ F then u i else 1) * (if i ∈ D \ F then v i else 1) := by
    intro i
    by_cases h1 : i ∈ F
    · have : i ∉ D \ F := by simp [h1]
      simp [h1, this]
    · by_cases h2 : i ∈ D
      · have : i ∈ D \ F := by simp [h1, h2]
        simp [h1, h2, this]
      · have : i ∉ D \ F := by simp [h2]
        simp [h1, h2, this]
  simp_rw [this, Finset.prod_mul_distrib]
  rw [Finset.prod_ite_mem, Finset.prod_ite_mem, Finset.univ_inter, Finset.univ_inter]

lemma sum4_comm {S : Finset (Finset E)}
    (g : (E → Bool) → (E → Bool) → (E → Bool) → (E → Bool) → Finset E → ℝ) :
    (∑ B : E → Bool, ∑ Y : E → Bool, ∑ A : E → Bool, ∑ P : E → Bool, ∑ F ∈ S, g B Y A P F) =
      ∑ F ∈ S, ∑ B : E → Bool, ∑ Y : E → Bool, ∑ A : E → Bool, ∑ P : E → Bool, g B Y A P F := by
  calc _ = ∑ B : E → Bool, ∑ Y : E → Bool, ∑ A : E → Bool, ∑ F ∈ S, ∑ P : E → Bool,
        g B Y A P F := by
          refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun Y _ =>
            Finset.sum_congr rfl fun A _ => ?_
          exact Finset.sum_comm
    _ = ∑ B : E → Bool, ∑ Y : E → Bool, ∑ F ∈ S, ∑ A : E → Bool, ∑ P : E → Bool,
        g B Y A P F := by
          refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun Y _ => ?_
          exact Finset.sum_comm
    _ = ∑ B : E → Bool, ∑ F ∈ S, ∑ Y : E → Bool, ∑ A : E → Bool, ∑ P : E → Bool,
        g B Y A P F := by
          refine Finset.sum_congr rfl fun B _ => ?_
          exact Finset.sum_comm
    _ = _ := Finset.sum_comm

open Classical in
/-- Closed form of the one-sided relaxed probability: a sum over the possible sets `F` of
failed probes at `r`, with `|F| + 1 ≤ t r`. -/
theorem sideProb_eq_sum_aux (G : EdmondsMatching65.Polyhedron.Graph V E) (p : E → ℝ) (t : V → ℕ∞)
    (y : E → ℝ) (aT : ℝ → ℝ) (e : E) (r : V) (x : ℝ) :
    sideProb G p t y aT e r x =
      ∑ F ∈ (otherIncident G e r).powerset.filter (fun F => (F.card : ℕ∞) + 1 ≤ t r),
        (∏ f ∈ F, x * y f * attProb aT p y f * (1 - p f)) *
          ∏ f ∈ otherIncident G e r \ F, (1 - x * y f * attProb aT p y f) := by
  unfold sideProb
  set D := otherIncident G e r
  set S := D.powerset.filter (fun F => (F.card : ℕ∞) + 1 ≤ t r)
  set a := attProb aT p y
  have h1 : ∀ B Y A P : E → Bool,
      coinWeight (fun _ => x) B * coinWeight y Y * coinWeight a A * coinWeight p P *
        (if SideOK G t e r B Y A P then (1:ℝ) else 0) =
      ∑ F ∈ S, ∏ i, (bern x (B i) * bern (y i) (Y i) * bern (a i) (A i) * bern (p i) (P i) *
        iota F D i (B i) (Y i) (A i) (P i)) := by
    intro B Y A P
    rw [sideOK_indicator, Finset.mul_sum]
    refine Finset.sum_congr rfl fun F _ => ?_
    simp only [coinWeight, ← Finset.prod_mul_distrib]
    rfl
  simp_rw [h1]
  rw [sum4_comm]
  refine Finset.sum_congr rfl fun F hF => ?_
  have hFD : F ⊆ D := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
  rw [sum4_prod (fun i b c a' d => bern x b * bern (y i) c * bern (a i) a' * bern (p i) d *
      iota F D i b c a' d)]
  simp_rw [edge_sum]
  rw [prod_piece F D hFD]

end OfflineStochMatch.Attenuation.SideFormulaAux

open OfflineStochMatch.Attenuation in
theorem solution {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdmondsMatching65.Polyhedron.Graph V E) (p : E → ℝ) (t : V → ℕ∞)
    (y : E → ℝ) (aT : ℝ → ℝ) (e : E) (r : V) (x : ℝ) :
    sideProb G p t y aT e r x =
      ∑ F ∈ (otherIncident G e r).powerset.filter (fun F => (F.card : ℕ∞) + 1 ≤ t r),
        (∏ f ∈ F, x * y f * attProb aT p y f * (1 - p f)) *
          ∏ f ∈ otherIncident G e r \ F, (1 - x * y f * attProb aT p y f) :=
  OfflineStochMatch.Attenuation.SideFormulaAux.sideProb_eq_sum_aux G p t y aT e r x
