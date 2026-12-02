-- Prove2me | solution 1 for CombOpt.Circulation.corollary_3_16
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-01T15:34:12.770279+00:00
-- url     : https://prove2.me/submissions/90accae6-a449-4dce-ae1d-f0864795736a

import Mathlib
import Definitions.hex_d0.hex_03.Def_CombOpt_Circulation_IsSolution38
import Definitions.hex_0b.hex_24.Def_CombOpt_Circulation_delta
import Definitions.hex_f3.hex_da.Def_CombOpt_Circulation_IsIntegralVector

open Finset CombOpt.Circulation
namespace GaleConstruction
noncomputable section
variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Trim a nonnegative vector to any smaller prescribed total, without division. -/
private theorem trim {I : Type*} [DecidableEq I] (S : Finset I) (a : I → K) (ha : ∀ i, 0 ≤ a i)
    (t : K) (ht : 0 ≤ t) (hs : t ≤ ∑ i ∈ S, a i) :
    ∃ b : I → K, (∀ i, 0 ≤ b i ∧ b i ≤ a i) ∧ ∑ i ∈ S, b i = t := by
  induction S using Finset.induction_on generalizing t with
  | empty => exact ⟨0, fun i => ⟨le_rfl, ha i⟩, by simpa using le_antisymm (by simpa using hs) ht |>.symm⟩
  | @insert k S hk ih =>
    rw [sum_insert hk] at hs
    let d := min t (a k)
    have hd : 0 ≤ d := le_min ht (ha k)
    have h₁ : 0 ≤ t - d := sub_nonneg.mpr (min_le_left ..)
    have h₂ : t - d ≤ ∑ i ∈ S, a i := by
      dsimp [d]; rcases le_total t (a k) with h|h
      · rw [min_eq_left h, sub_self]; exact sum_nonneg fun i _ => ha i
      · rw [min_eq_right h]; linarith
    obtain ⟨b, hb, he⟩ := ih (t-d) h₁ h₂
    refine ⟨Function.update b k d, fun i => ?_, ?_⟩
    · by_cases hi : i = k
      · subst i; rw [Function.update_self]; exact ⟨hd, min_le_right ..⟩
      · simpa [hi] using hb i
    · rw [sum_insert hk, Function.update_self, sum_congr rfl (g := b) (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi hk) ..), he]; ring

/-- Fractional Hall allocation: fill one row against a submodular slack function.
Increasing a site by its minimum remaining slack makes a cut containing it tight. -/
private theorem fill {I : Type*} [Fintype I] [DecidableEq I] (f : Finset I → K)
    (h0 : f ∅ = 0) (hn : ∀ S, 0 ≤ f S)
    (hsub : ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B) (T : Finset I) :
    ∃ a : I → K, (∀ i, 0 ≤ a i) ∧ (∀ i ∉ T, a i = 0) ∧
      (∀ S, ∑ i ∈ S, a i ≤ f S) ∧ ∃ B, T ⊆ B ∧ ∑ i ∈ B, a i = f B := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simpa using hn, ∅, by simp, by simpa using h0.symm⟩
  | @insert k T hk ih =>
    obtain ⟨a, ha, supp, feas, B, hTB, eqB⟩ := ih
    let slack (S : Finset I) := f S - ∑ i ∈ S, a i
    let sets := (univ : Finset (Finset I)).filter (k ∈ ·)
    have hmem (S : Finset I) : S ∈ sets ↔ k ∈ S := by simp [sets]
    obtain ⟨C, hC, hmin⟩ := exists_min_image sets slack ⟨{k}, (hmem _).2 (by simp)⟩
    have hδ : 0 ≤ slack C := sub_nonneg.mpr (feas C)
    let b (i : I) := a i + if k = i then slack C else 0
    have mass (S : Finset I) : ∑ i ∈ S, b i = (∑ i ∈ S, a i) + if k ∈ S then slack C else 0 := by
      simp [b, sum_add_distrib]
    have hb (S : Finset I) : ∑ i ∈ S, b i ≤ f S := by
      rw [mass]; split_ifs with h
      · have := hmin S ((hmem S).2 h); dsimp [slack] at this ⊢; linarith
      · simpa using feas S
    refine ⟨b, fun i => add_nonneg (ha i) (by split_ifs <;> positivity), ?_, hb, B ∪ C, ?_, ?_⟩
    · intro i hi; simp only [mem_insert, not_or] at hi
      simp [b, supp i hi.2, Ne.symm hi.1]
    · exact insert_subset ((mem_union_right B) ((hmem C).1 hC)) (hTB.trans subset_union_left)
    · have tightB : ∑ i ∈ B, b i = f B := by
        apply le_antisymm (hb B); rw [mass, eqB]; split_ifs <;> linarith
      have tightC : ∑ i ∈ C, b i = f C := by rw [mass, if_pos ((hmem C).1 hC)]; simp [slack]
      have sums : (∑ i ∈ B ∪ C, b i) + (∑ i ∈ B ∩ C, b i) = _ := sum_union_inter (s₁ := B) (s₂ := C) (f := b)
      exact le_antisymm (hb _) (by linarith [hsub B C, hb (B ∩ C)])

private def demand {I : Type*} [DecidableEq I] {J : Type*} [DecidableEq J] (scope : J → Finset I) (ts : Finset J) (c : J → K) (S : Finset I) : K :=
  ∑ T ∈ ts, if scope T ⊆ S then c T else 0

private theorem demand_super {I : Type*} [DecidableEq I] {J : Type*} [DecidableEq J] (scope : J → Finset I) (ts : Finset J) (c : J → K)
    (hc : ∀ T ∈ ts, 0 ≤ c T) (A B : Finset I) :
    demand scope ts c A + demand scope ts c B ≤ demand scope ts c (A ∪ B) + demand scope ts c (A ∩ B) := by
  unfold demand; rw [← sum_add_distrib, ← sum_add_distrib]; apply sum_le_sum
  intro T hT
  have hu₁ (h : scope T ⊆ A) : scope T ⊆ A ∪ B := h.trans subset_union_left
  have hu₂ (h : scope T ⊆ B) : scope T ⊆ A ∪ B := h.trans subset_union_right
  by_cases h₁ : scope T ⊆ A <;> by_cases h₂ : scope T ⊆ B <;> simp [subset_inter_iff, *]
  split_ifs <;> linarith [hc T hT]

private theorem allocate {I : Type*} [Fintype I] [DecidableEq I] {J : Type*} [DecidableEq J] (scope : J → Finset I) (ts : Finset J) (c : J → K)
    (hc : ∀ T ∈ ts, 0 ≤ c T) (y : I → K)
    (cuts : ∀ S, demand scope ts c S ≤ ∑ i ∈ S, y i) :
    ∃ alloc : J → I → K,
      (∀ T ∈ ts, ∀ i, 0 ≤ alloc T i) ∧ (∀ T ∈ ts, ∀ i, i ∉ scope T → alloc T i = 0) ∧
      (∀ T ∈ ts, ∑ i, alloc T i = c T) ∧ (∀ i, ∑ T ∈ ts, alloc T i ≤ y i) := by
  classical
  induction ts using Finset.induction_on generalizing y with
  | empty =>
    refine ⟨0, by simp, by simp, by simp, fun i => ?_⟩
    simpa [demand] using cuts {i}
  | @insert T ts hT ih =>
    have hc' (U) (hU : U ∈ ts) := hc U (mem_insert_of_mem hU)
    have ht := hc T (mem_insert_self ..)
    let f (S : Finset I) := (∑ i ∈ S, y i) - demand scope ts c S
    have hcut (S : Finset I) : (if scope T ⊆ S then c T else 0) ≤ f S := by
      have := cuts S; simp only [demand, sum_insert hT] at this; dsimp [f, demand]; linarith
    have hf (S) : 0 ≤ f S := le_trans (by split_ifs <;> linarith : 0 ≤ if scope T ⊆ S then c T else 0) (hcut S)
    have hzero : f ∅ = 0 := by
      apply le_antisymm _ (hf _)
      simp only [f, sum_empty, zero_sub, neg_nonpos, demand]
      exact sum_nonneg fun U hu => by split_ifs <;> linarith [hc' U hu]
    have sub (A B) : f (A ∪ B) + f (A ∩ B) ≤ f A + f B := by
      dsimp [f]; linarith [demand_super scope ts c hc' A B, sum_union_inter (s₁ := A) (s₂ := B) (f := y)]
    obtain ⟨a, ha, supp, feas, B, hTB, tight⟩ := fill f hzero hf sub (scope T)
    have htotal : ∑ i, a i = f B := by
      rw [← tight]; exact (sum_subset (subset_univ B) fun i _ hi => supp i (fun h => hi (hTB h))).symm
    have hcB : c T ≤ f B := by simpa [hTB] using hcut B
    obtain ⟨b, hbnd, bsum⟩ := trim (univ : Finset I) a ha (c T) ht (htotal.symm ▸ hcB)
    have hb (i : I) := (hbnd i).1
    have hba (i : I) := (hbnd i).2
    have remcut (S) : demand scope ts c S ≤ ∑ i ∈ S, (y i - b i) := by
      rw [sum_sub_distrib]
      have := (sum_le_sum (s := S) (fun i _ => hba i)).trans (feas S)
      dsimp [f] at this; linarith
    obtain ⟨alloc, hpos, hsupp, hsum, hcol⟩ := ih hc' _ remcut
    let res (U : J) (i : I) := if U = T then b i else alloc U i
    refine ⟨res, ?_, ?_, ?_, ?_⟩
    · intro U hU i; rcases mem_insert.mp hU with rfl | h
      · simpa [res] using hb i
      · simpa [res, ne_of_mem_of_not_mem h hT] using hpos U h i
    · intro U hU i hi; rcases mem_insert.mp hU with rfl | h
      · simp only [res, if_true]; exact le_antisymm ((hba i).trans_eq (supp i hi)) (hb i)
      · simpa [res, ne_of_mem_of_not_mem h hT] using hsupp U h i hi
    · intro U hU; rcases mem_insert.mp hU with rfl | h
      · simpa [res] using bsum
      · simpa [res, ne_of_mem_of_not_mem h hT] using hsum U h
    · intro i; rw [sum_insert hT]; have h : ∑ U ∈ ts, res U i = ∑ U ∈ ts, alloc U i :=
                                sum_congr rfl fun U hU => by simp [res, ne_of_mem_of_not_mem hU hT]
      rw [h]; simp only [res, if_true]; linarith [hcol i]

end
end GaleConstruction

namespace GaleConstruction
open Finset CombOpt.Circulation
variable {K V E : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype V] [Fintype E] [DecidableEq V]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype V] in
private theorem sumEnd (p : E → V) (w : E → K) (S : Finset V) :
    (∑ v ∈ S, ∑ e, if p e = v then w e else 0) = ∑ e, if p e ∈ S then w e else 0 := by
  rw [sum_comm]; simp

private theorem construct (G : MultiDigraph V E) (u : E → K) (hu : ∀ e, 0 ≤ u e)
    (b : V → K) (h0 : ∑ v, b v = 0)
    (cuts : ∀ S : Finset V, ∑ v ∈ S, b v ≤ ∑ e ∈ delta G Sᶜ, u e) :
    ∃ x : E → K, (∀ v, (∑ e, if G.head e = v then x e else 0) -
      (∑ e, if G.tail e = v then x e else 0) = b v) ∧ ∀ e, 0 ≤ x e ∧ x e ≤ u e := by
  classical
  let scope (e : E) : Finset V := {G.head e, G.tail e}
  let y (v : V) := (∑ e, if G.head e = v then u e else 0) - b v
  have hc (S : Finset V) : demand scope univ u S ≤ ∑ v ∈ S, y v := by
    simp only [y, sum_sub_distrib, sumEnd, demand]
    have splitSum : (∑ e, if scope e ⊆ S then u e else 0) + (∑ e ∈ delta G Sᶜ, u e) =
        ∑ e, if G.head e ∈ S then u e else 0 := by
      unfold delta; rw [sum_filter, ← sum_add_distrib]; apply sum_congr rfl; intro e _
      by_cases hh : G.head e ∈ S <;> by_cases ht : G.tail e ∈ S <;> simp [scope, insert_subset_iff, hh, ht]
    linarith [cuts S]
  obtain ⟨a, hn, hoff, hr, hcol⟩ := allocate scope univ u (fun e _ => hu e) y hc
  have row (e) : ∑ v, a e v = u e := hr e (mem_univ _)
  have col (v) : ∑ e, a e v = y v := by
    apply le_antisymm (hcol v); by_contra! h
    have H := sum_lt_sum (s := (univ : Finset V)) (f := fun v => ∑ e, a e v) (g := y)
      (fun i _ => hcol i) ⟨v, mem_univ _, h⟩
    rw [sum_comm] at H
    simp only [row, y, sum_sub_distrib, sumEnd, mem_univ, if_true, h0, sub_zero] at H
    exact lt_irrefl _ H
  let x (e : E) := a e (G.tail e)
  have ends (e) : ∑ v ∈ scope e, a e v = u e := by
    rw [← row]; exact sum_subset (subset_univ _) fun i _ hi => hoff e (mem_univ _) i hi
  have expr (e v) : a e v = (if G.head e = v then u e else 0) -
      (if G.head e = v then x e else 0) + (if G.tail e = v then x e else 0) := by
    have he := ends e
    by_cases eq : G.head e = G.tail e
    · simp [scope, eq] at he
      by_cases h : G.tail e = v
      · subst v; simp [eq, he]
      · have hz := hoff e (mem_univ _) v (by simp [scope, eq, Ne.symm h]); simp [eq, h, hz]
    · simp [scope, eq] at he
      by_cases h : G.head e = v <;> by_cases t : G.tail e = v
      · exact (eq (h.trans t.symm)).elim
      · subst v; simp [t,x]; linarith
      · subst v; simp [eq,x]
      · have hz := hoff e (mem_univ _) v (by simp [scope, Ne.symm h, Ne.symm t]); simp [h,t,hz]
  refine ⟨x, ?_, fun e => ⟨hn e (mem_univ _) _, ?_⟩⟩
  · intro v; have h := col v; simp only [expr, sum_add_distrib, sum_sub_distrib, y] at h; linarith
  · rw [← row]; exact single_le_sum (f := a e) (fun i _ => hn e (mem_univ _) i) (mem_univ (G.tail e))

private theorem suff (G : MultiDigraph V E) (u : E → ℝ) (hu : ∀ e, 0 ≤ u e) (b : V → ℝ)
    (hcond : (∑ v, b v = 0) ∧ ∀ A : Finset V, ∑ v ∈ A, b v ≤ ∑ e ∈ delta G Aᶜ, u e) :
    (∃ x, IsSolution38 G u b x) ∧ (IsIntegralVector b → IsIntegralVector u → ∃ x, IsIntegralVector x ∧ IsSolution38 G u b x) := by
  classical
  constructor
  · obtain ⟨x,h,hx⟩ := construct G u hu b hcond.1 hcond.2
    exact ⟨x, fun v => by simpa [excess,sum_filter] using h v, hx⟩
  · intro hb hi
    choose bz hB using hb; choose uz hU using hi
    simp only [hB,hU] at hcond hu
    obtain ⟨x,h,hx⟩ := construct G uz (fun e => by exact_mod_cast hu e) bz
      (by exact_mod_cast hcond.1) (fun S => by exact_mod_cast hcond.2 S)
    refine ⟨fun e => (x e : ℝ), fun e => ⟨x e,rfl⟩, fun v => ?_, fun e => ?_⟩
    · rw [hB]; simp only [excess,sum_filter]; exact_mod_cast h v
    · rw [hU]; dsimp only; constructor <;> [exact_mod_cast (hx e).1; exact_mod_cast (hx e).2]

end GaleConstruction
open GaleConstruction

namespace GaleConstruction
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

private theorem necessary (G : MultiDigraph V E) (u x : E → ℝ) (b : V → ℝ)
    (h : IsSolution38 G u b x) : (∑ v, b v = 0) ∧
    ∀ S : Finset V, ∑ v ∈ S, b v ≤ ∑ e ∈ delta G Sᶜ, u e := by
  classical
  have mass (S : Finset V) : ∑ v ∈ S, b v = ∑ e,
      ((if G.head e ∈ S then x e else 0) - (if G.tail e ∈ S then x e else 0)) := by
    simp only [← h.1, excess, sum_filter, sum_sub_distrib, sumEnd]
  refine ⟨by rw [mass]; simp, fun S => ?_⟩
  rw [mass, delta, sum_filter]; apply sum_le_sum; intro e _
  by_cases hh : G.head e ∈ S <;> by_cases ht : G.tail e ∈ S <;> simp [hh,ht,(h.2 e).1,(h.2 e).2]

end GaleConstruction

namespace GaleConstruction
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
private theorem unbounded (G : MultiDigraph V E) (b : V → ℝ) :
    ((∃ x : E → ℝ, (∀ v, excess G x v = b v) ∧ ∀ e, 0 ≤ x e) ↔
      ∑ v, b v = 0 ∧ ∀ A : Finset V, delta G Aᶜ = ∅ → ∑ v ∈ A, b v ≤ 0) ∧
    (IsIntegralVector b → ((∃ x : E → ℝ, IsIntegralVector x ∧ (∀ v, excess G x v = b v) ∧ ∀ e, 0 ≤ x e) ↔
      ∑ v, b v = 0 ∧ ∀ A : Finset V, delta G Aᶜ = ∅ → ∑ v ∈ A, b v ≤ 0)) := by
  classical
  let B : ℤ := ⌈∑ v, |b v|⌉
  have hB : ∑ v, |b v| ≤ (B : ℝ) := Int.le_ceil _
  have hpos : 0 ≤ (B : ℝ) := le_trans (sum_nonneg fun i _ => abs_nonneg (b i)) hB
  have upper (A : Finset V) : ∑ v ∈ A, b v ≤ (B : ℝ) := calc
    _ ≤ ∑ v ∈ A, |b v| := sum_le_sum fun i _ => le_abs_self _
    _ ≤ ∑ v, |b v| := sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun i _ _ => abs_nonneg _)
    _ ≤ _ := hB
  have toCut (h : ∀ A : Finset V, delta G Aᶜ = ∅ → ∑ v ∈ A, b v ≤ 0) (A : Finset V) :
      ∑ v ∈ A, b v ≤ ∑ _e ∈ delta G Aᶜ, (B : ℝ) := by
    rcases (delta G Aᶜ).eq_empty_or_nonempty with he | ⟨e, he⟩
    · simpa [he] using h A he
    · exact (upper A).trans (single_le_sum (f := fun _ => (B : ℝ)) (fun _ _ => hpos) he)
  have nec (x : E → ℝ) (eqs : ∀ v, excess G x v = b v) (hx : ∀ e, 0 ≤ x e) :=
    necessary G x x b ⟨eqs,fun e => ⟨hx e,le_rfl⟩⟩
  have forward (x : E → ℝ) (eqs : ∀ v, excess G x v = b v) (hx : ∀ e, 0 ≤ x e) :
      ∑ v, b v = 0 ∧ ∀ A : Finset V, delta G Aᶜ = ∅ → ∑ v ∈ A, b v ≤ 0 := by
    obtain ⟨hz, hc⟩ := nec x eqs hx; exact ⟨hz,fun A he => by simpa [he] using hc A⟩
  constructor
  · refine ⟨fun ⟨x,eqs,hx⟩ => forward x eqs hx, fun ⟨hz,h⟩ => ?_⟩
    obtain ⟨x, eqs, hx⟩ := (suff G (fun _ => (B : ℝ)) (fun _ => hpos) b ⟨hz,toCut h⟩).1
    exact ⟨x,eqs,fun e => (hx e).1⟩
  · intro hi; refine ⟨fun ⟨x,_,eqs,hx⟩ => forward x eqs hx, fun ⟨hz,h⟩ => ?_⟩
    obtain ⟨x,hi',eqs,hx⟩ := (suff G (fun _ => (B : ℝ)) (fun _ => hpos) b ⟨hz,toCut h⟩).2 hi (fun _ => ⟨B,rfl⟩)
    exact ⟨x,hi',eqs,fun e => (hx e).1⟩
end GaleConstruction

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

theorem solution (G : MultiDigraph V E) (b : V → ℝ) :
    ((∃ x : E → ℝ, (∀ v, excess G x v = b v) ∧ ∀ e, 0 ≤ x e) ↔
        ∑ v, b v = 0 ∧ ∀ A : Finset V, delta G Aᶜ = ∅ → ∑ v ∈ A, b v ≤ 0) ∧
      (IsIntegralVector b →
        ((∃ x : E → ℝ, IsIntegralVector x ∧ (∀ v, excess G x v = b v) ∧ ∀ e, 0 ≤ x e) ↔
          ∑ v, b v = 0 ∧ ∀ A : Finset V, delta G Aᶜ = ∅ → ∑ v ∈ A, b v ≤ 0)) := by
  exact unbounded G b
