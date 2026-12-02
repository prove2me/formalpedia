-- Prove2me | solution 1 for CompetitiveChores.IndivisibleRounding.theorem_34
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-01T17:24:33.955514+00:00
-- url     : https://prove2.me/submissions/0723262c-12fc-4cfc-8902-e6a7b4edb0ec

import Definitions.hex_21.hex_33.Def_CompetitiveChores_IndivisibleRounding_Indivisible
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

namespace DaySlice
open CombOpt.Circulation Finset GaleConstruction
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

private theorem roundCirculation (G : MultiDigraph V E) (L U : E → ℕ) (w : E → ℝ)
    (hw : ∀ e, (L e : ℝ) ≤ w e ∧ w e ≤ U e) (balance : ∀ v, excess G w v = 0) :
    ∃ z : E → ℕ, (∀ e, L e ≤ z e ∧ z e ≤ U e) ∧ ∀ v, excess G (fun e => (z e : ℝ)) v = 0 := by
  classical
  let l (e : E) : ℝ := L e
  let u (e : E) : ℝ := (U e : ℝ) - l e
  let b (v : V) := -excess G l v
  have shift (f : E → ℝ) (v : V) : excess G (fun e => f e - l e) v = excess G f v - excess G l v := by
    simp only [excess, sum_sub_distrib]; ring
  have f : IsSolution38 G u b (fun e => w e - l e) := by
    constructor
    · intro v; rw [shift,balance]; simp [b]
    · intro e; dsimp [l,u]; constructor <;> linarith [(hw e).1,(hw e).2]
  have hu (e : E) : 0 ≤ u e := by dsimp [u,l]; linarith [(hw e).1,(hw e).2]
  have hIu : IsIntegralVector u := by intro e; exact ⟨(U e : ℤ) - L e, by simp [u,l]⟩
  have hIb : IsIntegralVector b := by
    intro v
    refine ⟨-((∑ e ∈ univ.filter (fun e => G.head e = v), (L e : ℤ)) - ∑ e ∈ univ.filter (fun e => G.tail e = v), (L e : ℤ)), ?_⟩
    simp [b, excess, l]
  obtain ⟨x,hi,hx⟩ := (suff G u hu b (necessary G u _ b f)).2 hIb hIu
  choose k hk using hi
  let z (e : E) : ℕ := (k e).toNat + L e
  have castZ (e) : (z e : ℝ) = x e + l e := by
    have pos := (hx.2 e).1; rw [hk] at pos
    have pos' : 0 ≤ k e := by exact_mod_cast pos
    simp only [z, Nat.cast_add,l,hk]; congr 1; exact_mod_cast Int.toNat_of_nonneg pos'
  refine ⟨z, fun e => ?_, fun v => ?_⟩
  · have h₁ : (L e : ℝ) ≤ z e := by rw [castZ]; dsimp [l]; linarith [(hx.2 e).1]
    have h₂ : (z e : ℝ) ≤ U e := by rw [castZ]; have := (hx.2 e).2; dsimp [u] at this; linarith
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  · have he := shift (fun e => (z e : ℝ)) v
    simp only [castZ, add_sub_cancel_right] at he
    have h := hx.1 v; dsimp [b] at h; simp only [castZ]; linarith

end DaySlice

open Finset CombOpt.Circulation DaySlice CompetitiveChores.RichFamily CompetitiveChores.IndivisibleRounding

namespace PrefixFlow
variable {m n : ℕ}
private def pref (a : Fin m → ℝ) (k : Fin (m+1)) : ℝ := ∑ j, if j.val < k.val then a j else 0
private theorem pref_step (a : Fin m → ℝ) (j : Fin m) : pref a j.succ = pref a j.castSucc + a j := by
  unfold pref
  calc
    _ = ∑ k : Fin m, ((if k.val < j.val then a k else 0) + if k = j then a k else 0) := by
      apply sum_congr rfl; intro k _; simp only [Fin.val_succ]; by_cases h : k = j
      · subst k; simp
      · have hn := Fin.val_ne_of_ne h; split_ifs <;> simp_all <;> omega
    _ = _ := by simp [sum_add_distrib]
private theorem pref_last (a : Fin m → ℝ) : pref a (Fin.last m) = ∑ j, a j := by simp [pref]
private theorem pref_zero (a : Fin m → ℝ) : pref a 0 = 0 := by simp [pref]

private abbrev N (n m : ℕ) := Option (Fin m ⊕ (Fin n × Fin (m+1)))
private abbrev E (n m : ℕ) := Fin m ⊕ ((Fin n × Fin m) ⊕ ((Fin n × Fin m) ⊕ Fin n))
private def layers (n m : ℕ) : MultiDigraph (N n m) (E n m) where
  tail := Sum.elim (fun _ => none) (Sum.elim (fun ij => some (.inl ij.2)) (Sum.elim
    (fun ij => some (.inr (ij.1,ij.2.castSucc))) (fun i => some (.inr (i,Fin.last m)))))
  head := Sum.elim (fun j => some (.inl j)) (Sum.elim (fun ij => some (.inr (ij.1,ij.2.castSucc)))
    (Sum.elim (fun ij => some (.inr (ij.1,ij.2.succ))) (fun _ => none)))
private def pack {α : Type} (start : Fin m → α) (pick carry : Fin n → Fin m → α) (finish : Fin n → α) : E n m → α :=
  Sum.elim start (Sum.elim (Function.uncurry pick) (Sum.elim (Function.uncurry carry) finish))
private def flux (a : Fin n → Fin m → ℝ) : E n m → ℝ := pack (fun j => ∑ i, a i j) a
  (fun i j => pref (a i) j.succ) (fun i => ∑ j, a i j)

private theorem probe {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] (G : MultiDigraph V A) (f : A → ℝ) :
    (∀ v, excess G f v = 0) ↔ ∀ g : V → ℝ, (∑ e, f e * g (G.head e)) = ∑ e, f e * g (G.tail e) := by
  classical
  have ends (p : A → V) (g : V → ℝ) : (∑ v, (∑ e ∈ univ.filter (p · = v), f e) * g v) = ∑ e, f e * g (p e) := by
    simp only [sum_filter,sum_mul,ite_mul,zero_mul]; rw [sum_comm]; simp
  constructor
  · intro h g; rw [← ends G.head,← ends G.tail]; apply sum_congr rfl; intro v _
    exact congrArg (· * g v) (sub_eq_zero.mp (h v))
  · intro h v; have := h (fun k => if k = v then 1 else 0); simpa [excess,sum_filter,mul_ite,sub_eq_zero] using this

/-- At each prefix position, incoming carry plus the newly assigned amount equals outgoing carry. -/
private theorem balanced (a : Fin n → Fin m → ℝ) (v) : excess (layers n m) (flux a) v = 0 := by
  apply ((probe ..).2 ?_ v); intro g
  let node i k := g (some (Sum.inr (i,k)))
  have row (i : Fin n) : (∑ j : Fin m, a i j * node i j.castSucc) + (∑ j : Fin m, pref (a i) j.succ * node i j.succ) =
      (∑ j : Fin m, pref (a i) j.succ * node i j.castSucc) + (∑ j, a i j) * node i (Fin.last m) := by
    let H (k : Fin (m+1)) := pref (a i) k * node i k
    have h := Fin.sum_univ_succ H; have h' := Fin.sum_univ_castSucc H
    simp only [H,pref_zero,pref_last,zero_mul,zero_add] at h h'
    simp_rw [show ∀ j : Fin m, pref (a i) j.succ * node i j.castSucc = pref (a i) j.castSucc * node i j.castSucc + a i j * node i j.castSucc by intro j; rw [pref_step,add_mul]]
    rw [sum_add_distrib]; linarith
  have rows := sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun i _ => row i)
  simp only [sum_add_distrib] at rows
  have jobs : (∑ j, (∑ i, a i j) * g (some (.inl j))) = ∑ i, ∑ j, a i j * g (some (.inl j)) := by simp_rw [sum_mul]; rw [sum_comm]
  have hub : (∑ i, (∑ j, a i j) * g none) = ∑ j, (∑ i, a i j) * g none := by simp_rw [← sum_mul]; rw [sum_comm]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,flux,pack,layers,Sum.elim_inl,Sum.elim_inr,Function.uncurry_apply_pair]
  dsimp [node] at rows; linarith

end PrefixFlow


namespace PrefixFlow
variable {n m : ℕ}
private theorem readFlow (f : E n m → ℝ) (hf : ∀ v, excess (layers n m) f v = 0) :
    (∀ j, f (.inl j) = ∑ i, f (.inr (.inl (i,j)))) ∧
    (∀ i (j : Fin m), f (.inr (.inr (.inl (i,j)))) = pref (fun k => f (.inr (.inl (i,k)))) j.succ) := by
  classical
  have test := (probe _ _).1 hf
  constructor
  · intro j; let g (o : N n m) : ℝ := if o = some (.inl j) then 1 else 0
    have := test g
    simpa [Fintype.sum_sum_type,Fintype.sum_prod_type,g,layers,mul_ite] using this
  · intro i j
    let g (o : N n m) : ℝ := o.elim 0 (Sum.elim (fun _ => 0) (fun x => if x.1 = i ∧ x.2.val ≤ j.val then 1 else 0))
    have obs := test g
    let x (l : Fin n) (k : Fin m) := f (.inr (.inl (l,k)))
    let c (l : Fin n) (k : Fin m) := f (.inr (.inr (.inl (l,k))))
    have sums (w : Fin n → Fin m → ℝ) (P : Fin m → Prop) [DecidablePred P] :
        (∑ l, ∑ k, w l k * (if l=i ∧ P k then 1 else 0)) = ∑ k, if P k then w i k else 0 := by
      rw [sum_comm]; apply sum_congr rfl; intro k _; by_cases h : P k <;> simp [h,mul_ite]
    have hm : ¬ m ≤ j.val := Nat.not_le.mpr j.isLt
    simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,g,layers,Sum.elim_inl,Sum.elim_inr,Option.elim_some,Option.elim_none,Fin.val_last,hm,and_false,if_false,mul_zero,sum_const_zero,Fin.val_succ,Fin.val_castSucc,zero_add,add_zero] at obs
    change (∑ l, ∑ k : Fin m, x l k * (if l=i ∧ k.val ≤ j.val then 1 else 0)) + (∑ l, ∑ k : Fin m, c l k * (if l=i ∧ k.val+1 ≤ j.val then 1 else 0)) = (∑ l, ∑ k : Fin m, c l k * (if l=i ∧ k.val ≤ j.val then 1 else 0)) at obs
    rw [sums,sums,sums] at obs
    change c i j = pref (x i) j.succ
    have eq1 : (∑ k : Fin m, if k.val ≤ j.val then x i k else 0) = pref (x i) j.succ := by simp [pref]
    have eq2 : (∑ k : Fin m, if k.val+1 ≤ j.val then c i k else 0) = pref (c i) j.castSucc := rfl
    have eq3 : (∑ k : Fin m, if k.val ≤ j.val then c i k else 0) = pref (c i) j.succ := by simp [pref]
    rw [eq1,eq2,eq3,pref_step (c i)] at obs; linarith

/-- Single-owner assignment with prefix count error strictly less than one. -/
private theorem roundPrefix (a : Fin n → Fin m → ℝ) (hn : ∀ i j, 0 ≤ a i j) (col : ∀ j, ∑ i, a i j = 1) :
    ∃ owner : Fin m → Fin n, (∀ j, 0 < a (owner j) j) ∧ ∀ i (j : Fin m),
      let count := pref (fun k => if owner k = i then 1 else 0) j.succ
      pref (a i) j.succ - 1 < count ∧ count < pref (a i) j.succ + 1 := by
  classical
  let f := flux a
  have nn (e) : 0 ≤ f e := by
    rcases e with j | (⟨i,j⟩ | (⟨i,j⟩ | i)) <;> dsimp only [f,flux,pack,Sum.elim_inl,Sum.elim_inr,Function.uncurry_apply_pair,pref]
    · exact sum_nonneg fun l _ => hn l j
    · exact hn i j
    · exact sum_nonneg fun k _ => by split_ifs; exact hn i k; rfl
    · exact sum_nonneg fun k _ => hn i k
  obtain ⟨z,bounds,balance⟩ := roundCirculation (layers n m) (fun e => ⌊f e⌋₊) (fun e => ⌈f e⌉₊) f
    (fun e => ⟨Nat.floor_le (nn e), Nat.le_ceil _⟩) (balanced a)
  obtain ⟨jobs,carries⟩ := readFlow _ balance
  have one (j) : z (.inl j) = 1 := by
    have h := bounds (.inl j); change ⌊∑ i, a i j⌋₊ ≤ _ ∧ _ ≤ ⌈∑ i, a i j⌉₊ at h; simpa [col] using le_antisymm h.2 (by simpa [col] using h.1)
  let x (i : Fin n) (j : Fin m) := z (.inr (.inl (i,j)))
  have units (j) : ∑ i, x i j = 1 := by have h := jobs j; rw [one] at h; exact_mod_cast h.symm
  have active (j) : ∃ i, x i j ≠ 0 := by by_contra! h; simpa [h] using units j
  choose owner ho using active
  have asIndicator (i j) : x i j = (if owner j = i then 1 else 0) := by
    have h := units j
    have eq := sum_erase_add (univ : Finset (Fin n)) (fun l => x l j) (mem_univ (owner j))
    have hp := ho j
    rw [h] at eq
    have rest : ∑ l ∈ univ.erase (owner j), x l j = 0 := by omega
    by_cases hi : owner j = i
    · rw [if_pos hi,← hi]; omega
    · rw [if_neg hi]; exact (sum_eq_zero_iff_of_nonneg (fun l _ => Nat.zero_le (x l j))).mp rest i (by simp [Ne.symm hi])
  have castX (i j) : (z (.inr (.inl (i,j))) : ℝ) = (if owner j = i then 1 else 0) := by change (x i j : ℝ) = _; rw [asIndicator]; split_ifs <;> norm_num
  refine ⟨owner,fun j => ?_,fun i j => ?_⟩
  · by_contra! h; have eq := le_antisymm h (hn _ _); have hU := (bounds (.inr (.inl (owner j,j)))).2
    change x (owner j) j ≤ ⌈a (owner j) j⌉₊ at hU; simp [eq,asIndicator] at hU
  · have h := bounds (.inr (.inr (.inl (i,j)))); let c := pref (a i) j.succ
    change ⌊c⌋₊ ≤ _ ∧ _ ≤ ⌈c⌉₊ at h
    have h₁ : c-1 < (z (.inr (.inr (.inl (i,j)))) : ℝ) := by
      have le : (⌊c⌋₊ : ℝ) ≤ z (.inr (.inr (.inl (i,j)))) := by exact_mod_cast h.1
      linarith [Nat.lt_floor_add_one c]
    have h₂ : (z (.inr (.inr (.inl (i,j)))) : ℝ) < c+1 := by
      have le : (z (.inr (.inr (.inl (i,j)))) : ℝ) ≤ ⌈c⌉₊ := by exact_mod_cast h.2
      have hh : 0 ≤ c := nn (.inr (.inr (.inl (i,j)))); linarith [Nat.ceil_lt_add_one hh]
    have hp := carries i j; simp only [castX] at hp; dsimp only; rw [← hp]; exact ⟨h₁,h₂⟩
end PrefixFlow



namespace PrefixFlow
variable {m : ℕ}
private def cost (q a : Fin m → ℝ) := ∑ j, q j * a j
private def plusOne (a : Fin m → ℝ) (r : Fin m) (k : Fin m) := a k + if k=r then 1 else 0
private theorem prefOne (a : Fin m → ℝ) (r j : Fin m) :
    pref (plusOne a r) j.succ = pref a j.succ + if r ≤ j then 1 else 0 := by
  unfold pref plusOne
  simp_rw [ite_add_zero]; rw [sum_add_distrib]; congr 1
  calc
    _ = ∑ k : Fin m, if k=r then (if r ≤ j then (1:ℝ) else 0) else 0 := by
      apply sum_congr rfl; intro k _; by_cases h : k=r
      · subst k; simp only [Fin.val_succ,Nat.lt_succ_iff,ite_true]; rfl
      · simp [h]
    _ = _ := by simp
private theorem costOne (q a : Fin m → ℝ) (r : Fin m) : cost q (plusOne a r) = cost q a + q r := by
  simp [cost,plusOne,mul_add,sum_add_distrib,mul_ite]

/-- Summation by parts: all the price drops are nonnegative in this order. -/
private theorem cost_mono (q : Fin m → ℝ) (hq : Antitone q) (hn : ∀ j, 0 ≤ q j)
    (a b : Fin m → ℝ) (h : ∀ j : Fin m, pref a j.succ ≤ pref b j.succ) : cost q a ≤ cost q b := by
  let Q : Fin (m+1) → ℝ := Fin.snoc q 0
  let d (j : Fin m) := q j - Q j.succ
  have hd (j) : 0 ≤ d j := by
    apply sub_nonneg.mpr; by_cases he : j.succ = Fin.last m
    · simpa [Q,he] using hn j
    · obtain ⟨k,hk⟩ := Fin.eq_castSucc_of_ne_last he
      rw [← hk]; simp only [Q,Fin.snoc_castSucc]
      apply hq; have := congrArg Fin.val hk; simp only [Fin.val_castSucc,Fin.val_succ] at this; change j.val ≤ k.val; omega
  have equation (x : Fin m → ℝ) : cost q x = ∑ j, d j * pref x j.succ := by
    let H (k : Fin (m+1)) := Q k * pref x k
    have h₁ := Fin.sum_univ_succ H; have h₂ := Fin.sum_univ_castSucc H
    have he : (∑ j : Fin m, Q j.succ * pref x j.succ) = ∑ j : Fin m, q j * pref x j.castSucc := by
      simpa [H,Q,pref_zero,Fin.snoc_last,Fin.snoc_castSucc] using h₁.symm.trans h₂
    simp only [d,sub_mul,sum_sub_distrib,he,cost]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro j _; rw [pref_step]; ring
  rw [equation a,equation b]; apply sum_le_sum; intro i _; exact mul_le_mul_of_nonneg_left (h i) (hd i)

private theorem expenses (q a : Fin m → ℝ) (hq : Antitone q) (pos : ∀ j, 0 < q j) (nn : ∀ j, 0 ≤ a j)
    (s : Finset (Fin m)) (j₀ : Fin m) (h₀ : ∀ j, j₀ ≤ j)
    (err : ∀ j : Fin m, let x := pref (fun k => if k ∈ s then 1 else 0) j.succ
      pref a j.succ - 1 < x ∧ x < pref a j.succ + 1) :
    let z := fun k => if k ∈ s then (1:ℝ) else 0
    cost q a ≤ cost q z + q j₀ ∧ (s.Nonempty → ∃ r ∈ s, cost q z ≤ cost q a + q r) ∧
    (s = ∅ → cost q a < q j₀) := by
  classical
  let z (k) : ℝ := if k ∈ s then 1 else 0
  have hq' (j) := (pos j).le
  have low : cost q a ≤ cost q (plusOne z j₀) := by
    apply cost_mono q hq hq'; intro j; rw [prefOne,if_pos (h₀ j)]; linarith [(err j).1]
  rw [costOne] at low
  refine ⟨low,?_,?_⟩
  · intro hs; obtain ⟨r,hr,first⟩ := exists_min_image s id hs
    refine ⟨r,hr,?_⟩; rw [← costOne q a r]; apply cost_mono q hq hq'; intro j; rw [prefOne]
    by_cases e : r ≤ j
    · rw [if_pos e]; exact (err j).2.le
    · rw [if_neg e,add_zero]
      have zero : pref z j.succ = 0 := by
        unfold pref; apply sum_eq_zero; intro l _; by_cases hl : l.val < j.succ.val
        · have off : l ∉ s := fun hh => e (le_trans (first l hh) (show l ≤ j from Nat.le_of_lt_succ hl))
          simp [z,off]
        · exact if_neg hl
      change pref z j.succ ≤ _; rw [zero]; exact sum_nonneg fun k _ => by split_ifs; exact nn k; rfl
  · intro empty
    let last : Fin m := ⟨m-1,by have := j₀.isLt; omega⟩
    have eq : last.succ = Fin.last m := Fin.ext (by dsimp [last]; have := j₀.isLt; omega)
    have tot := (err last).1; rw [eq,pref_last,pref_last] at tot; simp [empty] at tot
    calc cost q a ≤ ∑ j, q j₀ * a j := sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hq (h₀ j)) (nn j)
         _ = q j₀ * ∑ j, a j := (mul_sum ..).symm
         _ < q j₀ := by nlinarith [pos j₀]
end PrefixFlow


open Finset Set Filter CompetitiveChores.RichFamily CompetitiveChores.IndivisibleRounding
open scoped Topology Pointwise
namespace ChoreExistence
noncomputable section
variable {n m : ℕ}

private abbrev Mat (n m : ℕ) := Fin n → Fin m → ℝ
private abbrev Vec (n : ℕ) := Fin n → ℝ
private def burden (c z : Mat n m) : Vec n := fun i => ∑ j, c i j * z i j
private def prodW (β x : Vec n) : ℝ := ∏ i, x i ^ β i
private def pure (i : Fin n) : Mat n m := fun k _ => if k = i then 1 else 0
private theorem pure_ok (i : Fin n) : IsFeasible (pure i : Mat n m) := by
  constructor
  · intro k j; simp [pure]; split_ifs <;> norm_num
  · intro j; simp [pure]
private def boxTop (c : Mat n m) : Vec n := fun i => ∑ j, c i j
private theorem pure_cost (c : Mat n m) (i k : Fin n) : burden c (pure i) k = if k=i then boxTop c i else 0 := by
  by_cases h : k=i <;> simp [burden,pure,boxTop,h]

private def better (c : Mat n m) : Set (Vec n) := {x | ∃ z, IsFeasible z ∧ ∀ i, burden c z i < x i}
private def attainable (c : Mat n m) : Set (Vec n) := {x | ∃ z, IsFeasible z ∧ burden c z ≤ x}
private theorem open_better (c : Mat n m) : IsOpen (better c) := by
  have eq : better c = ⋃ z : {z : Mat n m // IsFeasible z}, ⋂ i, {x : Vec n | burden c z.val i < x i} := by
    ext x; simp only [better,Set.mem_ofPred_eq,mem_iUnion,mem_iInter,Subtype.exists,exists_prop]
  rw [eq]; apply isOpen_iUnion; intro z; exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
private theorem convex_better (c : Mat n m) : Convex ℝ (better c) := by
  intro x hx y hy r s hr hs hrs
  obtain ⟨z,hz,h₁⟩ := hx; obtain ⟨u,hu,h₂⟩ := hy
  let w i j := r*z i j + s*u i j
  have hw : IsFeasible w := by
    refine ⟨fun i j => add_nonneg (mul_nonneg hr (hz.1 i j)) (mul_nonneg hs (hu.1 i j)),fun j => ?_⟩
    simp [w,sum_add_distrib,← mul_sum,hz.2,hu.2,hrs]
  refine ⟨w,hw,fun i => ?_⟩
  have hw' : burden c w i = r * burden c z i + s * burden c u i := by
    simp only [burden,w,mul_add,sum_add_distrib,mul_sum]; congr 1 <;> apply sum_congr rfl <;> intros <;> ring
  rw [hw']; change _ < r*x i+s*y i
  rcases hr.eq_or_lt with e|e
  · subst r; simp_all
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (h₁ i) e) (mul_le_mul_of_nonneg_left (h₂ i).le hs)

private theorem compact_alloc : IsCompact {z : Mat n m | IsFeasible z} := by
  let K := Icc (0 : Mat n m) 1
  have eq : {z : Mat n m | IsFeasible z} = K ∩ ⋂ j, {z : Mat n m | ∑ i, z i j = 1} := by
    ext z; simp only [mem_inter_iff,mem_iInter,Set.mem_ofPred_eq,K,Set.mem_Icc]; constructor
    · intro h; exact ⟨⟨h.1,fun i j => (single_le_sum (fun k _ => h.1 k j) (mem_univ i)).trans_eq (h.2 j)⟩,h.2⟩
    · rintro ⟨h,h'⟩; exact ⟨h.1,h'⟩
  rw [eq]; exact isCompact_Icc.inter_right (isClosed_iInter fun j => isClosed_eq (by fun_prop) continuous_const)
private theorem closed_attainable (c : Mat n m) : IsClosed (attainable c) := by
  have eq : attainable c = (burden c '' {z : Mat n m | IsFeasible z}) + Ici (0 : Vec n) := by
    ext x; constructor
    · rintro ⟨z,hz,h⟩; exact ⟨_,⟨z,hz,rfl⟩,x-burden c z,sub_nonneg.mpr h,by abel⟩
    · rintro ⟨y,⟨z,hz,rfl⟩,r,hr,rfl⟩; exact ⟨z,hz,le_add_of_nonneg_right hr⟩
  rw [eq]; apply IsClosed.add_left_of_isCompact isClosed_Ici; apply compact_alloc.image; unfold burden; fun_prop

private theorem box_of_bad {c : Mat n m} {x : Vec n} (hx : ∀ i, 0 < x i) (h : x ∉ better c) : x ≤ boxTop c := by
  intro i; by_contra! e; apply h; refine ⟨pure i,pure_ok i,fun k => ?_⟩; rw [pure_cost]; split_ifs with he
  · subst k; exact e
  · exact hx k


private def MaxBad (c : Mat n m) (β x : Vec n) : Prop :=
  x ∉ better c ∧ ∀ y : Vec n, 0 ≤ y → y ∉ better c → prodW β y ≤ prodW β x

private theorem max_bad (c : Mat n m) (hc : ∀ i j, 0 < c i j) (β : Vec n) (hβ : ∀ i, 0 < β i)
    (hn : 0 < n) (hm : 0 < m) : ∃ x, (∀ i, 0 < x i) ∧ MaxBad c β x := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  let j₀ : Fin m := ⟨0,hm⟩
  let t (i : Fin n) := c i j₀ / (n:ℝ)
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  have tpos (i) : 0 < t i := div_pos (hc _ _) npos
  have tb : t ∉ better c := by
    rintro ⟨z,hz,h⟩
    have lt (i) : z i j₀ < (n:ℝ)⁻¹ := by
      have bnd : c i j₀ * z i j₀ ≤ burden c z i := single_le_sum (fun j _ => mul_nonneg (hc i j).le (hz.1 i j)) (mem_univ j₀)
      have hi := bnd.trans_lt (h i); change _ < c i j₀ / (n:ℝ) at hi; rw [div_eq_mul_inv] at hi; exact (mul_lt_mul_iff_right₀ (hc i j₀)).mp hi
    have sumlt := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin n))) univ_nonempty (fun i _ => lt i)
    simp [hz.2,npos.ne'] at sumlt
  let K := Set.Icc (0 : Vec n) (boxTop c) ∩ (better c)ᶜ
  have hK : IsCompact K := isCompact_Icc.inter_right (open_better c).isClosed_compl
  have ht : t ∈ K := ⟨⟨fun i => (tpos i).le,box_of_bad tpos tb⟩,tb⟩
  have cont : Continuous (prodW β) := by unfold prodW; fun_prop (disch := first | positivity | exact (hβ _).le)
  obtain ⟨x,hx,best⟩ := hK.exists_isMaxOn ⟨t,ht⟩ cont.continuousOn
  have px : 0 < prodW β x := lt_of_lt_of_le (prod_pos (fun i _ => Real.rpow_pos_of_pos (tpos i) _)) (best ht)
  have vanish (y : Vec n) (i) (hi : y i = 0) : prodW β y = 0 := by apply prod_eq_zero (mem_univ i); simp [hi,Real.zero_rpow (hβ i).ne']
  refine ⟨x,fun i => ?_, hx.2,fun y hy hbad => ?_⟩
  · exact lt_of_le_of_ne (hx.1.1 i) (fun h => px.ne' (vanish x i h.symm))
  · by_cases pos : ∀ i, 0 < y i
    · exact best (show y ∈ K from ⟨⟨hy,box_of_bad pos hbad⟩,hbad⟩)
    · push Not at pos; obtain ⟨i,hi⟩ := pos; rw [vanish y i (le_antisymm hi (hy i))]; exact px.le

private theorem attainment (c : Mat n m) (β x : Vec n) (hn : 0<n) (hβ : ∀ i, 0 < β i) (hx : ∀ i, 0 < x i)
    (best : MaxBad c β x) : x ∈ attainable c := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have pert (t : ℝ) (ht : 0<t) : (fun i => x i + t) ∈ better c := by
    by_contra h
    have upper := best.2 _ (fun i => by change 0 ≤ x i + t; linarith [hx i]) h
    have hlt : prodW β x < prodW β (fun i => x i+t) := by
      apply prod_lt_prod_of_nonempty <;> first | exact univ_nonempty | exact fun i _ => (Real.rpow_pos_of_pos (hx i) _ ) | exact fun i _ => Real.rpow_lt_rpow (hx i).le (by linarith) (hβ i)
    exact hlt.not_ge upper
  apply (closed_attainable c).mem_of_tendsto (f := fun t : ℝ => fun i => x i + t) (b := nhdsWithin 0 (Ioi 0))
  · apply tendsto_pi_nhds.mpr; intro i; simpa using (tendsto_const_nhds (x := x i)).add (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0)))
  · filter_upwards [self_mem_nhdsWithin] with t ht; obtain ⟨z,hz,h⟩ := pert t ht; exact ⟨z,hz,fun i => (h i).le⟩


private def dot (w x : Vec n) := ∑ i, w i*x i

/-- A supporting functional at a positive boundary point has strictly positive coordinates:
putting all chores on a zero-weight agent would contradict the supporting inequality. -/
private theorem plane (c : Mat n m) (x : Vec n) (hx : ∀ i, 0 < x i)
    (bad : x ∉ better c) (ready : x ∈ attainable c) : ∃ w : Vec n,
    (∀ i, 0 < w i) ∧ (∀ y ∈ better c, dot w x < dot w y) ∧ ∀ z, IsFeasible z → dot w x ≤ dot w (burden c z) := by
  classical
  obtain ⟨f,sep⟩ := geometric_hahn_banach_point_open (convex_better c) (open_better c) bad
  have closedSep (y : Vec n) (hy : y ∈ attainable c) : f x ≤ f y := by
    obtain ⟨z,hz,h⟩ := hy
    have lim : Tendsto (fun t : ℝ => f (fun i => y i+t)) (nhdsWithin 0 (Ioi 0)) (𝓝 (f y)) := by
      apply f.continuous.continuousAt.tendsto.comp; apply tendsto_pi_nhds.mpr; intro i
      simpa using (tendsto_const_nhds (x := y i)).add (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0)))
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (sep _ ⟨z,hz,fun i => (h i).trans_lt (lt_add_of_pos_right _ ht)⟩).le
  let e (i : Fin n) : Vec n := fun k => if i=k then 1 else 0
  let w i := f (e i)
  have evaluate (y : Vec n) : f y = dot w y := by
    have E : (∑ i, y i • e i) = y := by ext k; simp [e,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
    calc f y = f (∑ i, y i • e i) := congrArg f E.symm
         _ = _ := by simp [dot,w,map_sum,map_smul,smul_eq_mul,mul_comm]
  obtain ⟨z,hz,hcost⟩ := ready
  have nn (i) : 0 ≤ w i := by
    have h := closedSep (x+e i) ⟨z,hz,fun k => (hcost k).trans (by change x k ≤ x k + (if i=k then 1 else 0); split_ifs <;> linarith)⟩
    rw [map_add] at h; change 0 ≤ f (e i); linarith
  have inc := sep (x+1) ⟨z,hz,fun k => (hcost k).trans_lt (by change x k < x k+1; linarith)⟩
  rw [map_add,evaluate (1 : Vec n)] at inc
  have nonzero : ∃ i, 0 < w i := by by_contra! h; have zz (i) := le_antisymm (h i) (nn i); simp [dot,zz] at inc
  obtain ⟨k,hk⟩ := nonzero
  have positive : 0 < dot w x := sum_pos' (fun i _ => mul_nonneg (nn i) (hx i).le) ⟨k,mem_univ _,mul_pos hk (hx _)⟩
  refine ⟨w,fun i => ?_,fun y hy => by simpa only [← evaluate] using sep y hy,fun u hu => by simpa only [← evaluate] using closedSep _ (show burden c u ∈ attainable c from ⟨u,hu,le_rfl⟩)⟩
  by_contra! h
  have b := closedSep _ (show burden c (pure i) ∈ attainable c from ⟨_,pure_ok _,le_rfl⟩)
  rw [evaluate,evaluate] at b; simp [dot,pure_cost,mul_ite,le_antisymm h (nn i)] at b
  exact positive.not_ge b


/-- On the supporting plane the canonical point spends β_i times a common factor in each coordinate.
The weighted AM–GM inequality shows that moving there does not decrease the product. -/
private theorem canonical (c : Mat n m) (hc : ∀ i j, 0 < c i j) (β : Vec n) (hβ : ∀ i, 0 < β i)
    (hn : 0 < n) (hm : 0 < m) : ∃ (z : Mat n m) (w : Vec n) (t : ℝ),
      IsFeasible z ∧ (∀ i, 0 < w i) ∧ 0 < t ∧ (∀ i, w i * burden c z i = β i * t) ∧
      (∀ u, IsFeasible u → dot w (burden c z) ≤ dot w (burden c u)) ∧ MaxBad c β (burden c z) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨x,hx,best⟩ := max_bad c hc β hβ hn hm
  obtain ⟨w,hw,sep,costBound⟩ := plane c x hx best.1 (attainment c β x hn hβ hx best)
  let B := ∑ i, β i
  let W := dot w x
  have hB : 0 < B := sum_pos (fun i _ => hβ i) univ_nonempty
  have hW : 0 < W := sum_pos (fun i _ => mul_pos (hw i) (hx i)) univ_nonempty
  let t := W/B
  have ht : 0 < t := div_pos hW hB
  let y i := β i * t / w i
  have hy (i) : 0 < y i := div_pos (mul_pos (hβ i) ht) (hw i)
  have coord (i) : w i * y i = β i * t := by dsimp [y]; field_simp [(hw i).ne']
  have same : dot w y = W := by simp only [dot,coord,← sum_mul]; change B*(W/B)=W; field_simp
  have bad : y ∉ better c := fun h => (sep y h).ne same.symm
  let r i := x i / y i
  have hr (i) : 0 < r i := div_pos (hx i) (hy i)
  have unitBudget : (∑ i, β i * r i) = B := by
    have eq (i) : β i * r i = w i * x i / t := by dsimp [r,y]; field_simp [(hβ i).ne',(hw i).ne',ht.ne']
    simp_rw [eq]; rw [← sum_div]; change W / (W/B) = B; field_simp
  have avg := Real.geom_mean_le_arith_mean univ β r (fun i _ => (hβ i).le) hB (fun i _ => (hr i).le)
  change (∏ i, r i ^ β i) ^ B⁻¹ ≤ _ at avg
  rw [unitBudget,show (∑ i, β i) = B from rfl,div_self hB.ne'] at avg
  have bound : (∏ i, r i ^ β i) ≤ 1 := (Real.rpow_le_rpow_iff (prod_nonneg fun i _ => Real.rpow_nonneg (hr i).le _) zero_le_one (inv_pos.mpr hB)).mp (by simpa using avg)
  have ratio : (∏ i, r i ^ β i) = prodW β x / prodW β y := by simp [prodW,r,Real.div_rpow (hx _).le (hy _).le,prod_div_distrib]
  rw [ratio] at bound
  have improved := (div_le_one (prod_pos (fun i _ => Real.rpow_pos_of_pos (hy i) (β i)) : 0 < prodW β y)).mp bound
  have bestY : MaxBad c β y := ⟨bad,fun u hu h => (best.2 u hu h).trans improved⟩
  obtain ⟨z,hz,le⟩ := attainment c β y hn hβ hy bestY
  have eq : burden c z = y := by
    funext i; apply le_antisymm (le i); by_contra! lt
    have less : dot w (burden c z) < dot w y := sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (le k) (hw k).le) ⟨i,mem_univ i,mul_lt_mul_of_pos_left lt (hw _)⟩
    exact lt_irrefl _ ((costBound z hz).trans_lt (less.trans_eq same))
  refine ⟨z,w,t,hz,hw,ht,?_,?_,?_⟩
  · simpa only [eq] using coord
  · rw [eq,same]; exact costBound
  · simpa only [eq] using bestY


private theorem support (c : Mat n m) (z : Mat n m) (hz : IsFeasible z) (w : Vec n) (hn : 0 < n)
    (opt : ∀ u, IsFeasible u → dot w (burden c z) ≤ dot w (burden c u)) :
    ∃ s : Vec m, (∀ j, ∃ i, s j = w i*c i j) ∧ (∀ i j, s j ≤ w i*c i j) ∧
      ∀ i j, 0 < z i j → s j = w i*c i j := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have best (j : Fin m) := exists_min_image (univ : Finset (Fin n)) (fun i => w i*c i j) univ_nonempty
  choose k _ hk using best
  let s j := w (k j) * c (k j) j
  let a i j : ℝ := if k j=i then 1 else 0
  have ha : IsFeasible a := ⟨fun i j => by dsimp [a]; split_ifs <;> norm_num,fun j => by simp [a]⟩
  have expand (u : Mat n m) : dot w (burden c u) = ∑ j, ∑ i, (w i*c i j)*u i j := by
    simp only [dot,burden,mul_sum,mul_assoc]; exact sum_comm
  have purePrice : dot w (burden c a) = ∑ j, s j := by rw [expand]; simp [a,s,mul_ite]
  let gap i j := (w i*c i j-s j)*z i j
  have nn (i j) : 0 ≤ gap i j := mul_nonneg (sub_nonneg.mpr (hk j i (mem_univ i))) (hz.1 i j)
  have total : ∑ j, ∑ i, gap i j = dot w (burden c z) - ∑ j, s j := by rw [expand]; simp [gap,sub_mul,sum_sub_distrib,← mul_sum,hz.2]
  have oo := opt a ha; rw [purePrice] at oo
  refine ⟨s,fun j => ⟨k j,rfl⟩,fun i j => hk j i (mem_univ _),fun i j h => ?_⟩
  have le := (single_le_sum (s := univ) (f := fun k => gap k j) (fun k _ => nn k j) (mem_univ i)).trans (single_le_sum (f := fun j => ∑ i, gap i j) (fun j _ => sum_nonneg fun i _ => nn i j) (mem_univ j))
  have zero : gap i j = 0 := le_antisymm ((le.trans_eq total).trans (sub_nonpos.mpr oo)) (nn i j)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right h.ne')).symm

end
end ChoreExistence


namespace PrefixFlow
variable {m : ℕ}
private theorem costIndicator (q : Fin m → ℝ) (s : Finset (Fin m)) :
    cost q (fun k => if k ∈ s then 1 else 0) = ∑ j ∈ s, q j := by simp [cost,mul_ite]

/-- If augmentation is needed, insert the earliest *missing* item. Inserting an item already
owned cannot increase a set's price. Before the first missing item every slot is already full. -/
private theorem augment (q a : Fin m → ℝ) (hq : Antitone q) (hn : ∀ j, 0 ≤ q j) (cap : ∀ j, a j ≤ 1)
    (s : Finset (Fin m)) (any : Fin m)
    (err : ∀ j : Fin m, pref a j.succ - 1 < pref (fun k => if k ∈ s then 1 else 0) j.succ) :
    ∃ r, cost q a ≤ ∑ j ∈ insert r s, q j := by
  classical
  by_cases all : ∀ k, k ∈ s
  · refine ⟨any,?_⟩; have eq : s = Finset.univ := eq_univ_of_forall all; rw [eq,Finset.insert_eq_of_mem (Finset.mem_univ any)]
    exact sum_le_sum fun k _ => mul_le_of_le_one_right (hn k) (cap k)
  · push Not at all; obtain ⟨k,hk⟩ := all
    obtain ⟨r,hr,first⟩ := exists_min_image sᶜ id ⟨k,Finset.mem_compl.mpr hk⟩
    have off : r ∉ s := Finset.mem_compl.mp hr
    let z (k) : ℝ := if k ∈ s then 1 else 0
    have upper : cost q a ≤ cost q (plusOne z r) := by
      apply cost_mono q hq hn; intro j; rw [prefOne]
      by_cases he : r ≤ j
      · rw [if_pos he]; linarith [err j]
      · rw [if_neg he,add_zero]; unfold pref; apply sum_le_sum; intro l _
        by_cases hl : l.val < j.succ.val
        · have mem : l ∈ s := by by_contra h; exact he ((first l (Finset.mem_compl.mpr h)).trans (Nat.le_of_lt_succ hl))
          simpa only [if_pos hl,z,if_pos mem] using cap l
        · simp only [if_neg hl,le_refl]
    rw [costOne,show cost q z = _ from costIndicator q s] at upper
    refine ⟨r,?_⟩; rw [sum_insert off]; linarith
end PrefixFlow


namespace Fair
open PrefixFlow ChoreExistence
variable {m n : ℕ}
private theorem allocateWhole (p : Vec m) (hp : ∀ j, 0 < p j) (z : Mat n m) (hz : IsFeasible z)
    (β : Vec n) (spend : ∀ i, ∑ j, p j*z i j = β i) (hm : 0 < m) :
    ∃ σ : Fin m → Fin n, (∀ j, 0 < z (σ j) j) ∧
      (∀ i, (bundle σ i).Nonempty → ∃ j ∈ bundle σ i, (∑ k ∈ (bundle σ i).erase j, p k) ≤ β i) ∧
      ∀ i, ∃ j, β i ≤ ∑ k ∈ insert j (bundle σ i), p k := by
  classical
  let π := Tuple.sort (fun j => -p j)
  let q (k) := p (π k)
  let a (i k) := z i (π k)
  have hq : Antitone q := fun _ _ h => neg_le_neg_iff.mp (Tuple.monotone_sort (fun j => -p j) h)
  obtain ⟨K,supp,err⟩ := roundPrefix a (fun i k => hz.1 i _) (fun k => hz.2 _)
  let σ (j) := K (π.symm j)
  let S (i : Fin n) := Finset.univ.filter (fun k => K k = i)
  have mem (i k) : k ∈ S i ↔ K k = i := by simp [S]
  have repr (i) : bundle σ i = (S i).map π.toEmbedding := by ext j; simp [bundle,σ,Finset.mem_map_equiv,S]
  have costEq (i) : cost q (a i) = β i := (Equiv.sum_comp π (fun j => p j*z i j)).trans (spend i)
  have price (T : Finset (Fin m)) : (∑ k ∈ T.map π.toEmbedding,p k) = ∑ k ∈ T,q k := by simp [q]
  let j₀ : Fin m := ⟨0,hm⟩
  have h₀ (j) : j₀ ≤ j := Nat.zero_le _
  have cap (i j) : a i j ≤ 1 := (single_le_sum (fun k _ => hz.1 k (π j)) (Finset.mem_univ i)).trans_eq (hz.2 _)
  refine ⟨σ,fun j => by simpa [σ,a] using supp (π.symm j),fun i hs => ?_,fun i => ?_⟩
  · rw [repr] at hs; have H := expenses q (a i) hq (fun j => hp _) (fun j => hz.1 i _) (S i) j₀ h₀ (fun j => by simpa only [mem] using err i j)
    obtain ⟨r,hr,he⟩ := H.2.1 (Finset.map_nonempty.mp hs)
    rw [costEq, costIndicator] at he
    refine ⟨π r,by rw [repr]; exact Finset.mem_map.mpr ⟨r,hr,rfl⟩,?_⟩
    rw [repr,← show π.toEmbedding r = π r from rfl,← Finset.map_erase,price]
    linarith [sum_erase_add (S i) q hr]
  · obtain ⟨r,hr⟩ := augment q (a i) hq (fun j => (hp _).le) (cap i) (S i) j₀ (fun j => by simpa only [mem] using (err i j).1)
    refine ⟨π r,?_⟩; rw [repr,← show π.toEmbedding r = π r from rfl,← Finset.map_insert,price,← costEq]; exact hr
end Fair


namespace Fair
open ChoreExistence
variable {n m : ℕ}
private theorem compare {U V r a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (own : -a ≤ r*U) (other : r*V ≤ -b) : V/b ≤ U/a := by
  apply le_of_mul_le_mul_left (a := r) _ hr
  rw [← mul_div_assoc,← mul_div_assoc]; apply le_trans (b := -1)
  · apply (div_le_iff₀ hb).mpr; linarith
  · apply (le_div_iff₀ ha).mpr; linarith

private theorem positiveCase (hn : 0 < n) (hm : 0 < m) (v : Mat n m) (hv : ∀ i j, v i j < 0)
    (β : Vec n) (hβ : ∀ i, 0 < β i) :
    ∃ σ : Fin m → Fin n, utilityProfile v (indicator σ) ∈ paretoFrontier v ∧ IsWeightedEF11 v β σ ∧ IsWeightedProp1 v β σ := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  let c i j := -v i j; have hc (i j) : 0 < c i j := neg_pos.mpr (hv i j)
  obtain ⟨z,w,t,hz,hw,ht,coord,opt,_⟩ := canonical c hc β hβ hn hm
  obtain ⟨s,hmn,costLe,tight⟩ := support c z hz w hn opt
  let r i := w i/t; let p j := s j/t
  have hr (i) : 0 < r i := div_pos (hw i) ht
  have hp (j) : 0 < p j := by obtain ⟨i,h⟩ := hmn j; exact div_pos (h ▸ mul_pos (hw i) (hc i j)) ht
  have bound (i j) : p j ≤ r i*c i j := by dsimp [p,r]; rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (costLe i j) ht.le
  have hit (i j) (h : 0 < z i j) : p j = r i*c i j := by dsimp [p,r]; rw [div_mul_eq_mul_div,tight i j h]
  have spend (i) : ∑ j, p j*z i j = β i := calc
    _ = ∑ j, r i * (c i j * z i j) := by
      apply sum_congr rfl; intro j _; by_cases h : 0 < z i j
      · rw [hit i j h,mul_assoc]
      · simp [le_antisymm (le_of_not_gt h) (hz.1 i j)]
    _ = r i * burden c z i := (mul_sum ..).symm
    _ = β i := by dsimp only [r]; rw [div_mul_eq_mul_div,div_eq_iff ht.ne']; exact coord i
  have total : ∑ j, p j = ∑ i, β i := by
    simp_rw [← spend]; rw [sum_comm]; simp only [← mul_sum,hz.2,mul_one]
  obtain ⟨σ,supp,remove,insertOne⟩ := allocateWhole p hp z hz β spend hm
  have eqOn (i) {j} (h : j ∈ bundle σ i) : p j = r i*c i j := by have he : σ j = i := (mem_filter.mp h).2; rw [← he]; exact hit _ _ (supp j)
  have feas : IsFeasible (indicator σ) := ⟨fun i j => by dsimp [CompetitiveChores.IndivisibleRounding.indicator]; split_ifs <;> norm_num,fun j => by simp [CompetitiveChores.IndivisibleRounding.indicator]⟩
  have weighted (a : Mat n m) : ∑ i, r i * utilityProfile v a i = ∑ j, ∑ i, (r i*v i j)*a i j := by
    simp only [utilityProfile,bundleUtility,mul_sum,mul_assoc]; exact sum_comm
  have optimal (a) (ha : IsFeasible a) : (∑ i, r i*utilityProfile v a i) ≤ ∑ i, r i*utilityProfile v (indicator σ) i := by
    rw [weighted,weighted]; apply sum_le_sum; intro j _; simp only [CompetitiveChores.IndivisibleRounding.indicator,mul_ite,mul_one,mul_zero,sum_ite_eq,Finset.mem_univ,if_true]
    have h := hit (σ j) j (supp j); have e : r (σ j)*v (σ j) j = -p j := by simpa [c] using congrArg Neg.neg h.symm
    rw [e]; calc
      _ ≤ ∑ i, (-p j)*a i j := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by simpa [c] using neg_le_neg (bound i j)) (ha.1 i j)
      _ = _ := by rw [← mul_sum,ha.2,mul_one]
  have below (i) (S : Finset (Fin m)) : r i * setUtility v i S ≤ -(∑ j ∈ S,p j) := by
    simp only [setUtility,mul_sum,← sum_neg_distrib]; exact sum_le_sum fun j _ => by simpa [c] using neg_le_neg (bound i j)
  have own (i) (S : Finset (Fin m)) (hS : S ⊆ bundle σ i) : r i * setUtility v i S = -(∑ j ∈ S,p j) := by
    simp only [setUtility,mul_sum,← sum_neg_distrib]; apply sum_congr rfl; intro j hj; simpa [c] using congrArg Neg.neg (eqOn i (hS hj)).symm
  refine ⟨σ,⟨⟨indicator σ,feas,rfl⟩,?_⟩,?_,?_⟩
  · rintro u ⟨a,ha,rfl⟩ h; by_contra ne
    have hstrict : ∃ i, utilityProfile v (indicator σ) i < utilityProfile v a i := by
      by_contra! h'; exact ne (funext fun i => le_antisymm (h' i) (h i))
    obtain ⟨i,hi⟩ := hstrict
    exact (optimal a ha).not_gt (sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (h k) (hr k).le) ⟨i,Finset.mem_univ i,mul_lt_mul_of_pos_left hi (hr i)⟩)
  · intro i k hi; obtain ⟨j,hj,hs⟩ := remove i hi; obtain ⟨l,hl⟩ := insertOne k
    exact ⟨j,hj,l,compare (hr i) (hβ i) (hβ k) (by rw [own _ _ (erase_subset ..)]; linarith) (by linarith [below i (insert l (bundle σ k))])⟩
  · intro i hi; obtain ⟨j,hj,hs⟩ := remove i hi; refine ⟨j,hj,?_⟩
    apply compare (hr i) (hβ i) (sum_pos (fun i _ => hβ i) Finset.univ_nonempty)
    · rw [own _ _ (erase_subset ..)]; linarith
    · have h := below i Finset.univ; rw [total] at h; exact h
end Fair


open Fair in
theorem solution {n m : ℕ} (hn : 0 < n) (v : Fin n → Fin m → ℝ) (hv : ∀ i j, v i j < 0)
    (β : Fin n → ℝ) (hβ : ∀ i, 0 < β i) :
    ∃ σ : Fin m → Fin n, utilityProfile v (indicator σ) ∈ paretoFrontier v ∧
      IsWeightedEF11 v β σ ∧ IsWeightedProp1 v β σ := by
  cases m with
  | succ m => exact positiveCase hn (Nat.succ_pos _) v hv β hβ
  | zero =>
    let σ : Fin 0 → Fin n := Fin.elim0
    have bad (i) : ¬(bundle σ i).Nonempty := fun ⟨j,_⟩ => Fin.elim0 j
    have f : IsFeasible (indicator σ) := ⟨fun _ j => Fin.elim0 j,fun j => Fin.elim0 j⟩
    refine ⟨σ,⟨⟨_,f,rfl⟩,?_⟩,fun i _ h => (bad i h).elim,fun i h => (bad i h).elim⟩
    rintro _ ⟨a,_,rfl⟩ _; funext i; simp [utilityProfile,bundleUtility]
