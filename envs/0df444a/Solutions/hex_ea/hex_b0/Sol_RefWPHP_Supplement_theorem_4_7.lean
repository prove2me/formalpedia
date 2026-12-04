-- Prove2me | solution 1 for RefWPHP.Supplement.theorem_4_7
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:46:37.456758+00:00
-- url     : https://prove2.me/submissions/c7f0b7de-624c-47e5-a142-796b3d9091a8

import Mathlib
import Definitions.hex_dc.hex_23.Def_RefWPHP_IsPKDerivation
import Definitions.hex_dd.hex_a6.Def_RefWPHP_phpCNF
import Definitions.hex_ab.hex_be.Def_RefWPHP_Supplement_IsPKkDerivation
import Definitions.hex_5a.hex_9f.Def_RefWPHP_LayeredRef
import Definitions.hex_5c.hex_29.Def_RefWPHP_sigma
import Definitions.hex_4d.hex_0d.Def_RefWPHP_refCNF
import Definitions.hex_d8.hex_e0.Def_RefWPHP_Supplement_ontoPhpCNF
import Definitions.hex_73.hex_da.Def_RefWPHP_Supplement_Unsat
import Definitions.hex_71.hex_4a.Def_RefWPHP_Supplement_ResRefutation
import Definitions.hex_ae.hex_e4.Def_RefWPHP_Supplement_OntoWPHPHypothesis

section
set_option autoImplicit false

namespace RefWPHP.Dev.R
open PKFormula RefWPHP.Supplement

variable {V : Type} {Φ : Set (Cedent V)} {K Λ : ℕ}

def Alw (K : ℕ) (x : PKFormula V) : Prop := depth x ≤ 0 + 1 ∧ FanInAt K 0 x

def Gd (K Λ : ℕ) (Γ : Cedent V) : Prop := (∀ x ∈ Γ, Alw K x) ∧ Γ.length ≤ Λ

/-- From the derivation `ρ`, at most `n` more good lines yield `Γ`. -/
def Ad (Φ : Set (Cedent V)) (K Λ : ℕ) (ρ : List (Cedent V)) (Γ : Cedent V) (n : ℕ) : Prop :=
  ∃ E : List (Cedent V), IsPKkDerivation K 0 Φ (ρ ++ E) ∧ Γ ∈ ρ ++ E ∧ E.length ≤ n ∧
    ∀ Δ ∈ E, Δ.length ≤ Λ

def Dr (Φ : Set (Cedent V)) (K : ℕ) (ρ : List (Cedent V)) : Prop := IsPKkDerivation K 0 Φ ρ

theorem alw_pos (v : V) : Alw K (pos v) := ⟨by simp [depth], by simp [FanInAt]⟩
theorem alw_neg (v : V) : Alw K (neg v) := ⟨by simp [depth], by simp [FanInAt]⟩

theorem foldr_zero (l : List ℕ) (h : ∀ x ∈ l, x = 0) : l.foldr max 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldr_cons]
    rw [h a (by simp), ih fun x hx => h x (by simp [hx])]; rfl

theorem alw_and (t : List V) (h : t.length ≤ K) :
    Alw K (and (t.map fun x => (pos x : PKFormula V))) := by
  refine ⟨?_, by simpa [FanInAt] using h⟩
  have : depth (and (t.map fun x => (pos x : PKFormula V))) = 1 := by
    simp only [depth, List.attach_map_val, Nat.add_eq_right]
    refine foldr_zero _ fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨z, _, rfl⟩ := List.mem_map.1 hy
    simp [depth]
  omega

def mk : List V → PKFormula V
  | [x] => pos x
  | t => and (t.map pos)

theorem mk_cases (t : List V) :
    (∃ x, t = [x] ∧ mk t = pos x) ∨ mk t = and (t.map pos) := by
  match t with
  | [] => exact Or.inr rfl
  | [x] => exact Or.inl ⟨x, rfl, rfl⟩
  | _ :: _ :: _ => exact Or.inr rfl

theorem alw_mk (t : List V) (h : t.length ≤ K) : Alw K (mk t) := by
  rcases mk_cases t with ⟨x, _, e⟩ | e
  · rw [e]; exact alw_pos x
  · rw [e]; exact alw_and t h

theorem dr_snoc {ρ : List (Cedent V)} {Γ : Cedent V} (h : Dr Φ K ρ) (hs : PKStep Φ ρ Γ)
    (ha : ∀ x ∈ Γ, Alw K x) : Dr Φ K (ρ ++ [Γ]) := by
  intro i hi
  by_cases hlt : i < ρ.length
  · have := h i hlt
    rw [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt]
    exact this
  · have hi' : i = ρ.length := by simp at hi; omega
    subst hi'
    simp only [List.take_left', List.getElem_append_right (le_refl _), Nat.sub_self,
      List.getElem_cons_zero]
    exact ⟨hs, ha⟩

theorem ad_refl {ρ : List (Cedent V)} {Γ : Cedent V} (h : Dr Φ K ρ) (hm : Γ ∈ ρ) (n : ℕ) :
    Ad Φ K Λ ρ Γ n :=
  ⟨[], by simpa [Dr] using h, by simpa using hm, by simp, by simp⟩

theorem ad_step {ρ : List (Cedent V)} {Γ : Cedent V} (h : Dr Φ K ρ) (hs : PKStep Φ ρ Γ)
    (hg : Gd K Λ Γ) : Ad Φ K Λ ρ Γ 1 :=
  ⟨[Γ], dr_snoc h hs hg.1, by simp, by simp, by simpa using hg.2⟩

/-- sequencing -/
theorem ad_bind {ρ : List (Cedent V)} {Γ Δ : Cedent V} {n m : ℕ} (h : Ad Φ K Λ ρ Γ n)
    (f : ∀ ρ', Dr Φ K ρ' → ρ ⊆ ρ' → Γ ∈ ρ' → Ad Φ K Λ ρ' Δ m) : Ad Φ K Λ ρ Δ (n + m) := by
  obtain ⟨E, h1, h2, h3, h4⟩ := h
  obtain ⟨F, g1, g2, g3, g4⟩ := f (ρ ++ E) h1 (List.subset_append_left _ _) h2
  refine ⟨E ++ F, by simpa [List.append_assoc] using g1, by simpa [List.append_assoc] using g2,
    by simp; omega, ?_⟩
  intro Δ' hΔ
  rcases List.mem_append.1 hΔ with h | h
  · exact h4 _ h
  · exact g4 _ h

theorem ad_mono {ρ : List (Cedent V)} {Γ : Cedent V} {n m : ℕ} (h : Ad Φ K Λ ρ Γ n)
    (hnm : n ≤ m) : Ad Φ K Λ ρ Γ m := by
  obtain ⟨E, h1, h2, h3, h4⟩ := h
  exact ⟨E, h1, h2, h3.trans hnm, h4⟩

/-- a premise: a line already there, or an axiom -/
def Av (Φ : Set (Cedent V)) (ρ : List (Cedent V)) (Γ : Cedent V) : Prop := Γ ∈ ρ ∨ Γ ∈ Φ

theorem ad_weak {ρ : List (Cedent V)} {Γ Δ : Cedent V} (h : Dr Φ K ρ) (hm : Av Φ ρ Γ)
    (hs : Γ ⊆ Δ) (hg : Gd K Λ Δ) (hΓ : Gd K Λ Γ) : Ad Φ K Λ ρ Δ 2 := by
  rcases hm with hm | hm
  · exact ad_mono (ad_step h (PKStep.weak Γ Δ hm hs) hg) (by omega)
  · refine ad_bind (n := 1) (m := 1) (ad_step h (PKStep.hyp Γ hm) hΓ) fun ρ' h' _ hΓ' => ?_
    exact ad_step h' (PKStep.weak Γ Δ hΓ' hs) hg

theorem gd_cons {x : PKFormula V} {Γ : Cedent V} (hx : Alw K x) (hΓ : ∀ y ∈ Γ, Alw K y)
    (hl : Γ.length + 1 ≤ Λ) : Gd K Λ (x :: Γ) :=
  ⟨by simpa using ⟨hx, hΓ⟩, by simpa using hl⟩

theorem alw_negs (t : List V) : ∀ x ∈ t.map (fun v => (neg v : PKFormula V)), Alw K x := by
  intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact alw_neg y

/-- from `mk t, Γ` get `x, Γ` for `x ∈ t`. -/
theorem elim_mk {ρ : List (Cedent V)} {Γ : Cedent V} {t : List V} {x : V} (h : Dr Φ K ρ)
    (hm : (mk t :: Γ) ∈ ρ) (hx : x ∈ t) (ht : t.length ≤ K) (hΓ : ∀ y ∈ Γ, Alw K y)
    (hl : Γ.length + t.length + 3 ≤ Λ) : Ad Φ K Λ ρ (pos x :: Γ) 4 := by
  rcases mk_cases t with ⟨y, e, e'⟩ | e
  · subst e
    rw [e'] at hm
    simp only [List.mem_singleton] at hx
    subst hx
    exact ad_refl h hm _
  rw [e] at hm
  have sA := alw_and (K := K) t ht
  have g0 : Gd K Λ [pos x, neg x] := gd_cons (alw_pos _) (by simpa using alw_neg x) (by
    simp; omega)
  refine ad_mono (n := 1 + (1 + (1 + 1))) ?_ (by omega)
  refine ad_bind (ad_step h (PKStep.lem x) g0) fun ρ1 h1 s1 m1 => ?_
  have g1 : Gd K Λ ((pos x :: Γ) ++ (t.map fun v => (pos v : PKFormula V)).map dual) := by
    have ed : (t.map fun v => (pos v : PKFormula V)).map dual = t.map fun v => neg v := by
      rw [List.map_map]; exact List.map_congr_left fun a _ => by simp [dual]
    rw [ed]
    refine ⟨?_, by simp; omega⟩
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact alw_pos _
      · exact hΓ _ hy
    · exact alw_negs t y hy
  refine ad_bind (ad_step h1 (PKStep.weak _ _ m1 (by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · simp
      · refine List.mem_append_right _ ?_
        rw [List.map_map]
        exact List.mem_map.2 ⟨x, hx, by simp [dual]⟩)) g1) fun ρ2 h2 s2 m2 => ?_
  have g2 : Gd K Λ (and (t.map fun v => (pos v : PKFormula V)) :: pos x :: Γ) :=
    gd_cons sA (by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact alw_pos _
      · exact hΓ _ hy) (by simp; omega)
  refine ad_bind (ad_step h2 (PKStep.weak _ _ (s2 (s1 hm)) (by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · simp
      · simp [hy])) g2) fun ρ3 h3 s3 m3 => ?_
  have g3 : Gd K Λ (pos x :: Γ) := gd_cons (alw_pos _) hΓ (by omega)
  exact ad_step h3 (PKStep.cutAnd _ _ m3 (s3 m2)) g3

/-- from `x, Γ` for every `x ∈ t` get `mk t, Γ`. -/
theorem intro_mk {ρ : List (Cedent V)} {Γ : Cedent V} {t : List V} (h : Dr Φ K ρ)
    (hm : ∀ x ∈ t, (pos x :: Γ) ∈ ρ) (ht : t.length ≤ K) (hΓ : ∀ y ∈ Γ, Alw K y)
    (hl : Γ.length + 1 ≤ Λ) : Ad Φ K Λ ρ (mk t :: Γ) 1 := by
  rcases mk_cases t with ⟨y, e, e'⟩ | e
  · rw [e']; exact ad_refl h (hm y (by simp [e])) _
  rw [e]
  refine ad_step h (PKStep.andI _ _ fun z hz => ?_) (gd_cons (alw_and t ht) hΓ hl)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
  exact hm x hx

/-- resolve `mk t, Γ` against `¬t, Γ`. -/
theorem cut_mk {ρ : List (Cedent V)} {Γ : Cedent V} {t : List V} (h : Dr Φ K ρ)
    (hm : (mk t :: Γ) ∈ ρ) (hn : (t.map (fun v => neg v) ++ Γ) ∈ ρ) (ht : t.length ≤ K)
    (hΓ : ∀ y ∈ Γ, Alw K y) (hl : Γ.length + t.length ≤ Λ) : Ad Φ K Λ ρ Γ 2 := by
  have g : Gd K Λ Γ := ⟨hΓ, by omega⟩
  rcases mk_cases t with ⟨y, e, e'⟩ | e
  · subst e
    rw [e'] at hm
    have : (dual (pos y : PKFormula V) :: Γ) ∈ ρ := by
      simpa [dual] using hn
    exact ad_mono (ad_step h (PKStep.cut1 (pos y) Γ hm this) g) (by omega)
  rw [e] at hm
  have ed : (t.map fun v => (pos v : PKFormula V)).map dual = t.map fun v => neg v := by
    rw [List.map_map]; exact List.map_congr_left fun a _ => by simp [dual]
  have g1 : Gd K Λ (Γ ++ (t.map fun v => (pos v : PKFormula V)).map dual) := by
    rw [ed]
    refine ⟨?_, by simp; omega⟩
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hΓ _ hy
    · exact alw_negs t y hy
  refine ad_bind (n := 1) (m := 1) (ad_step h (PKStep.weak _ _ hn (by
    rw [ed]; intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact List.mem_append_right _ hy
    · exact List.mem_append_left _ hy)) g1) fun ρ1 h1 s1 m1 => ?_
  exact ad_step h1 (PKStep.cutAnd _ _ (s1 hm) m1) g

/-- all literals of a list `u`, out of `mk t, R`. -/
theorem elim_all {Γ : Cedent V} {t : List V} (ht : t.length ≤ K) (hΓ : ∀ y ∈ Γ, Alw K y)
    (hl : Γ.length + t.length + 3 ≤ Λ) :
    ∀ (u : List V), (∀ x ∈ u, x ∈ t) → ∀ ρ : List (Cedent V), Dr Φ K ρ → (mk t :: Γ) ∈ ρ →
      ∃ E, Dr Φ K (ρ ++ E) ∧ (∀ x ∈ u, (pos x :: Γ) ∈ ρ ++ E) ∧ E.length ≤ 4 * u.length ∧
        ∀ Δ ∈ E, Δ.length ≤ Λ := by
  intro u
  induction u with
  | nil => intro _ ρ h _; exact ⟨[], by simpa using h, by simp, by simp, by simp⟩
  | cons a u ih =>
    intro hu ρ h hm
    obtain ⟨E1, a1, a2, a3, a4⟩ := elim_mk (Λ := Λ) h hm (hu a (by simp)) ht hΓ hl
    obtain ⟨E2, b1, b2, b3, b4⟩ := ih (fun x hx => hu x (by simp [hx])) (ρ ++ E1) a1
      (by simp [hm])
    refine ⟨E1 ++ E2, by simpa [List.append_assoc] using b1, ?_, by simp; omega, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [← List.append_assoc]; exact List.mem_append_left _ a2
      · simpa [List.append_assoc] using b2 x hx
    · intro Δ hΔ
      rcases List.mem_append.1 hΔ with h | h
      · exact a4 _ h
      · exact b4 _ h

def tm (T : List (List V)) : List (PKFormula V) := T.map mk

theorem tm_cons (t : List V) (T : List (List V)) : tm (t :: T) = mk t :: tm T := rfl
theorem tm_length (T : List (List V)) : (tm T).length = T.length := by simp [tm]
theorem tm_alw (T : List (List V)) (h : ∀ t ∈ T, t.length ≤ K) : ∀ x ∈ tm T, Alw K x := by
  intro x hx; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx; exact alw_mk t (h t ht)

/-- weaken `weakening` of each literal of `u` from `Γ` to `R ⊇ Γ`. -/
theorem weaken_all {Γ R : Cedent V} (hs : Γ ⊆ R) (hR : ∀ y ∈ R, Alw K y) (hl : R.length + 1 ≤ Λ) :
    ∀ (u : List V) (ρ : List (Cedent V)), Dr Φ K ρ → (∀ x ∈ u, (pos x :: Γ) ∈ ρ) →
      ∃ E, Dr Φ K (ρ ++ E) ∧ (∀ x ∈ u, (pos x :: R) ∈ ρ ++ E) ∧ E.length ≤ u.length ∧
        ∀ Δ ∈ E, Δ.length ≤ Λ := by
  intro u
  induction u with
  | nil => intro ρ h _; exact ⟨[], by simpa using h, by simp, by simp, by simp⟩
  | cons a u ih =>
    intro ρ h hm
    have g : Gd K Λ (pos a :: R) := gd_cons (alw_pos _) hR hl
    have a1 := dr_snoc h (PKStep.weak (pos a :: Γ) (pos a :: R) (hm a (by simp))
      (List.cons_subset_cons _ hs)) g.1
    obtain ⟨E2, b1, b2, b3, b4⟩ := ih (ρ ++ [pos a :: R]) a1
      (fun x hx => List.mem_append_left _ (hm x (by simp [hx])))
    refine ⟨[pos a :: R] ++ E2, by simpa [List.append_assoc] using b1, ?_, by simp; omega, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simp
      · simpa [List.append_assoc] using b2 x hx
    · intro Δ hΔ
      rcases List.mem_append.1 hΔ with h | h
      · simp only [List.mem_singleton] at h; subst h; exact g.2
      · exact b4 _ h

/-- one covering step: from `mk t, R'` (with `R' ⊆ R`) and `mk v, R` get `R`, given `mk s ∈ R`
with `s ⊆ t ++ v`. -/
theorem cover_step {ρ : List (Cedent V)} {R R' : Cedent V} {t v s : List V} {w : ℕ}
    (h : Dr Φ K ρ) (hv : (mk v :: R) ∈ ρ) (ht : (mk t :: R') ∈ ρ) (hs : R' ⊆ R)
    (hsub : ∀ x ∈ s, x ∈ t ∨ x ∈ v) (hsR : mk s ∈ R) (htK : t.length ≤ K) (hvK : v.length ≤ K)
    (hsK : s.length ≤ K) (htw : t.length ≤ w) (hvw : v.length ≤ w) (hsw : s.length ≤ w)
    (hR : ∀ y ∈ R, Alw K y) (hR' : ∀ y ∈ R', Alw K y) (hl : R.length + w + 3 ≤ Λ)
    (hl' : R'.length + w + 3 ≤ Λ) : Ad Φ K Λ ρ R (6 * w + 2) := by
  classical
  -- literals of `s` coming from `v`
  obtain ⟨E1, a1, a2, a3, a4⟩ := elim_all (Φ := Φ) (K := K) (Λ := Λ) hvK hR (by omega)
    (s.filter fun x => decide (x ∈ v)) (fun x hx => by simpa using (List.mem_filter.1 hx).2) ρ h hv
  obtain ⟨E2, b1, b2, b3, b4⟩ := elim_all (Φ := Φ) (K := K) (Λ := Λ) htK hR' (by omega)
    (s.filter fun x => decide (x ∉ v)) (fun x hx => by
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
      rcases hsub x h1 with h | h
      · exact h
      · exact absurd h (by simpa using h2)) (ρ ++ E1) a1 (List.mem_append_left _ ht)
  obtain ⟨E3, c1, c2, c3, c4⟩ := weaken_all (Φ := Φ) (K := K) (Λ := Λ) hs hR (by omega)
    (s.filter fun x => decide (x ∉ v)) (ρ ++ E1 ++ E2) b1 b2
  have all : ∀ x ∈ s, (pos x :: R) ∈ ρ ++ E1 ++ E2 ++ E3 := by
    intro x hx
    by_cases hxv : x ∈ v
    · have := a2 x (List.mem_filter.2 ⟨hx, by simpa using hxv⟩)
      exact List.mem_append_left _ (List.mem_append_left _ this)
    · exact c2 x (List.mem_filter.2 ⟨hx, by simpa using hxv⟩)
  obtain ⟨E4, d1, d2, d3, d4⟩ := intro_mk (Λ := Λ) c1 all hsK hR (by omega)
  have g : Gd K Λ R := ⟨hR, by omega⟩
  have f1 := dr_snoc d1 (PKStep.weak (mk s :: R) R d2 (by
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hsR
    · exact hy)) g.1
  have len1 : (s.filter fun x => decide (x ∈ v)).length ≤ w := (List.length_filter_le _ _).trans hsw
  have len2 : (s.filter fun x => decide (x ∉ v)).length ≤ w := (List.length_filter_le _ _).trans hsw
  have lensum : (s.filter fun x => decide (x ∈ v)).length +
      (s.filter fun x => decide (x ∉ v)).length = s.length := by
    have := List.length_eq_length_filter_add (l := s) (fun x => decide (x ∈ v))
    simp only [decide_not] at this ⊢
    omega
  refine ⟨E1 ++ E2 ++ E3 ++ E4 ++ [R], by simpa [List.append_assoc, Dr] using f1, by simp, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton]; omega
  · intro Δ hΔ
    simp only [List.mem_append, List.mem_singleton] at hΔ
    rcases hΔ with (((h | h) | h) | h) | h
    · exact a4 _ h
    · exact b4 _ h
    · exact c4 _ h
    · exact d4 _ h
    · subst h; exact g.2

end RefWPHP.Dev.R
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.R
open PKFormula RefWPHP.Supplement

variable {V : Type} {Φ : Set (Cedent V)} {K Λ : ℕ}

theorem tm_app (A B : List (List V)) : tm (A ++ B) = tm A ++ tm B := by simp [tm]

theorem wk {ρ : List (Cedent V)} {Γ Δ : Cedent V} (h : Dr Φ K ρ) (hm : Γ ∈ ρ) (hs : Γ ⊆ Δ)
    (hΔ : ∀ x ∈ Δ, Alw K x) (hl : Δ.length ≤ Λ) : Ad Φ K Λ ρ Δ 1 :=
  ad_step h (PKStep.weak Γ Δ hm hs) ⟨hΔ, hl⟩

theorem alw_app {Γ Δ : Cedent V} (h1 : ∀ x ∈ Γ, Alw K x) (h2 : ∀ x ∈ Δ, Alw K x) :
    ∀ x ∈ Γ ++ Δ, Alw K x := fun x hx => (List.mem_append.1 hx).elim (h1 x) (h2 x)

def Wid (w : ℕ) (T : List (List V)) : Prop := ∀ t ∈ T, t.length ≤ w

theorem prod_inner {U : List V} {Δ : Cedent V} (hΔ : ∀ x ∈ Δ, Alw K x) :
    ∀ (B done : List (List V)), (∀ v ∈ B, (U ++ v).length ≤ K) → Wid K done →
      Δ.length + done.length + B.length + K + 5 ≤ Λ → U.length ≤ K →
      ∀ ρ : List (Cedent V), Dr Φ K ρ → (mk U :: Δ) ∈ ρ → (Δ ++ tm done ++ tm B) ∈ ρ →
        Ad Φ K Λ ρ (Δ ++ tm done ++ tm (B.map fun v => U ++ v)) (B.length * (6 * K + 4) + 1) := by
  intro B
  induction B with
  | nil =>
    intro done _ hd hl _ ρ h _ hm
    have : tm ([].map fun v : List V => U ++ v) = tm [] := rfl
    rw [this]
    exact ad_mono (ad_refl h hm 1) (by simp)
  | cons v B ih =>
    intro done hB hd hl hU ρ h hMU hm
    have hv : (U ++ v).length ≤ K := hB v (by simp)
    have hvK : v.length ≤ K := by simp only [List.length_append] at hv; omega
    have hB' : ∀ w ∈ B, (U ++ w).length ≤ K := fun w hw => hB w (by simp [hw])
    have wB : Wid K B := fun w hw => by
      have := hB' w hw; simp only [List.length_append] at this; omega
    set R : Cedent V := mk (U ++ v) :: (Δ ++ tm done ++ tm B) with hR
    have aR : ∀ x ∈ R, Alw K x := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact alw_mk _ hv
      · exact alw_app (alw_app hΔ (tm_alw _ hd)) (tm_alw _ wB) x hx
    have lR : R.length = Δ.length + done.length + (B.length + 1) := by
      simp [hR, tm_length]; omega
    simp only [List.length_cons] at hl
    refine ad_mono (n := 1 + ((6 * K + 2) + (1 + (B.length * (6 * K + 4) + 1)))) ?_
      (by simp only [List.length_cons]; rw [Nat.add_mul]; omega)
    refine ad_bind (wk (Δ := mk v :: R) h hm (by
        intro x hx
        simp only [List.mem_append, tm_cons, List.mem_cons] at hx
        simp only [hR, List.mem_cons, List.mem_append]
        tauto) (by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact alw_mk _ hvK
        · exact aR x hx) (by simp only [List.length_cons, lR]; omega)) fun ρ1 h1 s1 m1 => ?_
    refine ad_bind (cover_step (R := R) (R' := Δ) (t := U) (v := v) (s := U ++ v) (w := K) h1 m1
      (s1 hMU) (fun x hx => by simp [hR, hx]) (fun x hx => List.mem_append.1 hx)
      (by simp [hR]) hU hvK hv hU hvK hv aR hΔ (by rw [lR]; omega) (by omega))
      fun ρ2 h2 s2 m2 => ?_
    have wd : Wid K (done ++ [U ++ v]) := by
      intro t ht
      rcases List.mem_append.1 ht with ht | ht
      · exact hd t ht
      · simp only [List.mem_singleton] at ht; subst ht; exact hv
    have e : Δ ++ tm done ++ tm ((v :: B).map fun w => U ++ w) =
        Δ ++ tm (done ++ [U ++ v]) ++ tm (B.map fun w => U ++ w) := by simp [tm]
    rw [e]
    refine ad_bind (wk (Δ := Δ ++ tm (done ++ [U ++ v]) ++ tm B) h2 m2 (by
        intro x hx
        simp only [hR, List.mem_cons, List.mem_append] at hx
        simp only [tm_app, tm_cons, List.mem_append, List.mem_cons]
        tauto) (alw_app (alw_app hΔ (tm_alw _ wd)) (tm_alw _ wB))
        (by simp only [List.length_append, tm_length, List.length_singleton]; omega))
      fun ρ3 h3 s3 m3 => ?_
    exact ih (done ++ [U ++ v]) hB' wd
      (by simp only [List.length_append, List.length_singleton]; omega) hU ρ3 h3
      (s3 (s2 (s1 hMU))) m3

def times (A B : List (List V)) : List (List V) := A.flatMap fun U => B.map fun v => U ++ v

theorem times_length (A B : List (List V)) : (times A B).length = A.length * B.length := by
  simp [times, List.length_flatMap]

theorem prod_outer {R : Cedent V} (hR : ∀ x ∈ R, Alw K x) {B : List (List V)} (wB : Wid K B) :
    ∀ (A done : List (List V)), (∀ U ∈ A, U.length ≤ K ∧ ∀ v ∈ B, (U ++ v).length ≤ K) →
      Wid K done → done.length + A.length * (B.length + 1) + B.length + R.length + K + 6 ≤ Λ →
      ∀ ρ : List (Cedent V), Dr Φ K ρ → (tm done ++ tm A ++ R) ∈ ρ → (tm B ++ R) ∈ ρ →
        Ad Φ K Λ ρ (tm (done ++ times A B) ++ R)
          (A.length * (B.length * (6 * K + 4) + 4) + 1) := by
  intro A
  induction A with
  | nil =>
    intro done _ hd hl ρ h hm _
    have e : done ++ times [] B = done := by simp [times]
    rw [e]
    refine ad_mono (wk (Δ := tm done ++ R) h hm (by
      intro x hx; simpa [tm] using hx) (alw_app (tm_alw _ hd) hR)
      (by simp only [List.length_append, tm_length]; omega)) (by simp)
  | cons U A ih =>
    intro done hA hd hl ρ h hm hB
    obtain ⟨hU, hUB⟩ := hA U (by simp)
    have hA' : ∀ W ∈ A, W.length ≤ K ∧ ∀ v ∈ B, (W ++ v).length ≤ K := fun W hW =>
      hA W (by simp [hW])
    have wA : Wid K A := fun W hW => (hA' W hW).1
    set Δ : Cedent V := tm done ++ tm A ++ R with hΔ
    have aΔ : ∀ x ∈ Δ, Alw K x := alw_app (alw_app (tm_alw _ hd) (tm_alw _ wA)) hR
    have lΔ : Δ.length = done.length + A.length + R.length := by simp [hΔ, tm_length]; omega
    have exp : (U :: A).length * (B.length + 1) = A.length * (B.length + 1) + B.length + 1 := by
      simp only [List.length_cons]; rw [Nat.add_mul]; omega
    rw [exp] at hl
    have hmul : A.length ≤ A.length * (B.length + 1) := Nat.le_mul_of_pos_right _ (by omega)
    refine ad_mono
      (n := 1 + (1 + ((B.length * (6 * K + 4) + 1) +
        (1 + (A.length * (B.length * (6 * K + 4) + 4) + 1))))) ?_
      (by simp only [List.length_cons]; rw [Nat.add_mul]; omega)
    refine ad_bind (wk (Δ := mk U :: Δ) h hm (by
        intro x hx
        simp only [tm_cons, List.mem_append, List.mem_cons] at hx
        simp only [hΔ, List.mem_cons, List.mem_append]
        tauto) (by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact alw_mk _ hU
        · exact aΔ x hx) (by simp only [List.length_cons, lΔ]; omega)) fun ρ1 h1 s1 m1 => ?_
    refine ad_bind (wk (Δ := Δ ++ tm [] ++ tm B) h1 (s1 hB) (by
        intro x hx
        simp only [List.mem_append] at hx
        simp only [hΔ, List.mem_append]
        tauto) (alw_app (alw_app aΔ (tm_alw _ (fun t ht => by simp at ht))) (tm_alw _ wB))
        (by simp only [List.length_append, tm_length, lΔ, List.length_nil]; omega))
      fun ρ2 h2 s2 m2 => ?_
    refine ad_bind (prod_inner aΔ B [] hUB (fun t ht => by simp at ht)
      (by simp only [lΔ, List.length_nil]; omega) hU ρ2 h2 (s2 m1) m2) fun ρ3 h3 s3 m3 => ?_
    have wd : Wid K (done ++ B.map fun v => U ++ v) := by
      intro t ht
      rcases List.mem_append.1 ht with ht | ht
      · exact hd t ht
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht; exact hUB v hv
    have e : done ++ times (U :: A) B = (done ++ B.map fun v => U ++ v) ++ times A B := by
      simp [times]
    rw [e]
    refine ad_bind (wk (Δ := tm (done ++ B.map fun v => U ++ v) ++ tm A ++ R) h3 m3 (by
        intro x hx
        simp only [hΔ, List.mem_append] at hx
        simp only [tm_app, List.mem_append]
        have : x ∉ tm ([] : List (List V)) := by simp [tm]
        tauto) (alw_app (alw_app (tm_alw _ wd) (tm_alw _ wA)) hR)
        (by simp only [List.length_append, tm_length, List.length_map]; omega))
      fun ρ4 h4 s4 m4 => ?_
    exact ih _ hA' wd (by simp only [List.length_append, List.length_map]; omega) ρ4 h4 m4
      (s4 (s3 (s2 (s1 hB))))

/-- the product rule -/
theorem prod2 {ρ : List (Cedent V)} {R : Cedent V} {A B : List (List V)} (h : Dr Φ K ρ)
    (hR : ∀ x ∈ R, Alw K x) (wB : Wid K B)
    (hA : ∀ U ∈ A, U.length ≤ K ∧ ∀ v ∈ B, (U ++ v).length ≤ K)
    (h1 : (tm A ++ R) ∈ ρ) (h2 : (tm B ++ R) ∈ ρ)
    (hl : A.length * (B.length + 1) + B.length + R.length + K + 6 ≤ Λ) :
    Ad Φ K Λ ρ (tm (times A B) ++ R) (A.length * (B.length * (6 * K + 4) + 4) + 1) := by
  have := prod_outer (Φ := Φ) (Λ := Λ) hR wB A [] hA (fun t ht => by simp at ht)
    (by simpa using hl) ρ h (by simpa [tm] using h1) h2
  simpa using this

def prodT : List (List (List V)) → List (List V)
  | [] => [[]]
  | T :: Ts => times T (prodT Ts)

theorem prodT_wid {w : ℕ} : ∀ (Ts : List (List (List V))), (∀ T ∈ Ts, Wid w T) →
    Wid (w * Ts.length) (prodT Ts) := by
  intro Ts
  induction Ts with
  | nil => intro _ t ht; simp [prodT] at ht; subst ht; simp
  | cons T Ts ih =>
    intro h t ht
    simp only [prodT, times, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨U, hU, v, hv, rfl⟩ := ht
    have a := h T (by simp) U hU
    have b := ih (fun T hT => h T (by simp [hT])) v hv
    simp only [List.length_append, List.length_cons, Nat.mul_add]; omega

theorem prodT_length {M : ℕ} : ∀ (Ts : List (List (List V))), (∀ T ∈ Ts, T.length ≤ M) →
    (prodT Ts).length ≤ M ^ Ts.length := by
  intro Ts
  induction Ts with
  | nil => intro _; simp [prodT]
  | cons T Ts ih =>
    intro h
    rw [prodT, times_length, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (h T (by simp)) (ih fun T hT => h T (by simp [hT]))

/-- many-premise product rule -/
theorem prods {R : Cedent V} (hR : ∀ x ∈ R, Alw K x) {M k : ℕ} (hM : 1 ≤ M) (hK : 2 * k ≤ K)
    (hl : M * (M ^ k + 1) + M ^ k + R.length + K + 6 ≤ Λ) :
    ∀ (Ts : List (List (List V))), (∀ T ∈ Ts, Wid 2 T ∧ T.length ≤ M) → Ts.length ≤ k →
      ∀ ρ : List (Cedent V), Dr Φ K ρ → (∀ T ∈ Ts, (tm T ++ R) ∈ ρ) →
        Ad Φ K Λ ρ (tm (prodT Ts) ++ R) (Ts.length * (M * (M ^ k * (6 * K + 4) + 4) + 1) + 1) := by
  intro Ts
  induction Ts with
  | nil =>
    intro _ _ ρ h _
    have : tm (prodT ([] : List (List (List V)))) ++ R = and [] :: R := by
      simp [prodT, tm, mk]
    rw [this]
    have a0 : Alw K (and [] : PKFormula V) := by
      have := alw_and (K := K) ([] : List V) (by simp)
      simpa using this
    have : 1 ≤ M ^ k := Nat.one_le_pow _ _ hM
    refine ad_mono (ad_step h (PKStep.andI [] R (by simp))
      (gd_cons a0 hR (by omega))) (by simp)
  | cons T Ts ih =>
    intro hT hk ρ h hm
    simp only [List.length_cons] at hk
    have hT' : ∀ T ∈ Ts, Wid 2 T ∧ T.length ≤ M := fun T h => hT T (by simp [h])
    have wP : Wid (2 * Ts.length) (prodT Ts) := prodT_wid Ts fun T h => (hT' T h).1
    have lP : (prodT Ts).length ≤ M ^ k :=
      (prodT_length Ts fun T h => (hT' T h).2).trans (Nat.pow_le_pow_right hM (by omega))
    obtain ⟨wT, lT⟩ := hT T (by simp)
    refine ad_mono (n := (Ts.length * (M * (M ^ k * (6 * K + 4) + 4) + 1) + 1) +
      (M * (M ^ k * (6 * K + 4) + 4) + 1)) ?_
      (by simp only [List.length_cons]; rw [Nat.add_mul]; omega)
    refine ad_bind (ih hT' (by omega) ρ h fun T h => hm T (by simp [h])) fun ρ1 h1 s1 m1 => ?_
    have hA : ∀ U ∈ T, U.length ≤ K ∧ ∀ v ∈ prodT Ts, (U ++ v).length ≤ K := by
      intro U hU
      have := wT U hU
      refine ⟨by omega, fun v hv => ?_⟩
      have := wP v hv
      simp only [List.length_append]; omega
    have m1' := prod2 (Φ := Φ) (K := K) (Λ := Λ) (A := T) (B := prodT Ts) h1 hR
      (fun t ht => by have := wP t ht; omega) hA (s1 (hm T (by simp))) m1 (by
        have := Nat.mul_le_mul lT (Nat.add_le_add_right lP 1)
        omega)
    refine ad_mono m1' ?_
    have := Nat.mul_le_mul lT (Nat.add_le_add_right (Nat.mul_le_mul_right (6 * K + 4) lP) 4)
    omega

def Clash (Φ : Set (Cedent V)) (U v : List V) : Prop :=
  ∃ a ∈ U, ∃ b ∈ v, ([neg a, neg b] : Cedent V) ∈ Φ

theorem cut_elimV {U : List V} {R : Cedent V} (hR : ∀ x ∈ R, Alw K x) (hU : U.length ≤ K) :
    ∀ (N : List (List V)), Wid K N → (∀ v ∈ N, Clash Φ U v) →
      N.length + R.length + K + K + 3 ≤ Λ →
      ∀ ρ : List (Cedent V), Dr Φ K ρ → (tm N ++ R ++ U.map (fun v => neg v)) ∈ ρ →
        Ad Φ K Λ ρ (R ++ U.map (fun v => neg v)) (N.length * 4 + 1) := by
  intro N
  induction N with
  | nil =>
    intro _ _ _ ρ h hm
    exact ad_mono (ad_refl h (by simpa [tm] using hm) 1) (by simp)
  | cons v N ih =>
    intro wN hc hl ρ h hm
    have hv := wN v (by simp)
    have wN' : Wid K N := fun t ht => wN t (by simp [ht])
    simp only [List.length_cons] at hl
    set G : Cedent V := tm N ++ R ++ U.map (fun v => neg v) with hG
    have aG : ∀ x ∈ G, Alw K x := alw_app (alw_app (tm_alw _ wN') hR) (alw_negs U)
    have lG : G.length = N.length + R.length + U.length := by simp [hG, tm_length]; omega
    obtain ⟨a, ha, b, hb, hax⟩ := hc v (by simp)
    refine ad_mono (n := 2 + (2 + (N.length * 4 + 1))) ?_
      (by simp only [List.length_cons]; omega)
    have aVG : ∀ x ∈ v.map (fun v => neg v) ++ G, Alw K x := alw_app (alw_negs v) aG
    refine ad_bind (ad_weak (Δ := v.map (fun v => neg v) ++ G) h (Or.inr hax) (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · refine List.mem_append_right _ ?_
          exact List.mem_append_right _ (List.mem_map.2 ⟨a, ha, rfl⟩)
        · exact List.mem_append_left _ (List.mem_map.2 ⟨b, hb, rfl⟩))
        ⟨aVG, by simp only [List.length_append, List.length_map, lG]; omega⟩
        ⟨by simpa using ⟨alw_neg (K := K) a, alw_neg (K := K) b⟩, by simp; omega⟩)
      fun ρ1 h1 s1 m1 => ?_
    refine ad_bind (cut_mk (t := v) (Γ := G) h1 (s1 (by simpa [hG, tm_cons] using hm)) m1 hv aG
      (by omega)) fun ρ2 h2 s2 m2 => ?_
    exact ih wN' (fun w hw => hc w (by simp [hw])) (by omega) ρ2 h2 m2

theorem cut_elimU {R : Cedent V} (hR : ∀ x ∈ R, Alw K x) :
    ∀ (T : List (List V)), Wid K T → T.length + R.length + K + K ≤ Λ →
      ∀ ρ : List (Cedent V), Dr Φ K ρ → (tm T ++ R) ∈ ρ →
        (∀ U ∈ T, (R ++ U.map (fun v => neg v)) ∈ ρ) → Ad Φ K Λ ρ R (T.length * 3 + 1) := by
  intro T
  induction T with
  | nil =>
    intro _ _ ρ h hm _
    exact ad_mono (ad_refl h (by simpa [tm] using hm) 1) (by simp)
  | cons U T ih =>
    intro wT hl ρ h hm hn
    have hU := wT U (by simp)
    have wT' : Wid K T := fun t ht => wT t (by simp [ht])
    simp only [List.length_cons] at hl
    set G : Cedent V := tm T ++ R with hG
    have aG : ∀ x ∈ G, Alw K x := alw_app (tm_alw _ wT') hR
    have lG : G.length = T.length + R.length := by simp [hG, tm_length]
    refine ad_mono (n := 1 + (2 + (T.length * 3 + 1))) ?_ (by simp only [List.length_cons]; omega)
    refine ad_bind (wk (Δ := U.map (fun v => neg v) ++ G) h (hn U (by simp)) (by
        intro x hx
        simp only [hG, List.mem_append] at hx ⊢
        tauto) (alw_app (alw_negs U) aG)
        (by simp only [List.length_append, List.length_map, lG]; omega)) fun ρ1 h1 s1 m1 => ?_
    refine ad_bind (cut_mk (t := U) (Γ := G) h1 (s1 (by simpa [hG, tm_cons] using hm)) m1 hU aG
      (by omega)) fun ρ2 h2 s2 m2 => ?_
    exact ih wT' (by omega) ρ2 h2 m2 fun W hW => s2 (s1 (hn W (by simp [hW])))

theorem cut_den {R : Cedent V} (hR : ∀ x ∈ R, Alw K x) {N : List (List V)} (wN : Wid K N)
    {Mt Mn : ℕ} (hNl : N.length ≤ Mn) (hl : Mn + Mt + R.length + K + K + 3 ≤ Λ) :
    ∀ (T : List (List V)), Wid K T → (∀ U ∈ T, ∀ v ∈ N, Clash Φ U v) →
      ∀ ρ : List (Cedent V), Dr Φ K ρ → (tm N ++ R) ∈ ρ →
        ∃ E : List (Cedent V), Dr Φ K (ρ ++ E) ∧
          (∀ U ∈ T, (R ++ U.map (fun v => neg v)) ∈ ρ ++ E) ∧
          E.length ≤ T.length * (Mn * 4 + 2) ∧ ∀ Δ ∈ E, Δ.length ≤ Λ := by
  intro T
  induction T with
  | nil => intro _ _ ρ h _; exact ⟨[], by simpa using h, by simp, by simp, by simp⟩
  | cons U T ih =>
    intro wT hc ρ h hm
    have hU := wT U (by simp)
    have a1 : Ad Φ K Λ ρ (R ++ U.map (fun v => neg v)) (1 + (N.length * 4 + 1)) := by
      refine ad_bind (wk (Δ := tm N ++ R ++ U.map (fun v => neg v)) h hm
        (List.subset_append_left _ _) (alw_app (alw_app (tm_alw _ wN) hR) (alw_negs U))
        (by simp only [List.length_append, tm_length, List.length_map]; omega))
        fun ρ1 h1 s1 m1 => ?_
      exact cut_elimV hR hU N wN (hc U (by simp)) (by omega) ρ1 h1 m1
    obtain ⟨E1, b1, b2, b3, b4⟩ := a1
    obtain ⟨E2, c1, c2, c3, c4⟩ := ih (fun t ht => wT t (by simp [ht]))
      (fun W hW => hc W (by simp [hW])) (ρ ++ E1) b1 (List.mem_append_left _ hm)
    refine ⟨E1 ++ E2, by simpa [List.append_assoc] using c1, ?_, ?_, ?_⟩
    · intro W hW
      rcases List.mem_cons.1 hW with rfl | hW
      · rw [← List.append_assoc]; exact List.mem_append_left _ b2
      · simpa [List.append_assoc] using c2 W hW
    · simp only [List.length_append, List.length_cons]
      rw [Nat.add_mul]; omega
    · intro Δ hΔ
      rcases List.mem_append.1 hΔ with h | h
      · exact b4 _ h
      · exact c4 _ h

/-- the cut rule for term lists whose terms clash pairwise -/
theorem cut_terms {ρ : List (Cedent V)} {R : Cedent V} {T N : List (List V)} (h : Dr Φ K ρ)
    (hR : ∀ x ∈ R, Alw K x) (wT : Wid K T) (wN : Wid K N) (hc : ∀ U ∈ T, ∀ v ∈ N, Clash Φ U v)
    (h1 : (tm T ++ R) ∈ ρ) (h2 : (tm N ++ R) ∈ ρ) {Mt Mn : ℕ} (hT : T.length ≤ Mt)
    (hN : N.length ≤ Mn) (hl : Mn + Mt + R.length + K + K + 3 ≤ Λ) :
    Ad Φ K Λ ρ R (Mt * (Mn * 4 + 5) + 1) := by
  obtain ⟨E, a1, a2, a3, a4⟩ := cut_den (Φ := Φ) hR wN (Mt := Mt) hN hl T wT hc ρ h h2
  obtain ⟨F, b1, b2, b3, b4⟩ := cut_elimU (Φ := Φ) (Λ := Λ) hR T wT (by omega) (ρ ++ E) a1
    (List.mem_append_left _ h1) a2
  refine ⟨E ++ F, by simpa [List.append_assoc] using b1, by simpa [List.append_assoc] using b2,
    ?_, ?_⟩
  · have x1 := Nat.mul_le_mul_right (Mn * 4 + 2) hT
    have x2 : Mt * (Mn * 4 + 5) = Mt * (Mn * 4 + 2) + Mt * 3 := by
      rw [← Nat.mul_add]
    simp only [List.length_append]; omega
  · intro Δ hΔ
    rcases List.mem_append.1 hΔ with h | h
    · exact a4 _ h
    · exact b4 _ h

end RefWPHP.Dev.R
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.Basic

open PKFormula

end RefWPHP.Dev.Basic

namespace RefWPHP.Dev.Basic
open PKFormula

end RefWPHP.Dev.Basic

namespace RefWPHP.Dev.Basic
open PKFormula

end RefWPHP.Dev.Basic
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.Size
open PKFormula RefWPHP.Dev.Basic

theorem size_or {V : Type} (l : List (PKFormula V)) : size (or l) = (l.map size).sum + 1 := by
  simp [size, List.attach_map_val]

theorem size_and {V : Type} (l : List (PKFormula V)) : size (and l) = (l.map size).sum + 1 := by
  simp [size, List.attach_map_val]

theorem derivSize_append {V : Type} (ρ E : List (Cedent V)) :
    derivSize (ρ ++ E) = derivSize ρ + derivSize E := by
  simp [derivSize]

end RefWPHP.Dev.Size
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.Form
open PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Size

variable {V W : Type}

theorem dual_and (l : List (PKFormula V)) : dual (and l) = or (l.map dual) := by
  simp [dual, List.attach_map_val]
theorem dual_or (l : List (PKFormula V)) : dual (or l) = and (l.map dual) := by
  simp [dual, List.attach_map_val]
theorem dual_pos (v : V) : dual (pos v : PKFormula V) = neg v := by simp [dual]
theorem dual_neg (v : V) : dual (neg v : PKFormula V) = pos v := by simp [dual]

theorem depth_and (l : List (PKFormula V)) : depth (and l) = (l.map depth).foldr max 0 + 1 := by
  simp [depth, List.attach_map_val]
theorem depth_or (l : List (PKFormula V)) : depth (or l) = (l.map depth).foldr max 0 + 1 := by
  simp [depth, List.attach_map_val]


theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem foldr_max_le {l : List ℕ} {d : ℕ} (h : ∀ x ∈ l, x ≤ d) : l.foldr max 0 ≤ d := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem depth_or_le' (l : List (PKFormula V)) (d : ℕ) (h : ∀ φ ∈ l, depth φ ≤ d) :
    depth (or l) ≤ d + 1 := by
  rw [depth_or]
  have := foldr_max_le (l := l.map depth) (d := d) (by
    intro x hx; simp only [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact h a ha)
  omega

theorem depth_lt_and {l : List (PKFormula V)} {ψ : PKFormula V} (h : ψ ∈ l) :
    depth ψ + 1 ≤ depth (and l) := by
  rw [depth_and]
  have := le_foldr_max (l := l.map depth) (x := depth ψ) (List.mem_map.2 ⟨ψ, h, rfl⟩)
  omega

theorem depth_lt_or {l : List (PKFormula V)} {ψ : PKFormula V} (h : ψ ∈ l) :
    depth ψ + 1 ≤ depth (or l) := by
  rw [depth_or]
  have := le_foldr_max (l := l.map depth) (x := depth ψ) (List.mem_map.2 ⟨ψ, h, rfl⟩)
  omega

end RefWPHP.Dev.Form
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.Gadget
open PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Size RefWPHP.Dev.Form

variable {V : Type}

end RefWPHP.Dev.Gadget
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.Calc
open PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Size RefWPHP.Dev.Form RefWPHP.Dev.Gadget

variable {V : Type} {Φ : Set (Cedent V)} {N : ℕ}

end RefWPHP.Dev.Calc
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.SigmaSize
open PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Size

section
variable {n m : ℕ} {φ : Fin m → Finset (Lit n)} {L D : ℕ}

end

end RefWPHP.Dev.SigmaSize
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.L31
open PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Size RefWPHP.Dev.Form RefWPHP.Dev.Gadget
  RefWPHP.Dev.Calc RefWPHP.Dev.SigmaSize

section blocks
variable {X : Type} {D W s : ℕ} {B : Fin (s + 1)} {root other : X} {grid : Fin D → Fin W → X}

theorem atBlock_root (h : B.val = s) : atBlock D W s B root grid other = root := by
  simp [atBlock, h]

theorem atBlock_grid (h : B.val ≠ s) {k : Fin D} {b : Fin W} (hg : gridOf D W B.val = some (k, b)) :
    atBlock D W s B root grid other = grid k b := by
  simp [atBlock, h, hg]

theorem atBlock_other (h : B.val ≠ s) (hg : gridOf D W B.val = none) :
    atBlock D W s B root grid other = other := by
  simp [atBlock, h, hg]

theorem block_cases (D W s : ℕ) (B : Fin (s + 1)) :
    B.val = s ∨ (B.val ≠ s ∧ ∃ k b, gridOf D W B.val = some (k, b)) ∨
      (B.val ≠ s ∧ gridOf D W B.val = none) := by
  by_cases h : B.val = s
  · exact Or.inl h
  · cases hg : gridOf D W B.val with
    | none => exact Or.inr (Or.inr ⟨h, rfl⟩)
    | some p => exact Or.inr (Or.inl ⟨h, p.1, p.2, rfl⟩)

theorem gridOf_val {D W j : ℕ} {k : Fin D} {b : Fin W} (h : gridOf D W j = some (k, b)) :
    j = gridIndex D W k b ∧ j < D * W := by
  unfold gridOf at h
  split_ifs at h with hj
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hW : 0 < W := Nat.pos_of_ne_zero (by rintro rfl; simp at hj)
  have hD : 0 < D := Nat.pos_of_ne_zero (by rintro rfl; simp at hj)
  have hq : j / W < D := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have k1 : k.val = D - 1 - j / W := by rw [← h1]
  have b1 : b.val = j % W := by rw [← h2]
  refine ⟨?_, hj⟩
  unfold gridIndex
  have : D - 1 - k.val = j / W := by omega
  rw [this, b1]
  exact (Nat.div_add_mod' j W).symm

theorem gridIndex_lt {D W : ℕ} (k : Fin D) (b : Fin W) : gridIndex D W k b < D * W := by
  unfold gridIndex
  have h1 : D - 1 - k.val + 1 ≤ D := by have := k.isLt; omega
  calc (D - 1 - k.val) * W + b.val < (D - 1 - k.val) * W + W := by have := b.isLt; omega
    _ = (D - 1 - k.val + 1) * W := by ring
    _ ≤ D * W := Nat.mul_le_mul_right _ h1

theorem gridOf_gridIndex {D W : ℕ} (k : Fin D) (b : Fin W) :
    gridOf D W (gridIndex D W k b) = some (k, b) := by
  have hlt := gridIndex_lt k b
  have hW : 0 < W := lt_of_le_of_lt (Nat.zero_le _) b.isLt
  unfold gridOf
  rw [dif_pos hlt]
  have hq : gridIndex D W k b / W = D - 1 - k.val := by
    unfold gridIndex
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt b.isLt, Nat.zero_add]
  have hm : gridIndex D W k b % W = b.val := by
    unfold gridIndex
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
  simp only [Option.some.injEq, Prod.mk.injEq]
  have := k.isLt
  constructor
  · apply Fin.ext; simp only [hq]; omega
  · apply Fin.ext; simp only [hm]

end blocks

section main
variable {n m : ℕ} {φ : Fin m → Finset (Lit n)} {L D : ℕ}

def prem (side : Bool) (st : RStep n m L) : Option (Fin L) := if side then st.left? else st.right?

def rootChild (π : LayeredRef φ L D) (side : Bool) : Fin L :=
  if side then π.rootLeft else π.rootRight

theorem prem_some {side : Bool} {st : RStep n m L} {p : Fin L} (h : prem side st = some p) :
    ∃ i l r, st = RStep.res i l r ∧ p = (if side then l else r) := by
  cases st with
  | ax A => cases side <;> simp [prem, RStep.left?, RStep.right?] at h
  | res i l r =>
    refine ⟨i, l, r, rfl, ?_⟩
    cases side <;> simp [prem, RStep.left?, RStep.right?] at h ⊢ <;> exact h.symm

/-- Facts about the premise of a derived clause. -/
theorem prem_facts (π : LayeredRef φ L D) (side : Bool) (k : Fin D) (C p : Fin L)
    (hC : π.used k C = true) (hp : prem side (π.step k C) = some p) :
    ∃ (h : k.val + 1 < D) (j : Fin n), π.used ⟨k.val + 1, h⟩ p = true ∧
      (π.step k C).pivot? = some j ∧
      (π.clause ⟨k.val + 1, h⟩ p).erase (j, side) ⊆ π.clause k C := by
  obtain ⟨i, l, r, hst, hpe⟩ := prem_some hp
  obtain ⟨h, hl, hr, hsub⟩ := π.res_ok k C i l r hC hst
  refine ⟨h, i, ?_, by simp [hst, RStep.pivot?], ?_⟩
  · cases side <;> simp at hpe <;> subst hpe <;> assumption
  · cases side <;> simp at hpe <;> subst hpe
    · exact Finset.union_subset_right hsub
    · exact Finset.union_subset_left hsub

variable (π : LayeredRef φ L D) {W N : ℕ}

variable {π}


end main
end RefWPHP.Dev.L31
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.L31
open PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Size RefWPHP.Dev.Form RefWPHP.Dev.Gadget
  RefWPHP.Dev.Calc RefWPHP.Dev.SigmaSize

variable {n m : ℕ} {φ : Fin m → Finset (Lit n)} {L D W N : ℕ}

variable {π : LayeredRef φ L D}

end RefWPHP.Dev.L31
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.L31
open PKFormula RefVar RefWPHP.Dev.Basic RefWPHP.Dev.Size RefWPHP.Dev.Form RefWPHP.Dev.Gadget
  RefWPHP.Dev.Calc RefWPHP.Dev.SigmaSize

variable {n m : ℕ} {φ : Fin m → Finset (Lit n)} {L D W N : ℕ}

theorem root_used (π : LayeredRef φ L D) (side : Bool) :
    π.used ⟨0, π.pos_depth⟩ (rootChild π side) = true := by
  cases side
  · exact π.root_ok.2.1
  · exact π.root_ok.1

theorem atBlock_ind {X : Type} (P : X → Prop) (D W s : ℕ) (B : Fin (s + 1)) (root : X)
    (grid : Fin D → Fin W → X) (other : X) (h1 : P root) (h2 : ∀ k b, P (grid k b))
    (h3 : P other) : P (atBlock D W s B root grid other) := by
  unfold atBlock
  split_ifs
  · exact h1
  · cases gridOf D W B.val with
    | none => exact h3
    | some p => exact h2 p.1 p.2

/-- The pointer variable on side `side`. -/
def ptr {s : ℕ} (side : Bool) (B B' : Fin (s + 1)) : RefVar n m s :=
  if side then lpoint B B' else rpoint B B'

variable {s : ℕ}

variable {π : LayeredRef φ L D}

end RefWPHP.Dev.L31
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.R3
open PKFormula RefWPHP.Supplement RefWPHP.Dev.R RefWPHP.Dev.L31

section
variable {n m : ℕ} {φ : Fin m → Finset (Lit n)} {L D : ℕ} (π : LayeredRef φ L D) (s : ℕ)

abbrev Vr (L W : ℕ) : Type := Fin L × Fin W

def cst {L W : ℕ} (t pol : Bool) : List (List (Vr L W)) := if t = pol then [[]] else []

def gr {L W : ℕ} (P : Fin L → Bool) (pol : Bool) (b : Fin W) : List (List (Vr L W)) :=
  ((List.finRange L).filter fun C => P C == pol).map fun C => [(C, b)]

def pr {L W : ℕ} (G : Fin L × Fin L → Bool) (pol : Bool) (b c : Fin W) : List (List (Vr L W)) :=
  (((List.finRange L ×ˢ List.finRange L)).filter fun p => G p == pol).map
    fun p => [(p.1, b), (p.2, c)]

def Pder (k : Fin D) (C : Fin L) : Bool := π.used k C && (π.step k C).pivot?.isSome
def Pwk (k : Fin D) (A : Fin m) (C : Fin L) : Bool :=
  π.used k C && decide (π.step k C = RStep.ax A)
def Plit (k : Fin D) (ℓ : Lit n) (C : Fin L) : Bool := π.used k C && decide (ℓ ∈ π.clause k C)
def Pres (k : Fin D) (i : Fin n) (C : Fin L) : Bool :=
  π.used k C && decide ((π.step k C).pivot? = some i)
def Gp (side : Bool) (k : Fin D) (p : Fin L × Fin L) : Bool :=
  π.used k p.1 && decide (prem side (π.step k p.1) = some p.2)

def tgrid (root : Bool → List (List (Vr L (s / D)))) (P : Fin D → Fin L → Bool) (pol : Bool)
    (B : Fin (s + 1)) : List (List (Vr L (s / D))) :=
  atBlock D (s / D) s B (root pol) (fun k b => gr (P k) pol b) (cst false pol)

def tptr (side pol : Bool) (B B' : Fin (s + 1)) : List (List (Vr L (s / D))) :=
  atBlock D (s / D) s B
    (atBlock D (s / D) s B' (cst false pol)
      (fun k' c => if k'.val = 0 then gr (fun C => decide (C = rootChild π side)) pol c
        else cst false pol) (cst false pol))
    (fun k b => atBlock D (s / D) s B' (cst false pol)
      (fun k' c => if k'.val = k.val + 1 then pr (Gp π side k) pol b c else cst false pol)
      (cst false pol))
    (cst false pol)

def tau (pol : Bool) : RefVar n m s → List (List (Vr L (s / D)))
  | .enable B => tgrid s (cst true) π.used pol B
  | .derived B => tgrid s (cst true) (Pder π) pol B
  | .weak B A => tgrid s (cst false) (fun k => Pwk π k A) pol B
  | .lit B ℓ => tgrid s (cst false) (fun k => Plit π k ℓ) pol B
  | .res B i => tgrid s (cst (decide (i = π.rootPivot))) (fun k => Pres π k i) pol B
  | .lpoint B B' => tptr π s true pol B B'
  | .rpoint B B' => tptr π s false pol B B'

theorem tau_ptr (side pol : Bool) (B B' : Fin (s + 1)) :
    tau π s pol (ptr side B B') = tptr π s side pol B B' := by cases side <;> rfl

variable {π s}

/-! ### shapes -/

def Small (L : ℕ) {W : ℕ} (T : List (List (Vr L W))) : Prop := Wid 2 T ∧ T.length ≤ L * L

theorem le_sq (hL : 1 ≤ L) : L ≤ L * L := Nat.le_mul_self L

theorem small_cst {W : ℕ} (hL : 1 ≤ L) (t pol : Bool) : Small L (cst t pol : List (List (Vr L W))) := by
  have : 1 ≤ L * L := hL.trans (le_sq hL)
  unfold cst Small Wid
  split_ifs <;> simp <;> omega

theorem small_gr {W : ℕ} (hL : 1 ≤ L) (P : Fin L → Bool) (pol : Bool) (b : Fin W) :
    Small L (gr P pol b) := by
  constructor
  · intro t ht; obtain ⟨C, _, rfl⟩ := List.mem_map.1 ht; simp
  · simp only [gr, List.length_map]
    exact (List.length_filter_le _ _).trans (by simpa using le_sq hL)

theorem small_pr {W : ℕ} (G : Fin L × Fin L → Bool) (pol : Bool) (b c : Fin W) :
    Small L (pr G pol b c) := by
  constructor
  · intro t ht; obtain ⟨C, _, rfl⟩ := List.mem_map.1 ht; simp
  · simp only [pr, List.length_map]
    exact (List.length_filter_le _ _).trans (by simp [List.length_product])

theorem small_tau (hL : 1 ≤ L) (pol : Bool) (x : RefVar n m s) : Small L (tau π s pol x) := by
  have g : ∀ (r : Bool → List (List (Vr L (s / D)))) (P : Fin D → Fin L → Bool) (B : Fin (s + 1)),
      Small L (r pol) → Small L (tgrid s r P pol B) := fun r P B hr =>
    atBlock_ind _ _ _ _ _ _ _ _ hr (fun _ _ => small_gr hL _ _ _) (small_cst hL _ _)
  have p : ∀ (side : Bool) (B B' : Fin (s + 1)), Small L (tptr π s side pol B B') := by
    intro side B B'
    refine atBlock_ind _ _ _ _ _ _ _ _ ?_ (fun k b => ?_) (small_cst hL _ _)
    · refine atBlock_ind _ _ _ _ _ _ _ _ (small_cst hL _ _) (fun k c => ?_) (small_cst hL _ _)
      split_ifs
      exacts [small_gr hL _ _ _, small_cst hL _ _]
    · refine atBlock_ind _ _ _ _ _ _ _ _ (small_cst hL _ _) (fun k c => ?_) (small_cst hL _ _)
      split_ifs
      exacts [small_pr _ _ _ _, small_cst hL _ _]
  cases x
  case lpoint => exact p _ _ _
  case rpoint => exact p _ _ _
  all_goals exact g _ _ _ (small_cst hL _ _)

/-! ### condition (iv) -/

theorem php2 {L W : ℕ} {C C' : Fin L} (h : C ≠ C') (b : Fin W) :
    ([neg (C, b), neg (C', b)] : Cedent (Vr L W)) ∈ ontoPhpCNF L W :=
  Or.inl (Or.inr ⟨C, C', b, h, rfl⟩)

def Opp (L : ℕ) {W : ℕ} (T N : List (List (Vr L W))) : Prop :=
  ∀ U ∈ T, ∀ v ∈ N, Clash (ontoPhpCNF L W) U v

theorem opp_cst {W : ℕ} (t : Bool) :
    Opp L (cst t true : List (List (Vr L W))) (cst t false) := by
  intro U hU v hv
  cases t <;> simp [cst] at hU hv

theorem opp_gr {W : ℕ} (P : Fin L → Bool) (b : Fin W) : Opp L (gr P true b) (gr P false b) := by
  intro U hU v hv
  obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hU
  obtain ⟨C', hC', rfl⟩ := List.mem_map.1 hv
  have h1 := (List.mem_filter.1 hC).2
  have h2 := (List.mem_filter.1 hC').2
  simp only [beq_iff_eq] at h1 h2
  have : C ≠ C' := by rintro rfl; rw [h1] at h2; exact Bool.noConfusion h2
  exact ⟨(C, b), by simp, (C', b), by simp, php2 this b⟩

theorem opp_pr {W : ℕ} (G : Fin L × Fin L → Bool) (b c : Fin W) :
    Opp L (pr G true b c) (pr G false b c) := by
  intro U hU v hv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hU
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hv
  have h1 := (List.mem_filter.1 hp).2
  have h2 := (List.mem_filter.1 hq).2
  simp only [beq_iff_eq] at h1 h2
  by_cases h : p.1 = q.1
  · have : p.2 ≠ q.2 := by
      intro h'
      have : p = q := Prod.ext h h'
      rw [this, h2] at h1; exact Bool.noConfusion h1
    exact ⟨(p.2, c), by simp, (q.2, c), by simp, php2 this c⟩
  · exact ⟨(p.1, b), by simp, (q.1, b), by simp, php2 h b⟩

theorem opp_tau (x : RefVar n m s) : Opp L (tau π s true x) (tau π s false x) := by
  have key : ∀ {X : Type} (R : X → X → Prop) (B : Fin (s + 1)) (r r' : X) (g g' : Fin D → Fin (s / D) → X)
      (o o' : X), R r r' → (∀ k b, R (g k b) (g' k b)) → R o o' →
      R (atBlock D (s / D) s B r g o) (atBlock D (s / D) s B r' g' o') := by
    intro X R B r r' g g' o o' h1 h2 h3
    unfold atBlock
    split_ifs
    · exact h1
    · cases gridOf D (s / D) B.val with
      | none => exact h3
      | some p => exact h2 p.1 p.2
  have g : ∀ (r : Bool → List (List (Vr L (s / D)))) (P : Fin D → Fin L → Bool) (B : Fin (s + 1)),
      Opp L (r true) (r false) → Opp L (tgrid s r P true B) (tgrid s r P false B) := fun r P B hr =>
    key (Opp L) B _ _ _ _ _ _ hr (fun _ _ => opp_gr _ _) (opp_cst _)
  have p : ∀ (side : Bool) (B B' : Fin (s + 1)),
      Opp L (tptr π s side true B B') (tptr π s side false B B') := by
    intro side B B'
    refine key (Opp L) B _ _ _ _ _ _ ?_ (fun k b => ?_) (opp_cst _)
    · refine key (Opp L) B' _ _ _ _ _ _ (opp_cst _) (fun k c => ?_) (opp_cst _)
      split_ifs
      exacts [opp_gr _ _, opp_cst _]
    · refine key (Opp L) B' _ _ _ _ _ _ (opp_cst _) (fun k' c => ?_) (opp_cst _)
      split_ifs
      exacts [opp_pr _ _ _, opp_cst _]
  cases x
  case lpoint => exact p _ _ _
  case rpoint => exact p _ _ _
  all_goals exact g _ _ _ (opp_cst _)

theorem opp_symm {W : ℕ} {T N : List (List (Vr L W))} (h : Opp L T N) : Opp L N T := by
  intro v hv U hU
  obtain ⟨a, ha, b, hb, hax⟩ := h U hU v hv
  refine ⟨b, hb, a, ha, ?_⟩
  rcases hax with h1 | ⟨j, hj⟩
  · rcases h1 with ⟨i, hi⟩ | ⟨i, i', j, hne, he⟩
    · have : (neg a : PKFormula (Vr L W)) ∈ (List.finRange W).map fun j => pos (i, j) := by
        rw [← hi]; simp
      obtain ⟨_, _, h⟩ := List.mem_map.1 this
      cases h
    · simp only [List.cons.injEq, neg.injEq, and_true] at he
      obtain ⟨rfl, rfl⟩ := he
      exact php2 hne.symm j
  · have : (neg a : PKFormula (Vr L W)) ∈ (List.finRange L).map fun i => pos (i, j) := by
      rw [← hj]; simp
    obtain ⟨_, _, h⟩ := List.mem_map.1 this
    cases h

/-! ### the onto and totality cedents -/

def ones {L W : ℕ} (b : Fin W) : List (List (Vr L W)) :=
  (List.finRange L).map fun C => [(C, b)]

def tot {L W : ℕ} (C : Fin L) : List (List (Vr L W)) :=
  (List.finRange W).map fun c => [(C, c)]

def Ax (L : ℕ) {W : ℕ} (B : List (List (Vr L W))) : Prop :=
  Wid 1 B ∧ B.length ≤ L ∧ tm B ∈ ontoPhpCNF L W

theorem ax_ones {L W : ℕ} (b : Fin W) : Ax L (ones b) := by
  refine ⟨fun t ht => ?_, by simp [ones], Or.inr ⟨b, ?_⟩⟩
  · obtain ⟨C, _, rfl⟩ := List.mem_map.1 ht; simp
  · simp [tm, ones, mk, Function.comp_def]

theorem ax_tot {L W : ℕ} (hW : W ≤ L) (C : Fin L) : Ax L (tot (W := W) C) := by
  refine ⟨fun t ht => ?_, by simpa [tot] using hW, Or.inl (Or.inl ⟨C, ?_⟩)⟩
  · obtain ⟨c, _, rfl⟩ := List.mem_map.1 ht; simp
  · simp [tm, tot, mk, Function.comp_def]

/-! ### shrinking a cedent into a target -/

section
variable {W K Λ : ℕ} {Φ : Set (Cedent (Vr L W))}

/-- eliminate the term `a` using the (derivable) term list `B`. -/
theorem elim_one {a : List (Vr L W)} {R : Cedent (Vr L W)} (hR : ∀ x ∈ R, Alw K x) (hK : 2 ≤ K)
    (ha : a.length ≤ 1) (hl : R.length + L + K + 6 ≤ Λ) :
    ∀ (B : List (List (Vr L W))), Wid 1 B → B.length ≤ L →
      (∀ v ∈ B, ∃ t : List (Vr L W), mk t ∈ R ∧ t.length ≤ 2 ∧ ∀ x ∈ t, x ∈ a ∨ x ∈ v) →
      ∀ ρ : List (Cedent (Vr L W)), Dr Φ K ρ → (tm B ++ R) ∈ ρ → (mk a :: R) ∈ ρ →
        Ad Φ K Λ ρ R (B.length * (6 * K + 3) + 1) := by
  intro B
  induction B with
  | nil =>
    intro _ _ _ ρ h hm _
    exact ad_mono (ad_refl h (by simpa [tm] using hm) 1) (by simp)
  | cons v B ih =>
    intro wB hB hs ρ h hm hma
    have hv := wB v (by simp)
    have wB' : Wid 1 B := fun t ht => wB t (by simp [ht])
    have wBK : Wid K B := fun t ht => (wB' t ht).trans (by omega)
    simp only [List.length_cons] at hB
    obtain ⟨t, htR, ht2, hsub⟩ := hs v (by simp)
    set R1 : Cedent (Vr L W) := tm B ++ R with hR1
    have aR1 : ∀ x ∈ R1, Alw K x := alw_app (tm_alw _ wBK) hR
    have lR1 : R1.length = B.length + R.length := by simp [hR1, tm_length]
    have htR1 : mk t ∈ R1 := List.mem_append_right _ htR
    refine ad_mono (n := (6 * K + 2) + (B.length * (6 * K + 3) + 1)) ?_
      (by simp only [List.length_cons]; rw [Nat.add_mul]; omega)
    refine ad_bind (cover_step (R := R1) (R' := R) (t := a) (v := v) (s := t) (w := K) h
      (by simpa [hR1, tm_cons] using hm) hma (List.subset_append_right _ _) hsub htR1
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) aR1 hR
      (by omega) (by omega)) fun ρ1 h1 s1 m1 => ?_
    exact ih wB' (by omega) (fun w hw => hs w (by simp [hw])) ρ1 h1 m1 (s1 hma)

/-- every term of `T` is either in the target or can be eliminated by an axiom. -/
def Good (L : ℕ) {W : ℕ} (G : Cedent (Vr L W)) (a : List (Vr L W)) : Prop :=
  mk a ∈ G ∨ ∃ B : List (List (Vr L W)), Ax L B ∧
    ∀ v ∈ B, ∃ t : List (Vr L W), mk t ∈ G ∧ t.length ≤ 2 ∧ ∀ x ∈ t, x ∈ a ∨ x ∈ v

theorem elim_loop {G : Cedent (Vr L W)} (hG : ∀ x ∈ G, Alw K x) (hK : 2 ≤ K)
    (hl : G.length + L + L + K + 8 ≤ Λ) :
    ∀ (T : List (List (Vr L W))), Wid 1 T → T.length ≤ L → (∀ a ∈ T, Good L G a) →
      ∀ ρ : List (Cedent (Vr L W)), Dr (ontoPhpCNF L W) K ρ → (tm T ++ G) ∈ ρ →
        Ad (ontoPhpCNF L W) K Λ ρ G (T.length * (L * (6 * K + 3) + 4) + 1) := by
  intro T
  induction T with
  | nil =>
    intro _ _ _ ρ h hm
    exact ad_mono (ad_refl h (by simpa [tm] using hm) 1) (by simp)
  | cons a T ih =>
    intro wT hT hg ρ h hm
    have ha := wT a (by simp)
    have wT' : Wid 1 T := fun t ht => wT t (by simp [ht])
    have wTK : Wid K T := fun t ht => (wT' t ht).trans (by omega)
    simp only [List.length_cons] at hT
    set R : Cedent (Vr L W) := tm T ++ G with hR
    have aR : ∀ x ∈ R, Alw K x := alw_app (tm_alw _ wTK) hG
    have lR : R.length = T.length + G.length := by simp [hR, tm_length]
    have hrec : ∀ ρ' : List (Cedent (Vr L W)), Dr (ontoPhpCNF L W) K ρ' → R ∈ ρ' →
        Ad (ontoPhpCNF L W) K Λ ρ' G (T.length * (L * (6 * K + 3) + 4) + 1) := fun ρ' h' m' =>
      ih wT' (by omega) (fun b hb => hg b (by simp [hb])) ρ' h' m'
    have hm' : (mk a :: R) ∈ ρ := by simpa [hR, tm_cons] using hm
    refine ad_mono (n := (L * (6 * K + 3) + 4) + (T.length * (L * (6 * K + 3) + 4) + 1)) ?_
      (by simp only [List.length_cons]; rw [Nat.add_mul]; omega)
    refine ad_bind ?_ fun ρ' h' _ m' => hrec ρ' h' m'
    rcases hg a (by simp) with hin | ⟨B, ⟨wB, lB, hax⟩, hs⟩
    · refine ad_mono (wk (Δ := R) h hm' (by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_append_right _ hin
        · exact hx) aR (by omega)) (by omega)
    · have wBK : Wid K B := fun t ht => (wB t ht).trans (by omega)
      have aBR : ∀ x ∈ tm B ++ R, Alw K x := alw_app (tm_alw _ wBK) aR
      refine ad_mono (n := 2 + (B.length * (6 * K + 3) + 1)) ?_ (by
        have := Nat.mul_le_mul_right (6 * K + 3) lB
        omega)
      refine ad_bind (ad_weak (Δ := tm B ++ R) h (Or.inr hax) (List.subset_append_left _ _)
        ⟨aBR, by simp only [List.length_append, tm_length]; omega⟩
        ⟨tm_alw _ wBK, by rw [tm_length]; omega⟩) fun ρ1 h1 s1 m1 => ?_
      refine elim_one (Φ := ontoPhpCNF L W) aR hK ha (by omega) B wB lB (fun v hv => ?_) ρ1 h1 m1
        (s1 hm')
      obtain ⟨t, ht, h2, h3⟩ := hs v hv
      exact ⟨t, List.mem_append_right _ ht, h2, h3⟩

/-- derive `G` from an axiom cedent `T`. -/
theorem from_ax {G : Cedent (Vr L W)} (hG : ∀ x ∈ G, Alw K x) (hK : 2 ≤ K)
    (hl : G.length + L + L + K + 8 ≤ Λ) {T : List (List (Vr L W))} (hT : Ax L T)
    (hg : ∀ a ∈ T, Good L G a) {ρ : List (Cedent (Vr L W))} (h : Dr (ontoPhpCNF L W) K ρ) :
    Ad (ontoPhpCNF L W) K Λ ρ G (L * (L * (6 * K + 3) + 4) + 3) := by
  obtain ⟨wT, lT, hax⟩ := hT
  have wTK : Wid K T := fun t ht => (wT t ht).trans (by omega)
  refine ad_mono (n := 2 + (T.length * (L * (6 * K + 3) + 4) + 1)) ?_ (by
    have := Nat.mul_le_mul_right (L * (6 * K + 3) + 4) lT
    omega)
  refine ad_bind (ad_weak (Δ := tm T ++ G) h (Or.inr hax) (List.subset_append_left _ _)
    ⟨alw_app (tm_alw _ wTK) hG, by simp only [List.length_append, tm_length]; omega⟩
    ⟨tm_alw _ wTK, by rw [tm_length]; omega⟩) fun ρ1 h1 _ m1 => ?_
  exact elim_loop hG hK hl T wT lT hg ρ1 h1 m1

/-- a target containing `⊤`. -/
theorem from_top {G : Cedent (Vr L W)} (hG : ∀ x ∈ G, Alw K x) (hl : G.length + 1 ≤ Λ)
    (ht : (and [] : PKFormula (Vr L W)) ∈ G) {ρ : List (Cedent (Vr L W))}
    (h : Dr Φ K ρ) : Ad Φ K Λ ρ G 2 := by
  have a0 : Alw K (and [] : PKFormula (Vr L W)) := by
    simpa using alw_and (K := K) ([] : List (Vr L W)) (by simp)
  refine ad_bind (n := 1) (m := 1) (ad_step h (PKStep.andI [] [] (by simp))
    (gd_cons a0 (by simp) (by simp; omega))) fun ρ1 h1 _ m1 => ?_
  exact wk h1 m1 (by simpa using ht) hG (by omega)

end

end

end RefWPHP.Dev.R3
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.R4
open PKFormula RefWPHP.Supplement RefWPHP.Dev.R RefWPHP.Dev.R3 RefWPHP.Dev.L31

section
variable {n m : ℕ} {φ : Fin m → Finset (Lit n)} {L D : ℕ} {π : LayeredRef φ L D} {s : ℕ}

/-! ### evaluating `tau` on blocks -/

theorem tg_root {r : Bool → List (List (Vr L (s / D)))} {P : Fin D → Fin L → Bool} {pol : Bool}
    {B : Fin (s + 1)} (h : B.val = s) : tgrid s r P pol B = r pol := atBlock_root h

theorem tg_grid {r : Bool → List (List (Vr L (s / D)))} {P : Fin D → Fin L → Bool} {pol : Bool}
    {B : Fin (s + 1)} (h : B.val ≠ s) {k : Fin D} {b : Fin (s / D)}
    (hg : gridOf D (s / D) B.val = some (k, b)) : tgrid s r P pol B = gr (P k) pol b :=
  atBlock_grid h hg

theorem tg_other {r : Bool → List (List (Vr L (s / D)))} {P : Fin D → Fin L → Bool} {pol : Bool}
    {B : Fin (s + 1)} (h : B.val ≠ s) (hg : gridOf D (s / D) B.val = none) :
    tgrid s r P pol B = cst false pol := atBlock_other h hg

theorem tp_target {side : Bool} {B B' : Fin (s + 1)}
    (h : B'.val = s ∨ (B'.val ≠ s ∧ gridOf D (s / D) B'.val = none)) :
    ([] : List (Vr L (s / D))) ∈ tptr π s side false B B' := by
  have e : ∀ (g : Fin D → Fin (s / D) → List (List (Vr L (s / D)))),
      atBlock D (s / D) s B' (cst false false) g (cst false false) = cst false false := by
    intro g
    rcases h with h | ⟨h, hg⟩
    · exact atBlock_root h
    · exact atBlock_other h hg
  have : ([] : List (Vr L (s / D))) ∈ (cst false false : List (List (Vr L (s / D)))) := by
    simp [cst]
  unfold tptr
  simp only [e]
  unfold atBlock
  split_ifs
  · exact this
  · cases gridOf D (s / D) B.val with
    | none => exact this
    | some p => exact this

theorem tp_root {side pol : Bool} {B B' : Fin (s + 1)} (h : B.val = s) (h' : B'.val ≠ s)
    {k : Fin D} {c : Fin (s / D)} (hg : gridOf D (s / D) B'.val = some (k, c)) :
    tptr π s side pol B B' =
      if k.val = 0 then gr (fun C => decide (C = rootChild π side)) pol c else cst false pol := by
  unfold tptr
  rw [atBlock_root h, atBlock_grid h' hg]

theorem tp_grid {side pol : Bool} {B B' : Fin (s + 1)} (h : B.val ≠ s) {k : Fin D}
    {b : Fin (s / D)} (hg : gridOf D (s / D) B.val = some (k, b)) (h' : B'.val ≠ s)
    {k' : Fin D} {c : Fin (s / D)} (hg' : gridOf D (s / D) B'.val = some (k', c)) :
    tptr π s side pol B B' =
      if k'.val = k.val + 1 then pr (Gp π side k) pol b c else cst false pol := by
  unfold tptr
  rw [atBlock_grid h hg, atBlock_grid h' hg']

theorem mem_gr {W : ℕ} {P : Fin L → Bool} {pol : Bool} {b : Fin W} {C : Fin L} (h : P C = pol) :
    [(C, b)] ∈ gr P pol b := by
  refine List.mem_map.2 ⟨C, List.mem_filter.2 ⟨List.mem_finRange _, by simp [h]⟩, rfl⟩

theorem mem_pr {W : ℕ} {G : Fin L × Fin L → Bool} {pol : Bool} {b c : Fin W} {C E : Fin L}
    (h : G (C, E) = pol) : [(C, b), (E, c)] ∈ pr G pol b c := by
  refine List.mem_map.2 ⟨(C, E), List.mem_filter.2 ⟨?_, by simp [h]⟩, rfl⟩
  exact List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩

/-! ### translation -/

variable (π s)

def trl : PKFormula (RefVar n m s) → List (List (Vr L (s / D)))
  | .pos v => tau π s true v
  | .neg v => tau π s false v
  | _ => []

def trF : PKFormula (RefVar n m s) → List (List (Vr L (s / D)))
  | .pos v => tau π s true v
  | .neg v => tau π s false v
  | .or l => l.flatMap (trl π s)
  | .and l => prodT (l.map (trl π s))

def trG (Γ : Cedent (RefVar n m s)) : Cedent (Vr L (s / D)) := Γ.flatMap fun x => tm (trF π s x)

variable {π s}

theorem mem_trG {Γ : Cedent (RefVar n m s)} {x : PKFormula (RefVar n m s)} (hx : x ∈ Γ)
    {t : List (Vr L (s / D))} (ht : t ∈ trF π s x) : mk t ∈ trG π s Γ :=
  List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨t, ht, rfl⟩⟩

theorem mem_pos {Γ : Cedent (RefVar n m s)} {v : RefVar n m s} (hx : pos v ∈ Γ)
    {t : List (Vr L (s / D))} (ht : t ∈ tau π s true v) : mk t ∈ trG π s Γ := mem_trG hx ht

theorem mem_neg {Γ : Cedent (RefVar n m s)} {v : RefVar n m s} (hx : neg v ∈ Γ)
    {t : List (Vr L (s / D))} (ht : t ∈ tau π s false v) : mk t ∈ trG π s Γ := mem_trG hx ht

theorem trG_app (Γ Δ : Cedent (RefVar n m s)) : trG π s (Γ ++ Δ) = trG π s Γ ++ trG π s Δ := by
  simp [trG]

theorem trG_cons (x : PKFormula (RefVar n m s)) (Γ : Cedent (RefVar n m s)) :
    trG π s (x :: Γ) = tm (trF π s x) ++ trG π s Γ := by simp [trG]

theorem trG_sub {Γ Δ : Cedent (RefVar n m s)} (h : Γ ⊆ Δ) : trG π s Γ ⊆ trG π s Δ := by
  intro y hy
  obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
  exact List.mem_flatMap.2 ⟨x, h hx, hy⟩

/-! ### condition (iii): the initial clauses -/

variable {k Λ : ℕ}

def S3 (L k : ℕ) : ℕ := L * (L * (6 * (2 * k) + 3) + 4) + 3

/-- what it means to be able to derive the translation of `Γ`. -/
def Der (π : LayeredRef φ L D) (s k Λ S : ℕ) (Γ : Cedent (RefVar n m s)) : Prop :=
  ∀ ρ : List (Cedent (Vr L (s / D))), Dr (ontoPhpCNF L (s / D)) (2 * k) ρ →
    Ad (ontoPhpCNF L (s / D)) (2 * k) Λ ρ (trG π s Γ) S

structure Hy (π : LayeredRef φ L D) (s k Λ : ℕ) (Γ : Cedent (RefVar n m s)) : Prop where
  hk : 1 ≤ k
  hs : s < L
  alw : ∀ x ∈ trG π s Γ, Alw (2 * k) x
  hl : (trG π s Γ).length + L + L + 2 * k + 8 ≤ Λ

theorem d_top {Γ : Cedent (RefVar n m s)} (H : Hy π s k Λ Γ)
    (ht : (and [] : PKFormula (Vr L (s / D))) ∈ trG π s Γ) :
    Der π s k Λ (S3 L k) Γ := by
  intro ρ hρ
  exact ad_mono (from_top H.alw (by have := H.hl; omega) ht hρ) (by unfold S3; omega)

theorem d_neg {Γ : Cedent (RefVar n m s)} (H : Hy π s k Λ Γ) {v : RefVar n m s}
    (hv : neg v ∈ Γ) (ht : ([] : List (Vr L (s / D))) ∈ tau π s false v) :
    Der π s k Λ (S3 L k) Γ := d_top H (mem_neg hv ht)

theorem d_pos {Γ : Cedent (RefVar n m s)} (H : Hy π s k Λ Γ) {v : RefVar n m s}
    (hv : pos v ∈ Γ) (ht : ([] : List (Vr L (s / D))) ∈ tau π s true v) :
    Der π s k Λ (S3 L k) Γ := d_top H (mem_pos hv ht)

theorem d_ax {Γ : Cedent (RefVar n m s)} (H : Hy π s k Λ Γ) {T : List (List (Vr L (s / D)))}
    (hT : Ax L T) (hg : ∀ a ∈ T, RefWPHP.Dev.R3.Good L (trG π s Γ) a) :
    Der π s k Λ (S3 L k) Γ := by
  intro ρ hρ
  have := H.hk
  exact from_ax H.alw (by omega) H.hl hT hg hρ

theorem mem_ones {W : ℕ} {b : Fin W} {a : List (Vr L W)} (h : a ∈ ones b) : ∃ C, a = [(C, b)] := by
  obtain ⟨C, _, rfl⟩ := List.mem_map.1 h; exact ⟨C, rfl⟩

/-- a leftover block makes `¬enable` true. -/
theorem d_other {Γ : Cedent (RefVar n m s)} (H : Hy π s k Λ Γ) {B : Fin (s + 1)}
    (hv : neg (RefVar.enable B) ∈ Γ) (h : B.val ≠ s) (hg : gridOf D (s / D) B.val = none) :
    Der π s k Λ (S3 L k) Γ := by
  refine d_neg H hv ?_
  show _ ∈ tgrid s (cst true) π.used false B
  rw [tg_other h hg]; simp [cst]

theorem ref12 (side : Bool) (B B' : Fin (s + 1)) (i : Fin n) (ℓ : Lit n) (hlt : B' < B)
    (hℓ : ℓ ≠ (i, side)) {Γ : Cedent (RefVar n m s)}
    (e : Γ = [neg (RefVar.enable B), neg (RefVar.res B i), neg (ptr side B B'),
      neg (RefVar.lit B' ℓ), pos (RefVar.lit B ℓ)])
    (H : Hy π s k Λ Γ) : Der π s k Λ (S3 L k) Γ := by
  have m1 : neg (RefVar.enable B) ∈ Γ := by simp [e]
  have m2 : neg (RefVar.res B i) ∈ Γ := by simp [e]
  have m3 : neg (ptr side B B') ∈ Γ := by simp [e]
  have m4 : neg (RefVar.lit B' ℓ) ∈ Γ := by simp [e]
  have m5 : pos (RefVar.lit B ℓ) ∈ Γ := by simp [e]
  have hB' : B'.val ≠ s := by
    have := B.isLt; have : B'.val < B.val := hlt; omega
  have trivp : ([] : List (Vr L (s / D))) ∈ tptr π s side false B B' →
      Der π s k Λ (S3 L k) Γ := fun h => d_neg H m3 (by rw [tau_ptr]; exact h)
  rcases block_cases D (s / D) s B' with h' | ⟨_, k', c, hg'⟩ | ⟨h', hg'⟩
  · exact absurd h' hB'
  swap
  · exact trivp (tp_target (Or.inr ⟨h', hg'⟩))
  rcases block_cases D (s / D) s B with h | ⟨h, kk, b, hg⟩ | ⟨h, hg⟩
  rotate_left 2
  · exact d_other H m1 h hg
  · -- root block
    by_cases hi : i = π.rootPivot
    swap
    · refine d_neg H m2 ?_
      show _ ∈ tgrid s (cst (decide (i = π.rootPivot))) (fun k => Pres π k i) false B
      rw [tg_root h]; simp [cst, hi]
    by_cases hk : k'.val = 0
    swap
    · refine trivp ?_
      rw [tp_root h hB' hg', if_neg hk]; simp [cst]
    refine d_ax H (ax_ones c) fun a ha => ?_
    obtain ⟨C, rfl⟩ := mem_ones ha
    refine Or.inl ?_
    by_cases hC : C = rootChild π side
    swap
    · refine mem_neg m3 ?_
      rw [tau_ptr, tp_root h hB' hg', if_pos hk]
      exact mem_gr (by simp [hC])
    refine mem_neg m4 ?_
    show _ ∈ tgrid s (cst false) (fun k => Plit π k ℓ) false B'
    rw [tg_grid hB' hg']
    refine mem_gr ?_
    unfold Plit
    have hk0 : k' = ⟨0, π.pos_depth⟩ := Fin.ext hk
    rw [Bool.and_eq_false_iff]
    right
    rw [decide_eq_false_iff_not]
    intro hmem
    rw [hk0, hC] at hmem
    have h0 := π.root_ok.2.2
    rw [Finset.union_eq_empty] at h0
    rw [hi] at hℓ
    cases side
    · have : ℓ ∈ (π.clause ⟨0, π.pos_depth⟩ π.rootRight).erase (π.rootPivot, false) :=
        Finset.mem_erase.2 ⟨hℓ, by simpa [rootChild] using hmem⟩
      rw [h0.2] at this; simp at this
    · have : ℓ ∈ (π.clause ⟨0, π.pos_depth⟩ π.rootLeft).erase (π.rootPivot, true) :=
        Finset.mem_erase.2 ⟨hℓ, by simpa [rootChild] using hmem⟩
      rw [h0.1] at this; simp at this
  · -- grid block
    by_cases hk : k'.val = kk.val + 1
    swap
    · refine trivp ?_
      rw [tp_grid h hg hB' hg', if_neg hk]; simp [cst]
    refine d_ax H (ax_ones b) fun a ha => ?_
    obtain ⟨C, rfl⟩ := mem_ones ha
    cases hu : π.used kk C with
    | false =>
      refine Or.inl (mem_neg m1 ?_)
      show _ ∈ tgrid s (cst true) π.used false B
      rw [tg_grid h hg]; exact mem_gr hu
    | true =>
    by_cases hp : (π.step kk C).pivot? = some i
    swap
    · refine Or.inl (mem_neg m2 ?_)
      show _ ∈ tgrid s (cst (decide (i = π.rootPivot))) (fun k => Pres π k i) false B
      rw [tg_grid h hg]; exact mem_gr (by simp [Pres, hp])
    have hprem : ∃ E, prem side (π.step kk C) = some E := by
      revert hp
      cases π.step kk C with
      | ax A => simp [RStep.pivot?]
      | res j l r => intro _; cases side <;> simp [prem, RStep.left?, RStep.right?]
    obtain ⟨E, hE⟩ := hprem
    obtain ⟨hlt', j, hEu, hj, hsub⟩ := prem_facts π side kk C E hu hE
    have hij : j = i := by rw [hp] at hj; exact (Option.some.inj hj).symm
    refine Or.inr ⟨ones c, ax_ones c, fun v hv => ?_⟩
    obtain ⟨E', rfl⟩ := mem_ones hv
    by_cases hEE : E' = E
    swap
    · refine ⟨[(C, b), (E', c)], mem_neg m3 ?_, by simp, by simp⟩
      rw [tau_ptr, tp_grid h hg hB' hg', if_pos hk]
      exact mem_pr (by simp [Gp, hE, Ne.symm hEE])
    subst hEE
    cases hlit : Plit π k' ℓ E' with
    | false =>
      refine ⟨[(E', c)], mem_neg m4 ?_, by simp, by simp⟩
      show _ ∈ tgrid s (cst false) (fun k => Plit π k ℓ) false B'
      rw [tg_grid hB' hg']; exact mem_gr hlit
    | true =>
      refine ⟨[(C, b)], mem_pos m5 ?_, by simp, by simp⟩
      show _ ∈ tgrid s (cst false) (fun k => Plit π k ℓ) true B
      rw [tg_grid h hg]
      refine mem_gr ?_
      unfold Plit at hlit ⊢
      rw [Bool.and_eq_true, decide_eq_true_eq] at hlit
      have hk' : k' = ⟨kk.val + 1, hlt'⟩ := Fin.ext hk
      rw [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hu, hsub (Finset.mem_erase.2 ⟨by rw [hij]; exact hℓ, ?_⟩)⟩
      rw [← hk']; exact hlit.2

theorem ref3 (B : Fin (s + 1)) (A : Fin m) (ℓ : Lit n) (hℓ : ℓ ∈ φ A)
    {Γ : Cedent (RefVar n m s)}
    (e : Γ = [neg (RefVar.enable B), neg (RefVar.weak B A), pos (RefVar.lit B ℓ)])
    (H : Hy π s k Λ Γ) : Der π s k Λ (S3 L k) Γ := by
  have m1 : neg (RefVar.enable B) ∈ Γ := by simp [e]
  have m2 : neg (RefVar.weak B A) ∈ Γ := by simp [e]
  have m3 : pos (RefVar.lit B ℓ) ∈ Γ := by simp [e]
  rcases block_cases D (s / D) s B with h | ⟨h, kk, b, hg⟩ | ⟨h, hg⟩
  · refine d_neg H m2 ?_
    show _ ∈ tgrid s (cst false) (fun k => Pwk π k A) false B
    rw [tg_root h]; simp [cst]
  swap
  · exact d_other H m1 h hg
  refine d_ax H (ax_ones b) fun a ha => ?_
  obtain ⟨C, rfl⟩ := mem_ones ha
  refine Or.inl ?_
  cases hu : π.used kk C with
  | false =>
    refine mem_neg m1 ?_
    show _ ∈ tgrid s (cst true) π.used false B
    rw [tg_grid h hg]; exact mem_gr hu
  | true =>
  by_cases hax : π.step kk C = RStep.ax A
  swap
  · refine mem_neg m2 ?_
    show _ ∈ tgrid s (cst false) (fun k => Pwk π k A) false B
    rw [tg_grid h hg]; exact mem_gr (by simp [Pwk, hax])
  refine mem_pos m3 ?_
  show _ ∈ tgrid s (cst false) (fun k => Plit π k ℓ) true B
  rw [tg_grid h hg]
  refine mem_gr ?_
  have := π.ax_ok kk C A hu hax hℓ
  simp [Plit, hu, this]

theorem ref4 (B : Fin (s + 1)) {Γ : Cedent (RefVar n m s)}
    (e : Γ = neg (RefVar.enable B) :: neg (RefVar.derived B) ::
      (List.finRange n).map fun i => pos (RefVar.res B i))
    (H : Hy π s k Λ Γ) : Der π s k Λ (S3 L k) Γ := by
  have m1 : neg (RefVar.enable B) ∈ Γ := by simp [e]
  have m2 : neg (RefVar.derived B) ∈ Γ := by simp [e]
  have m3 : ∀ i, pos (RefVar.res B i) ∈ Γ := by simp [e]
  rcases block_cases D (s / D) s B with h | ⟨h, kk, b, hg⟩ | ⟨h, hg⟩
  · refine d_pos H (m3 π.rootPivot) ?_
    show _ ∈ tgrid s (cst (decide (π.rootPivot = π.rootPivot)))
      (fun k => Pres π k π.rootPivot) true B
    rw [tg_root h]; simp [cst]
  swap
  · exact d_other H m1 h hg
  refine d_ax H (ax_ones b) fun a ha => ?_
  obtain ⟨C, rfl⟩ := mem_ones ha
  refine Or.inl ?_
  cases hu : π.used kk C with
  | false =>
    refine mem_neg m1 ?_
    show _ ∈ tgrid s (cst true) π.used false B
    rw [tg_grid h hg]; exact mem_gr hu
  | true =>
  cases hp : (π.step kk C).pivot? with
  | none =>
    refine mem_neg m2 ?_
    show _ ∈ tgrid s (cst true) (Pder π) false B
    rw [tg_grid h hg]; exact mem_gr (by simp [Pder, hp])
  | some i =>
    refine mem_pos (m3 i) ?_
    show _ ∈ tgrid s (cst (decide (i = π.rootPivot))) (fun k => Pres π k i) true B
    rw [tg_grid h hg]; exact mem_gr (by simp [Pres, hu, hp])

theorem ref5 (B : Fin (s + 1)) {Γ : Cedent (RefVar n m s)}
    (e : Γ = neg (RefVar.enable B) :: pos (RefVar.derived B) ::
      (List.finRange m).map fun A => pos (RefVar.weak B A))
    (H : Hy π s k Λ Γ) : Der π s k Λ (S3 L k) Γ := by
  have m1 : neg (RefVar.enable B) ∈ Γ := by simp [e]
  have m2 : pos (RefVar.derived B) ∈ Γ := by simp [e]
  have m3 : ∀ A, pos (RefVar.weak B A) ∈ Γ := by simp [e]
  rcases block_cases D (s / D) s B with h | ⟨h, kk, b, hg⟩ | ⟨h, hg⟩
  · refine d_pos H m2 ?_
    show _ ∈ tgrid s (cst true) (Pder π) true B
    rw [tg_root h]; simp [cst]
  swap
  · exact d_other H m1 h hg
  refine d_ax H (ax_ones b) fun a ha => ?_
  obtain ⟨C, rfl⟩ := mem_ones ha
  refine Or.inl ?_
  cases hu : π.used kk C with
  | false =>
    refine mem_neg m1 ?_
    show _ ∈ tgrid s (cst true) π.used false B
    rw [tg_grid h hg]; exact mem_gr hu
  | true =>
  cases hst : π.step kk C with
  | res i l r =>
    refine mem_pos m2 ?_
    show _ ∈ tgrid s (cst true) (Pder π) true B
    rw [tg_grid h hg]; exact mem_gr (by simp [Pder, hu, hst, RStep.pivot?])
  | ax A =>
    refine mem_pos (m3 A) ?_
    show _ ∈ tgrid s (cst false) (fun k => Pwk π k A) true B
    rw [tg_grid h hg]; exact mem_gr (by simp [Pwk, hu, hst])

theorem ref67 (side : Bool) (B : Fin (s + 1)) (hD : D ≤ s) {Γ : Cedent (RefVar n m s)}
    (e : Γ = neg (RefVar.enable B) :: neg (RefVar.derived B) ::
      ((List.finRange (s + 1)).filter (· < B)).map fun B' => pos (ptr side B B'))
    (H : Hy π s k Λ Γ) : Der π s k Λ (S3 L k) Γ := by
  have m1 : neg (RefVar.enable B) ∈ Γ := by simp [e]
  have m2 : neg (RefVar.derived B) ∈ Γ := by simp [e]
  have m3 : ∀ B', B' < B → pos (ptr side B B') ∈ Γ := by
    intro B' h
    rw [e]
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨B', ?_, rfl⟩))
    simpa using h
  have hW : s / D ≤ L := (Nat.div_le_self _ _).trans H.hs.le
  have gb : ∀ (kk : Fin D) (c : Fin (s / D)), ∃ B' : Fin (s + 1),
      B'.val = gridIndex D (s / D) kk c ∧ B'.val ≠ s ∧
      gridOf D (s / D) B'.val = some (kk, c) := by
    intro kk c
    have h1 := gridIndex_lt kk c
    have h2 : D * (s / D) ≤ s := Nat.mul_div_le s D
    exact ⟨⟨gridIndex D (s / D) kk c, by omega⟩, rfl, by simp; omega, gridOf_gridIndex kk c⟩
  rcases block_cases D (s / D) s B with h | ⟨h, kk, b, hg⟩ | ⟨h, hg⟩
  rotate_left 2
  · exact d_other H m1 h hg
  · refine d_ax H (ax_tot hW (rootChild π side)) fun a ha => ?_
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 ha
    obtain ⟨B', hv, hs', hg'⟩ := gb ⟨0, π.pos_depth⟩ c
    have hlt : B' < B := by
      show B'.val < B.val
      have := B'.isLt; omega
    refine Or.inl (mem_pos (m3 B' hlt) ?_)
    rw [tau_ptr, tp_root h hs' hg', if_pos rfl]
    exact mem_gr (by simp)
  · refine d_ax H (ax_ones b) fun a ha => ?_
    obtain ⟨C, rfl⟩ := mem_ones ha
    cases hu : π.used kk C with
    | false =>
      refine Or.inl (mem_neg m1 ?_)
      show _ ∈ tgrid s (cst true) π.used false B
      rw [tg_grid h hg]; exact mem_gr hu
    | true =>
    cases hp : (π.step kk C).pivot? with
    | none =>
      refine Or.inl (mem_neg m2 ?_)
      show _ ∈ tgrid s (cst true) (Pder π) false B
      rw [tg_grid h hg]; exact mem_gr (by simp [Pder, hp])
    | some i =>
    have hprem : ∃ E, prem side (π.step kk C) = some E := by
      revert hp
      cases π.step kk C with
      | ax A => simp [RStep.pivot?]
      | res j l r => intro _; cases side <;> simp [prem, RStep.left?, RStep.right?]
    obtain ⟨E, hE⟩ := hprem
    obtain ⟨hlt', _, _, _, _⟩ := prem_facts π side kk C E hu hE
    refine Or.inr ⟨tot E, ax_tot hW E, fun v hv => ?_⟩
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hv
    obtain ⟨B', hv', hs', hg'⟩ := gb ⟨kk.val + 1, hlt'⟩ c
    have hlt : B' < B := by
      show B'.val < B.val
      rw [hv', (gridOf_val hg).1]
      unfold gridIndex
      have : D - 1 - kk.val = (D - 1 - (kk.val + 1)) + 1 := by omega
      simp only
      rw [this, Nat.add_mul, one_mul]
      have := c.isLt
      omega
    refine ⟨[(C, b), (E, c)], mem_pos (m3 B' hlt) ?_, by simp, by simp⟩
    rw [tau_ptr, tp_grid h hg hs' hg', if_pos rfl]
    exact mem_pr (by simp [Gp, hu, hE])

theorem ref89 (side : Bool) (B B' : Fin (s + 1)) (hlt : B' < B) {Γ : Cedent (RefVar n m s)}
    (e : Γ = [neg (RefVar.enable B), neg (ptr side B B'), pos (RefVar.enable B')])
    (H : Hy π s k Λ Γ) : Der π s k Λ (S3 L k) Γ := by
  have m1 : neg (RefVar.enable B) ∈ Γ := by simp [e]
  have m2 : neg (ptr side B B') ∈ Γ := by simp [e]
  have m3 : pos (RefVar.enable B') ∈ Γ := by simp [e]
  have hB' : B'.val ≠ s := by
    have := B.isLt; have : B'.val < B.val := hlt; omega
  have trivp : ([] : List (Vr L (s / D))) ∈ tptr π s side false B B' →
      Der π s k Λ (S3 L k) Γ := fun h => d_neg H m2 (by rw [tau_ptr]; exact h)
  rcases block_cases D (s / D) s B' with h' | ⟨_, k', c, hg'⟩ | ⟨h', hg'⟩
  · exact absurd h' hB'
  swap
  · exact trivp (tp_target (Or.inr ⟨h', hg'⟩))
  rcases block_cases D (s / D) s B with h | ⟨h, kk, b, hg⟩ | ⟨h, hg⟩
  rotate_left 2
  · exact d_other H m1 h hg
  · by_cases hk : k'.val = 0
    swap
    · refine trivp ?_
      rw [tp_root h hB' hg', if_neg hk]; simp [cst]
    refine d_ax H (ax_ones c) fun a ha => ?_
    obtain ⟨C, rfl⟩ := mem_ones ha
    refine Or.inl ?_
    by_cases hC : C = rootChild π side
    swap
    · refine mem_neg m2 ?_
      rw [tau_ptr, tp_root h hB' hg', if_pos hk]
      exact mem_gr (by simp [hC])
    refine mem_pos m3 ?_
    show _ ∈ tgrid s (cst true) π.used true B'
    rw [tg_grid hB' hg']
    refine mem_gr ?_
    have hk0 : k' = ⟨0, π.pos_depth⟩ := Fin.ext hk
    rw [hk0, hC]; exact root_used π side
  · by_cases hk : k'.val = kk.val + 1
    swap
    · refine trivp ?_
      rw [tp_grid h hg hB' hg', if_neg hk]; simp [cst]
    refine d_ax H (ax_ones b) fun a ha => ?_
    obtain ⟨C, rfl⟩ := mem_ones ha
    cases hu : π.used kk C with
    | false =>
      refine Or.inl (mem_neg m1 ?_)
      show _ ∈ tgrid s (cst true) π.used false B
      rw [tg_grid h hg]; exact mem_gr hu
    | true =>
    refine Or.inr ⟨ones c, ax_ones c, fun v hv => ?_⟩
    obtain ⟨E, rfl⟩ := mem_ones hv
    cases hG : Gp π side kk (C, E) with
    | false =>
      refine ⟨[(C, b), (E, c)], mem_neg m2 ?_, by simp, by simp⟩
      rw [tau_ptr, tp_grid h hg hB' hg', if_pos hk]
      exact mem_pr hG
    | true =>
      refine ⟨[(E, c)], mem_pos m3 ?_, by simp, by simp⟩
      show _ ∈ tgrid s (cst true) π.used true B'
      rw [tg_grid hB' hg']
      refine mem_gr ?_
      simp only [Gp, Bool.and_eq_true, decide_eq_true_eq] at hG
      obtain ⟨hlt', _, hEu, _, _⟩ := prem_facts π side kk C E hu hG.2
      have hk' : k' = ⟨kk.val + 1, hlt'⟩ := Fin.ext hk
      rw [hk']; exact hEu

theorem all_ref (hD : D ≤ s) : ∀ Γ ∈ refCNF φ s, Hy π s k Λ Γ → Der π s k Λ (S3 L k) Γ := by
  intro Γ hΓ H
  rcases hΓ with ⟨B, B', i, ℓ, h1, h2, h3⟩ | ⟨B, B', i, ℓ, h1, h2, h3⟩ | ⟨B, A, ℓ, h1, h2⟩ |
    ⟨B, h1⟩ | ⟨B, h1⟩ | ⟨B, h1⟩ | ⟨B, h1⟩ | ⟨B, B', h1, h2⟩ | ⟨B, B', h1, h2⟩ | ⟨ℓ, h1⟩ | h1
  · exact ref12 true B B' i ℓ h1 h2 h3 H
  · exact ref12 false B B' i ℓ h1 h2 h3 H
  · exact ref3 B A ℓ h1 h2 H
  · exact ref4 B h1 H
  · exact ref5 B h1 H
  · exact ref67 true B hD h1 H
  · exact ref67 false B hD h1 H
  · exact ref89 true B B' h1 h2 H
  · exact ref89 false B B' h1 h2 H
  · refine d_neg H (v := RefVar.lit (Fin.last s) ℓ) (by simp [h1]) ?_
    show _ ∈ tgrid s (cst false) (fun k => Plit π k ℓ) false (Fin.last s)
    rw [tg_root (by simp)]; simp [cst]
  · refine d_pos H (v := RefVar.enable (Fin.last s)) (by simp [h1]) ?_
    show _ ∈ tgrid s (cst true) π.used true (Fin.last s)
    rw [tg_root (by simp)]; simp [cst]

end

end RefWPHP.Dev.R4
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.R5
open PKFormula RefWPHP.Supplement RefWPHP.Dev.R RefWPHP.Dev.R3 RefWPHP.Dev.R4
  RefWPHP.Dev.Size RefWPHP.Dev.Form

section
variable {n m : ℕ} {φ : Fin m → Finset (Lit n)} {L D : ℕ} {π : LayeredRef φ L D} {s k : ℕ}

/-! ### condition (ii): excluded middle -/

def S2 (L k : ℕ) : ℕ := L * (L * (6 * (2 * k) + 4) + 4) + 6

def Em (L k Λ S : ℕ) {W : ℕ} (T N : List (List (Vr L W))) : Prop :=
  ∀ ρ : List (Cedent (Vr L W)), Dr (ontoPhpCNF L W) (2 * k) ρ →
    Ad (ontoPhpCNF L W) (2 * k) Λ ρ (tm T ++ tm N) S

theorem alw2 {W : ℕ} {T N : List (List (Vr L W))} (hk : 1 ≤ k) (hT : Small L T) (hN : Small L N) :
    ∀ x ∈ tm T ++ tm N, Alw (2 * k) x :=
  alw_app (tm_alw _ fun t ht => (hT.1 t ht).trans (by omega))
    (tm_alw _ fun t ht => (hN.1 t ht).trans (by omega))

variable {Λ : ℕ}

structure Big (L k Λ : ℕ) : Prop where
  hk : 1 ≤ k
  hL : 1 ≤ L
  hl : 3 * (L * L) + 4 * L + 2 * k + 12 ≤ Λ

theorem len2 {W : ℕ} {T N : List (List (Vr L W))} (hT : Small L T) (hN : Small L N) :
    (tm T ++ tm N).length ≤ 2 * (L * L) := by
  have := hT.2
  have := hN.2
  simp only [List.length_append, tm_length]; omega

theorem em_cst (H : Big L k Λ) {W : ℕ} (t : Bool) :
    Em L k Λ (S2 L k) (cst t true : List (List (Vr L W))) (cst t false) := by
  intro ρ hρ
  have a := small_cst (L := L) (W := W) H.hL t true
  have b := small_cst (L := L) (W := W) H.hL t false
  have := len2 a b
  have := H.hl
  have htop : (and [] : PKFormula (Vr L W)) ∈ tm (cst t true) ++ tm (cst t false) := by
    cases t <;> simp [cst, tm, mk]
  exact ad_mono (from_top (alw2 H.hk a b) (by omega) htop hρ) (by unfold S2; omega)

theorem em_gr (H : Big L k Λ) {W : ℕ} (P : Fin L → Bool) (c : Fin W) :
    Em L k Λ (S2 L k) (gr P true c) (gr P false c) := by
  intro ρ hρ
  have a := small_gr (W := W) H.hL P true c
  have b := small_gr (W := W) H.hL P false c
  have := len2 a b
  have := H.hl
  have := H.hk
  refine ad_mono (from_ax (alw2 H.hk a b) (by omega) (by omega) (ax_ones c) (fun x hx => ?_) hρ)
    (by
      unfold S2
      have : L * (L * (6 * (2 * k) + 3) + 4) ≤ L * (L * (6 * (2 * k) + 4) + 4) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
      omega)
  obtain ⟨C, rfl⟩ := mem_ones hx
  refine Or.inl ?_
  cases h : P C
  · exact List.mem_append_right _ (List.mem_map_of_mem (mem_gr h))
  · exact List.mem_append_left _ (List.mem_map_of_mem (mem_gr h))

theorem em_pr (H : Big L k Λ) {W : ℕ} (G : Fin L × Fin L → Bool) (b c : Fin W) :
    Em L k Λ (S2 L k) (pr G true b c) (pr G false b c) := by
  intro ρ hρ
  have sa := small_pr (L := L) (W := W) G true b c
  have sb := small_pr (L := L) (W := W) G false b c
  have := len2 sa sb
  have hΛ := H.hl
  have hk := H.hk
  have wb : Wid (2 * k) (ones (L := L) b) := fun t ht => by
    have := (ax_ones (L := L) b).1 t ht; omega
  have wc : Wid (2 * k) (ones (L := L) c) := fun t ht => by
    have := (ax_ones (L := L) c).1 t ht; omega
  have lo : ∀ d : Fin W, (ones (L := L) d).length = L := fun d => by simp [ones]
  have ho : ∀ (d : Fin W) (ρ' : List (Cedent (Vr L W))), Dr (ontoPhpCNF L W) (2 * k) ρ' →
      Wid (2 * k) (ones (L := L) d) → Ad (ontoPhpCNF L W) (2 * k) Λ ρ' (tm (ones d)) 1 := by
    intro d ρ' h' wd
    exact ad_step h' (PKStep.hyp _ (ax_ones d).2.2) ⟨tm_alw _ wd, by
      rw [tm_length, lo]; omega⟩
  have e : S2 L k = 1 + (1 + ((L * (L * (6 * (2 * k) + 4) + 4) + 1) + 1)) + 2 := by
    unfold S2; omega
  rw [e]
  refine ad_mono ?_ (Nat.le_add_right _ 2)
  refine ad_bind (ho b ρ hρ wb) fun ρ1 h1 _ m1 => ?_
  refine ad_bind (ho c ρ1 h1 wc) fun ρ2 h2 s2 m2 => ?_
  have p := prod2 (Φ := ontoPhpCNF L W) (K := 2 * k) (Λ := Λ) (ρ := ρ2) (R := [])
    (A := ones b) (B := ones c) h2 (by simp) wc (by
      intro U hU
      obtain ⟨C, rfl⟩ := mem_ones hU
      refine ⟨by simp; omega, fun v hv => ?_⟩
      obtain ⟨E, rfl⟩ := mem_ones hv
      simp; omega)
    (by simpa using s2 m1) (by simpa using m2) (by
      rw [lo, lo]
      simp only [List.length_nil, Nat.mul_add]
      omega)
  rw [lo, lo] at p
  refine ad_bind p fun ρ3 h3 _ m3 => ?_
  refine wk h3 m3 ?_ (alw2 hk sa sb) (by omega)
  intro x hx
  simp only [List.append_nil] at hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  simp only [times, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨U, hU, v, hv, rfl⟩ := ht
  obtain ⟨C, rfl⟩ := mem_ones hU
  obtain ⟨E, rfl⟩ := mem_ones hv
  cases h : G (C, E)
  · exact List.mem_append_right _ (List.mem_map_of_mem (mem_pr h))
  · exact List.mem_append_left _ (List.mem_map_of_mem (mem_pr h))

theorem em_tau (H : Big L k Λ) (x : RefVar n m s) :
    Em L k Λ (S2 L k) (tau π s true x) (tau π s false x) := by
  have key : ∀ (R : List (List (Vr L (s / D))) → List (List (Vr L (s / D))) → Prop)
      (B : Fin (s + 1)) (r r' : List (List (Vr L (s / D))))
      (g g' : Fin D → Fin (s / D) → List (List (Vr L (s / D))))
      (o o' : List (List (Vr L (s / D)))), R r r' → (∀ k b, R (g k b) (g' k b)) → R o o' →
      R (atBlock D (s / D) s B r g o) (atBlock D (s / D) s B r' g' o') := by
    intro R B r r' g g' o o' h1 h2 h3
    unfold atBlock
    split_ifs
    · exact h1
    · cases gridOf D (s / D) B.val with
      | none => exact h3
      | some p => exact h2 p.1 p.2
  have g : ∀ (r : Bool → List (List (Vr L (s / D)))) (P : Fin D → Fin L → Bool) (B : Fin (s + 1)),
      Em L k Λ (S2 L k) (r true) (r false) →
        Em L k Λ (S2 L k) (tgrid s r P true B) (tgrid s r P false B) := fun r P B hr =>
    key (Em L k Λ (S2 L k)) B _ _ _ _ _ _ hr (fun _ _ => em_gr H _ _) (em_cst H _)
  have p : ∀ (side : Bool) (B B' : Fin (s + 1)),
      Em L k Λ (S2 L k) (tptr π s side true B B') (tptr π s side false B B') := by
    intro side B B'
    refine key (Em L k Λ (S2 L k)) B _ _ _ _ _ _ ?_ (fun kk b => ?_) (em_cst H _)
    · refine key (Em L k Λ (S2 L k)) B' _ _ _ _ _ _ (em_cst H _) (fun kk c => ?_) (em_cst H _)
      split_ifs
      exacts [em_gr H _ _, em_cst H _]
    · refine key (Em L k Λ (S2 L k)) B' _ _ _ _ _ _ (em_cst H _) (fun k' c => ?_) (em_cst H _)
      split_ifs
      exacts [em_pr H _ _ _, em_cst H _]
  cases x
  case lpoint => exact p _ _ _
  case rpoint => exact p _ _ _
  all_goals exact g _ _ _ (em_cst H _)

/-! ### shapes of `Res(k)` formulas -/

def Shape (k : ℕ) (x : PKFormula (RefVar n m s)) : Prop := depth x ≤ 0 + 1 ∧ FanInAt k 0 x

def IsLit (x : PKFormula (RefVar n m s)) : Prop := ∃ v, x = pos v ∨ x = neg v

theorem lit_of_depth {x : PKFormula (RefVar n m s)} (h : depth x = 0) : IsLit x := by
  cases x with
  | pos v => exact ⟨v, Or.inl rfl⟩
  | neg v => exact ⟨v, Or.inr rfl⟩
  | and l => simp [depth] at h
  | or l => simp [depth] at h

theorem shape_and {l : List (PKFormula (RefVar n m s))} (h : Shape k (and l)) :
    (∀ y ∈ l, IsLit y) ∧ l.length ≤ k := by
  refine ⟨fun y hy => lit_of_depth ?_, by simpa [FanInAt] using h.2⟩
  have := depth_lt_and hy
  have := h.1
  omega

theorem shape_or {l : List (PKFormula (RefVar n m s))} (h : Shape k (or l)) :
    (∀ y ∈ l, IsLit y) ∧ l.length ≤ k := by
  refine ⟨fun y hy => lit_of_depth ?_, by simpa [FanInAt] using h.2⟩
  have := depth_lt_or hy
  have := h.1
  omega

def Q (L k : ℕ) : ℕ := (k + 1) * (L * L) ^ k

theorem sq_le_Q (hk : 1 ≤ k) (hL : 1 ≤ L) : L * L ≤ Q L k := by
  have h1 : (L * L) ^ 1 ≤ (L * L) ^ k := Nat.pow_le_pow_right (Nat.mul_pos hL hL) hk
  rw [pow_one] at h1
  exact h1.trans (Nat.le_mul_of_pos_left _ (by omega))

theorem trl_small (hL : 1 ≤ L) {x : PKFormula (RefVar n m s)} (h : IsLit x) :
    Small L (trl π s x) := by
  obtain ⟨v, rfl | rfl⟩ := h
  · exact small_tau hL _ _
  · exact small_tau hL _ _

theorem trF_bound (hk : 1 ≤ k) (hL : 1 ≤ L) {x : PKFormula (RefVar n m s)} (h : Shape k x) :
    Wid (2 * k) (trF π s x) ∧ (trF π s x).length ≤ Q L k := by
  have hs := sq_le_Q (L := L) hk hL
  cases x with
  | pos v =>
    have := small_tau (π := π) hL true v
    exact ⟨fun t ht => (this.1 t ht).trans (by omega), this.2.trans hs⟩
  | neg v =>
    have := small_tau (π := π) hL false v
    exact ⟨fun t ht => (this.1 t ht).trans (by omega), this.2.trans hs⟩
  | or l =>
    obtain ⟨hl, hn⟩ := shape_or h
    constructor
    · intro t ht
      obtain ⟨y, hy, ht⟩ := List.mem_flatMap.1 ht
      exact ((trl_small hL (hl y hy)).1 t ht).trans (by omega)
    · simp only [trF, List.length_flatMap]
      have := List.sum_le_card_nsmul (l.map fun y => (trl π s y).length) (L * L) (by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
        exact (trl_small hL (hl y hy)).2)
      simp only [List.length_map, smul_eq_mul] at this
      refine this.trans (Nat.mul_le_mul (by omega) ?_)
      have h1 : (L * L) ^ 1 ≤ (L * L) ^ k := Nat.pow_le_pow_right (Nat.mul_pos hL hL) hk
      simpa using h1
  | and l =>
    obtain ⟨hl, hn⟩ := shape_and h
    have hT : ∀ T ∈ l.map (trl π s), Small L T := by
      intro T hT
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hT
      exact trl_small hL (hl y hy)
    constructor
    · intro t ht
      have := prodT_wid (w := 2) _ (fun T h => (hT T h).1) t ht
      simp only [List.length_map] at this
      omega
    · have := prodT_length (M := L * L) _ (fun T h => (hT T h).2)
      simp only [List.length_map] at this
      refine this.trans ((Nat.pow_le_pow_right (Nat.mul_pos hL hL) hn).trans ?_)
      exact Nat.le_mul_of_pos_left _ (by omega)

theorem prodT_sub {V : Type} : ∀ (Ts : List (List (List V))) (U : List V), U ∈ prodT Ts →
    ∀ T ∈ Ts, ∃ u ∈ T, u ⊆ U := by
  intro Ts
  induction Ts with
  | nil => simp
  | cons A Ts ih =>
    intro U hU T hT
    simp only [prodT, times, List.mem_flatMap, List.mem_map] at hU
    obtain ⟨a, ha, v, hv, rfl⟩ := hU
    rcases List.mem_cons.1 hT with rfl | hT
    · exact ⟨a, ha, List.subset_append_left _ _⟩
    · obtain ⟨u, hu, hs⟩ := ih v hv T hT
      exact ⟨u, hu, List.Subset.trans hs (List.subset_append_right _ _)⟩

theorem opp_lit {x : PKFormula (RefVar n m s)} (h : IsLit x) :
    Opp L (trl π s x) (trl π s (dual x)) := by
  obtain ⟨v, rfl | rfl⟩ := h
  · simp only [dual_pos]; exact opp_tau v
  · simp only [dual_neg]; exact opp_symm (opp_tau v)

theorem clash_mono {V : Type} {Φ : Set (Cedent V)} {a b U v : List V} (h : Clash Φ a b)
    (h1 : a ⊆ U) (h2 : b ⊆ v) : Clash Φ U v := by
  obtain ⟨x, hx, y, hy, hax⟩ := h
  exact ⟨x, h1 hx, y, h2 hy, hax⟩

theorem opp_dual {x : PKFormula (RefVar n m s)} (h : Shape k x) :
    Opp L (trF π s x) (trF π s (dual x)) := by
  cases x with
  | pos v => simp only [dual_pos]; exact opp_tau v
  | neg v => simp only [dual_neg]; exact opp_symm (opp_tau v)
  | and l =>
    obtain ⟨hl, _⟩ := shape_and h
    rw [dual_and]
    intro U hU v hv
    simp only [trF, List.mem_flatMap, List.mem_map] at hv
    obtain ⟨_, ⟨y, hy, rfl⟩, hv⟩ := hv
    obtain ⟨u, hu, hs⟩ := prodT_sub _ U hU _ (List.mem_map_of_mem hy)
    exact clash_mono (opp_lit (hl y hy) u hu v hv) hs (List.Subset.refl _)
  | or l =>
    obtain ⟨hl, _⟩ := shape_or h
    rw [dual_or]
    intro U hU v hv
    simp only [trF, List.mem_flatMap] at hU
    obtain ⟨y, hy, hU⟩ := hU
    obtain ⟨u, hu, hs⟩ := prodT_sub _ v hv _
      (List.mem_map_of_mem (f := trl π s) (List.mem_map_of_mem (f := dual) hy))
    exact clash_mono (opp_lit (hl y hy) U hU u hu) (List.Subset.refl _) hs

theorem trG_bound (hk : 1 ≤ k) (hL : 1 ≤ L) {Γ : Cedent (RefVar n m s)}
    (h : ∀ x ∈ Γ, Shape k x) :
    (∀ y ∈ trG π s Γ, Alw (2 * k) y) ∧ (trG π s Γ).length ≤ Γ.length * Q L k := by
  constructor
  · intro y hy
    obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
    exact tm_alw _ (trF_bound hk hL (h x hx)).1 y hy
  · unfold trG
    rw [List.length_flatMap]
    have := List.sum_le_card_nsmul (Γ.map fun x => (tm (trF π s x)).length) (Q L k) (by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
      rw [tm_length]
      exact (trF_bound hk hL (h x hx)).2)
    simpa using this

/-! ### one line of the proof -/

def P (L k : ℕ) : ℕ := (L * L + 1) ^ (k + 1)

def Bg (L k : ℕ) : ℕ := 20 * (k + 1) * P L k

def Sg (L k : ℕ) : ℕ := 30 * (k + 1) ^ 2 * P L k ^ 2

structure Num (L k : ℕ) : Prop where
  hk : 1 ≤ k
  hL : 1 ≤ L

theorem facts (H : Num L k) : 1 ≤ L * L ∧ L ≤ L * L ∧ (L * L) ^ k ≤ P L k ∧
    L * L * ((L * L) ^ k + 1) ≤ P L k ∧ L * L ≤ P L k ∧ 4 ≤ P L k ∧ k ≤ P L k := by
  have h1 : 1 ≤ L * L := Nat.mul_pos H.hL H.hL
  have hk := H.hk
  have a : (L * L) ^ k ≤ (L * L + 1) ^ k := Nat.pow_le_pow_left (by omega) _
  have a1 : 1 ≤ (L * L + 1) ^ k := Nat.one_le_pow _ _ (by omega)
  have e : P L k = (L * L + 1) ^ k * (L * L) + (L * L + 1) ^ k := by
    unfold P; rw [pow_succ, Nat.mul_add, mul_one]
  have b : L * L * (L * L) ^ k ≤ L * L * (L * L + 1) ^ k := Nat.mul_le_mul_left _ a
  have c : L * L ≤ L * L * (L * L + 1) ^ k := Nat.le_mul_of_pos_right _ a1
  have d : L * L ≤ (L * L + 1) ^ k := by
    have : (L * L + 1) ^ 1 ≤ (L * L + 1) ^ k := Nat.pow_le_pow_right (by omega) hk
    rw [pow_one] at this; omega
  have f : 2 ^ (k + 1) ≤ P L k := Nat.pow_le_pow_left (by omega) _
  have g : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  have g4 : 2 ^ 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.mul_comm ((L * L + 1) ^ k)] at e
  refine ⟨h1, Nat.le_mul_self L, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · rw [Nat.mul_add, mul_one]; omega
  · omega
  · omega
  · omega

theorem Q_le (H : Num L k) : Q L k ≤ (k + 1) * P L k :=
  Nat.mul_le_mul_left _ (facts H).2.2.1

theorem Q_pos (H : Num L k) : 1 ≤ Q L k :=
  Nat.mul_pos (by omega) (Nat.pow_pos (facts H).1)

/-- room in a line's length bound. -/
theorem room (H : Num L k) (g : ℕ) : g * Q L k + 40 * ((k + 1) * P L k) ≤ (g + 2) * Bg L k := by
  have h1 : Q L k ≤ Bg L k := by
    refine (Q_le H).trans ?_
    unfold Bg
    exact Nat.mul_le_mul_right _ (by omega)
  have h2 := Nat.mul_le_mul_left g h1
  have e : (g + 2) * Bg L k = g * Bg L k + 40 * ((k + 1) * P L k) := by
    unfold Bg; ring
  omega

theorem small_nums (H : Num L k) : 3 * (L * L) + 4 * L + 2 * k + 12 + 2 * (L * L) + 2 * (2 * k)
    ≤ 20 * ((k + 1) * P L k) := by
  obtain ⟨_, h2, _, _, h5, h6, h7⟩ := facts H
  have : P L k ≤ (k + 1) * P L k := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem S_basic (H : Num L k) : S3 L k ≤ Sg L k ∧ S2 L k ≤ Sg L k ∧ 2 ≤ Sg L k := by
  obtain ⟨h1, h2, _, _, h5, h6, h7⟩ := facts H
  have hk := H.hk
  have hLL : L * (L * (6 * (2 * k) + 4) + 4) = L * L * (12 * k + 4) + 4 * L := by ring
  have h3 : L * L * (12 * k + 4) ≤ P L k * (16 * (k + 1)) := Nat.mul_le_mul h5 (by omega)
  have key : L * (L * (6 * (2 * k) + 4) + 4) + 6 ≤ 22 * (k + 1) * P L k := by
    have e1 : P L k * (16 * (k + 1)) = 16 * ((k + 1) * P L k) := by ring
    have e2 : 22 * (k + 1) * P L k = 22 * ((k + 1) * P L k) := by ring
    have : P L k ≤ (k + 1) * P L k := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have up : 22 * (k + 1) * P L k ≤ Sg L k := by
    unfold Sg
    refine Nat.mul_le_mul (Nat.mul_le_mul (by omega) ?_) ?_
    · exact Nat.le_self_pow (by omega) _
    · exact Nat.le_self_pow (by omega) _
  have mono : L * (L * (6 * (2 * k) + 3) + 4) ≤ L * (L * (6 * (2 * k) + 4) + 4) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
  refine ⟨?_, ?_, ?_⟩
  · unfold S3; omega
  · unfold S2; omega
  · have : 1 ≤ (k + 1) * P L k := Nat.mul_pos (by omega) (by omega)
    have e2 : 22 * (k + 1) * P L k = 22 * ((k + 1) * P L k) := by ring
    omega

theorem S_andI (H : Num L k) :
    k * (L * L * ((L * L) ^ k * (6 * (2 * k) + 4) + 4) + 1) + 1 ≤ Sg L k := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := facts H
  have hk := H.hk
  have a : L * L * (L * L) ^ k ≤ P L k := by
    rw [Nat.mul_add, mul_one] at h4; omega
  have e : L * L * ((L * L) ^ k * (6 * (2 * k) + 4) + 4) =
      (L * L * (L * L) ^ k) * (12 * k + 4) + 4 * (L * L) := by ring
  have b : (L * L * (L * L) ^ k) * (12 * k + 4) ≤ P L k * (16 * k) :=
    Nat.mul_le_mul a (by omega)
  have c : L * L * ((L * L) ^ k * (6 * (2 * k) + 4) + 4) + 1 ≤ 22 * (k + 1) * P L k := by
    have e1 : P L k * (16 * k) = 16 * (k * P L k) := by ring
    have e2 : 22 * (k + 1) * P L k = 22 * (k * P L k) + 22 * P L k := by ring
    omega
  have d := Nat.mul_le_mul_left k c
  have f : k * (22 * (k + 1) * P L k) ≤ 22 * (k + 1) ^ 2 * P L k := by
    have : k * (22 * (k + 1) * P L k) = 22 * (k * (k + 1)) * P L k := by ring
    rw [this]
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
    rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have g : 22 * (k + 1) ^ 2 * P L k ≤ 22 * (k + 1) ^ 2 * P L k ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
  have h8 : 1 ≤ (k + 1) ^ 2 * P L k ^ 2 :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have e3 : Sg L k = 22 * (k + 1) ^ 2 * P L k ^ 2 + 8 * ((k + 1) ^ 2 * P L k ^ 2) := by
    unfold Sg; ring
  omega

theorem S_cut (H : Num L k) : Q L k * (Q L k * 4 + 5) + 1 ≤ Sg L k := by
  have a := Q_le H
  have b := Q_pos H
  have c : Q L k * (Q L k * 4 + 5) + 1 ≤ 10 * (Q L k * Q L k) := by
    have : Q L k ≤ Q L k * Q L k := Nat.le_mul_self _
    have e : Q L k * (Q L k * 4 + 5) = 4 * (Q L k * Q L k) + 5 * Q L k := by ring
    omega
  have d : Q L k * Q L k ≤ (k + 1) ^ 2 * P L k ^ 2 := by
    have := Nat.mul_le_mul a a
    have e : (k + 1) * P L k * ((k + 1) * P L k) = (k + 1) ^ 2 * P L k ^ 2 := by ring
    omega
  have e3 : Sg L k = 30 * ((k + 1) ^ 2 * P L k ^ 2) := by unfold Sg; ring
  omega

theorem line (H : Num L k) (hs : s < L) (hD : D ≤ s)
    {ρ0 : List (Cedent (RefVar n m s))} (h0 : ∀ Δ ∈ ρ0, ∀ x ∈ Δ, Shape k x)
    {Γ : Cedent (RefVar n m s)} (hΓ : ∀ x ∈ Γ, Shape k x) (hstep : PKStep (refCNF φ s) ρ0 Γ)
    (ρ : List (Cedent (Vr L (s / D)))) (hρ : Dr (ontoPhpCNF L (s / D)) (2 * k) ρ)
    (hprem : ∀ Δ ∈ ρ0, trG π s Δ ∈ ρ) :
    Ad (ontoPhpCNF L (s / D)) (2 * k) ((Γ.length + 2) * Bg L k) ρ (trG π s Γ) (Sg L k) := by
  have hk := H.hk
  have hL := H.hL
  obtain ⟨aG, lG⟩ := trG_bound (π := π) hk hL hΓ
  have rm := room H Γ.length
  have sn := small_nums H
  have pz : P L k ≤ (k + 1) * P L k := Nat.le_mul_of_pos_left _ (by omega)
  have hbig : (trG π s Γ).length + L + L + 2 * k + 8 ≤ (Γ.length + 2) * Bg L k := by omega
  obtain ⟨s3, s2, s1⟩ := S_basic H
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := facts H
  have qp := Q_le H
  generalize hΛ : (Γ.length + 2) * Bg L k = Λ at rm hbig ⊢
  cases hstep with
  | hyp _ hmem =>
    exact ad_mono (all_ref hD Γ hmem ⟨hk, hs, aG, hbig⟩ ρ hρ) s3
  | lem v =>
    have B : Big L k Λ := ⟨hk, hL, by omega⟩
    have e : trG π s [pos v, neg v] = tm (tau π s true v) ++ tm (tau π s false v) := by
      simp [trG, trF]
    rw [e]
    exact ad_mono (em_tau B v ρ hρ) s2
  | andI φs Γ' hp =>
    obtain ⟨hl, hn⟩ := shape_and (hΓ (and φs) (by simp))
    have hΓ' : ∀ x ∈ Γ', Shape k x := fun x hx => hΓ x (by simp [hx])
    obtain ⟨aR, lR⟩ := trG_bound (π := π) hk hL hΓ'
    have e : trG π s (and φs :: Γ') = tm (prodT (φs.map (trl π s))) ++ trG π s Γ' := by
      rw [trG_cons]; rfl
    rw [e]
    have lR' : (trG π s Γ').length ≤ (and φs :: Γ').length * Q L k :=
      lR.trans (Nat.mul_le_mul_right _ (by simp))
    have hT : ∀ T ∈ φs.map (trl π s), Wid 2 T ∧ T.length ≤ L * L := by
      intro T hT
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hT
      exact trl_small hL (hl y hy)
    have room1 : L * L * ((L * L) ^ k + 1) + (L * L) ^ k + (trG π s Γ').length + 2 * k + 6 ≤ Λ := by
      omega
    have := prods (Φ := ontoPhpCNF L (s / D)) (K := 2 * k) (Λ := Λ) aR (M := L * L) (k := k) f1
      le_rfl room1 (φs.map (trl π s)) hT (by simpa using hn) ρ hρ (by
        intro T hT'
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hT'
        have := hprem _ (hp y hy)
        have e' : trF π s y = trl π s y := by
          obtain ⟨v, rfl | rfl⟩ := hl y hy <;> rfl
        rwa [trG_cons, e'] at this)
    refine ad_mono this (le_trans ?_ (S_andI H))
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by simpa using hn)) _
  | orI φs Γ' hp =>
    obtain ⟨hl, _⟩ := shape_or (hΓ (or φs) (by simp))
    refine ad_mono (wk hρ (hprem _ hp) ?_ aG (by omega)) (by omega)
    intro y hy
    rw [trG_app, List.mem_append] at hy
    rw [trG_cons, List.mem_append]
    rcases hy with hy | hy
    · exact Or.inr hy
    · refine Or.inl ?_
      obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
      refine List.mem_map_of_mem (List.mem_flatMap.2 ⟨x, hx, ?_⟩)
      have e' : trF π s x = trl π s x := by
        obtain ⟨v, rfl | rfl⟩ := hl x hx <;> rfl
      rwa [e'] at ht
  | weak Γ' _ hp hsub =>
    exact ad_mono (wk hρ (hprem _ hp) (trG_sub hsub) aG (by omega)) (by omega)
  | cut1 ψ _ hp1 hp2 =>
    have sh1 : Shape k ψ := h0 _ hp1 ψ (by simp)
    have sh2 : Shape k (dual ψ) := h0 _ hp2 (dual ψ) (by simp)
    obtain ⟨wT, lT⟩ := trF_bound (π := π) hk hL sh1
    obtain ⟨wN, lN⟩ := trF_bound (π := π) hk hL sh2
    have m1 := hprem _ hp1
    have m2 := hprem _ hp2
    rw [trG_cons] at m1 m2
    refine ad_mono (cut_terms hρ aG wT wN (opp_dual sh1) m1 m2 lT lN (by omega)) (S_cut H)
  | cutAnd φs _ hp1 hp2 =>
    have sh1 : Shape k (and φs) := h0 _ hp1 (and φs) (by simp)
    obtain ⟨hl, hn⟩ := shape_and sh1
    have sh2 : Shape k (dual (and φs)) := by
      rw [dual_and]
      refine ⟨?_, by simpa [FanInAt] using hn⟩
      refine depth_or_le' _ 0 fun y hy => ?_
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      obtain ⟨v, rfl | rfl⟩ := hl z hz <;> simp [dual_pos, dual_neg, depth]
    obtain ⟨wT, lT⟩ := trF_bound (π := π) hk hL sh1
    obtain ⟨wN, lN⟩ := trF_bound (π := π) hk hL sh2
    have m1 := hprem _ hp1
    rw [trG_cons] at m1
    have m2 := hprem _ hp2
    have sub : trG π s (Γ ++ φs.map dual) ⊆ tm (trF π s (dual (and φs))) ++ trG π s Γ := by
      intro y hy
      rw [trG_app, List.mem_append] at hy
      rw [List.mem_append]
      rcases hy with hy | hy
      · exact Or.inr hy
      · refine Or.inl ?_
        obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
        rw [dual_and]
        refine List.mem_map_of_mem (List.mem_flatMap.2 ⟨dual z, List.mem_map_of_mem hz, ?_⟩)
        have e' : trF π s (dual z) = trl π s (dual z) := by
          obtain ⟨v, rfl | rfl⟩ := hl z hz
          · rw [dual_pos]; rfl
          · rw [dual_neg]; rfl
        rwa [e'] at ht
    have len : (tm (trF π s (dual (and φs))) ++ trG π s Γ).length ≤ Λ := by
      simp only [List.length_append, tm_length]; omega
    have a2 : ∀ x ∈ tm (trF π s (dual (and φs))) ++ trG π s Γ, Alw (2 * k) x :=
      alw_app (tm_alw _ wN) aG
    have w := wk (Λ := Λ) hρ m2 sub a2 len
    have c1 := Q_pos H
    have : 1 + (Q L k * (Q L k * 4 + 5) + 1) ≤ Sg L k := by
      have a := Q_le H
      have c : Q L k * (Q L k * 4 + 5) + 2 ≤ 11 * (Q L k * Q L k) := by
        have : Q L k ≤ Q L k * Q L k := Nat.le_mul_self _
        have e : Q L k * (Q L k * 4 + 5) = 4 * (Q L k * Q L k) + 5 * Q L k := by ring
        omega
      have d : Q L k * Q L k ≤ (k + 1) ^ 2 * P L k ^ 2 := by
        have := Nat.mul_le_mul a a
        have e : (k + 1) * P L k * ((k + 1) * P L k) = (k + 1) ^ 2 * P L k ^ 2 := by ring
        omega
      have e3 : Sg L k = 30 * ((k + 1) ^ 2 * P L k ^ 2) := by unfold Sg; ring
      omega
    refine ad_mono (ad_bind w fun ρ1 h1 s1' w1 => ?_) this
    exact cut_terms h1 aG wT wN (opp_dual sh1) (s1' m1) w1 lT lN (by omega)

/-! ### the whole proof -/

theorem size_alw {V : Type} {K : ℕ} {x : PKFormula V} (h : Alw K x) : size x ≤ K + 1 := by
  obtain ⟨hd, hf⟩ := h
  have lit : ∀ y : PKFormula V, depth y = 0 → size y = 1 := by
    intro y hy
    cases y with
    | pos v => simp [size]
    | neg v => simp [size]
    | and l => simp [depth] at hy
    | or l => simp [depth] at hy
  have sum : ∀ l : List (PKFormula V), (∀ y ∈ l, depth y = 0) → l.length ≤ K →
      (l.map size).sum ≤ K := by
    intro l hl hn
    have := List.sum_le_card_nsmul (l.map size) 1 (by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      exact (lit y (hl y hy)).le)
    simp only [List.length_map, smul_eq_mul, mul_one] at this
    omega
  cases x with
  | pos v => simp [size]
  | neg v => simp [size]
  | and l =>
    rw [size_and]
    refine Nat.succ_le_succ (sum l (fun y hy => ?_) (by simpa [FanInAt] using hf))
    have := depth_lt_and hy; omega
  | or l =>
    rw [size_or]
    refine Nat.succ_le_succ (sum l (fun y hy => ?_) (by simpa [FanInAt] using hf))
    have := depth_lt_or hy; omega

def F (L k : ℕ) : ℕ := Sg L k * Bg L k * (2 * k + 3)

theorem new_size {V : Type} {K Λ S : ℕ} (E : List (Cedent V))
    (h1 : ∀ Δ ∈ E, Δ.length ≤ Λ) (h2 : ∀ Δ ∈ E, ∀ x ∈ Δ, Alw K x) (h3 : E.length ≤ S) :
    derivSize E ≤ S * (1 + Λ * (K + 1)) := by
  unfold derivSize
  have := List.sum_le_card_nsmul (E.map fun Γ => 1 + (Γ.map size).sum) (1 + Λ * (K + 1)) (by
    intro z hz
    obtain ⟨Δ, hΔ, rfl⟩ := List.mem_map.1 hz
    have := List.sum_le_card_nsmul (Δ.map size) (K + 1) (by
      intro w hw
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
      exact size_alw (h2 Δ hΔ x hx))
    simp only [List.length_map, smul_eq_mul] at this
    have := Nat.mul_le_mul_right (K + 1) (h1 Δ hΔ)
    omega)
  simp only [List.length_map, smul_eq_mul] at this
  exact this.trans (Nat.mul_le_mul_right _ h3)

def wt {V : Type} (ρ : List (Cedent V)) : ℕ := (ρ.map fun Γ => Γ.length + 2).sum

theorem translate (H : Num L k) (hs : s < L) (hD : D ≤ s)
    (ρ : List (Cedent (RefVar n m s))) (hρ : IsPKkDerivation k 0 (refCNF φ s) ρ) :
    ∀ i ≤ ρ.length, ∃ ρ' : List (Cedent (Vr L (s / D))),
      IsPKkDerivation (2 * k) 0 (ontoPhpCNF L (s / D)) ρ' ∧
      (∀ Γ ∈ ρ.take i, trG π s Γ ∈ ρ') ∧ derivSize ρ' ≤ F L k * wt (ρ.take i) := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨[], ?_, by simp, by simp [derivSize]⟩
    intro j hj; simp at hj
  | succ i ih =>
    intro hi
    have hi' : i < ρ.length := by omega
    obtain ⟨ρ', d1, d2, d3⟩ := ih (by omega)
    obtain ⟨hstep, hshape⟩ := hρ i hi'
    have et : ρ.take (i + 1) = ρ.take i ++ [ρ[i]] := (List.take_append_getElem hi').symm
    have shapes : ∀ Δ ∈ ρ.take i, ∀ x ∈ Δ, Shape (n := n) (m := m) (s := s) k x := by
      intro Δ hΔ
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (List.mem_of_mem_take hΔ)
      exact (hρ j hj).2
    obtain ⟨E, e1, e2, e3, e4⟩ := line (π := π) H hs hD shapes hshape hstep ρ' d1 d2
    refine ⟨ρ' ++ E, e1, ?_, ?_⟩
    · intro Γ hΓ
      rw [et, List.mem_append, List.mem_singleton] at hΓ
      rcases hΓ with h | h
      · exact List.mem_append_left _ (d2 _ h)
      · rw [h]; exact e2
    · have ha : ∀ Δ ∈ E, ∀ x ∈ Δ, Alw (2 * k) x := by
        intro Δ hΔ x hx
        have : Δ ∈ ρ' ++ E := List.mem_append_right _ hΔ
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 this
        exact (e1 j hj).2 x hx
      have sz := new_size E e4 ha e3
      have ew : wt (ρ.take (i + 1)) = wt (ρ.take i) + (ρ[i].length + 2) := by
        unfold wt
        rw [et, List.map_append, List.sum_append]
        simp
      rw [derivSize_append, ew, Nat.mul_add]
      refine Nat.add_le_add d3 (sz.trans ?_)
      have g1 : 1 ≤ (ρ[i].length + 2) * Bg L k := by
        have : 1 ≤ P L k := by have := (facts H).2.2.2.2.2.1; omega
        exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) this)
      have : 1 + (ρ[i].length + 2) * Bg L k * (2 * k + 1) ≤
          (ρ[i].length + 2) * Bg L k * (2 * k + 3) := by
        have e : (ρ[i].length + 2) * Bg L k * (2 * k + 3) =
            (ρ[i].length + 2) * Bg L k * (2 * k + 1) + 2 * ((ρ[i].length + 2) * Bg L k) := by ring
        omega
      refine (Nat.mul_le_mul_left _ this).trans (le_of_eq ?_)
      unfold F; ring

theorem F_bound (H : Num L k) : F L k ≤ 1800 * (L + 2) ^ (10 * k + 6) := by
  have hk := H.hk
  have hL := H.hL
  have a : P L k ≤ (L + 2) ^ (2 * k + 2) := by
    have h1 : L * L + 1 ≤ (L + 2) ^ 2 := by
      have e : (L + 2) ^ 2 = L * L + 4 * L + 4 := by ring
      omega
    have := Nat.pow_le_pow_left h1 (k + 1)
    rw [← pow_mul] at this
    exact this
  have b : k + 1 ≤ (L + 2) ^ k := by
    have h1 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    exact h1.trans (Nat.pow_le_pow_left (by omega) _)
  have c : 2 * k + 3 ≤ 3 * (k + 1) := by omega
  have d : F L k ≤ Sg L k * Bg L k * (3 * (k + 1)) := Nat.mul_le_mul_left _ c
  have e : Sg L k * Bg L k * (3 * (k + 1)) = 1800 * ((k + 1) ^ 4 * P L k ^ 3) := by
    unfold Sg Bg; ring
  have f : (k + 1) ^ 4 * P L k ^ 3 ≤ ((L + 2) ^ k) ^ 4 * ((L + 2) ^ (2 * k + 2)) ^ 3 :=
    Nat.mul_le_mul (Nat.pow_le_pow_left b _) (Nat.pow_le_pow_left a _)
  have g : ((L + 2) ^ k) ^ 4 * ((L + 2) ^ (2 * k + 2)) ^ 3 = (L + 2) ^ (10 * k + 6) := by
    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  omega

end

end RefWPHP.Dev.R5
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.Layer
open RefWPHP RefWPHP.Supplement

/-- The decision-tree refutation of an unsatisfiable CNF, layered. -/
theorem tree {n m : ℕ} (φ : Fin m → Finset (Lit n)) (hU : Unsat φ) (hn : 1 ≤ n) (L : ℕ)
    (hL : 2 ^ n ≤ L) : Nonempty (LayeredRef φ L n) := by
  classical
  have h2 : 2 ≤ L := le_trans (by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn) hL
  have hA : ∀ C : ℕ, ∃ A : Fin m, ∀ ℓ ∈ φ A, (Nat.testBit C ℓ.1.val) ≠ ℓ.2 :=
    fun C => hU fun i => Nat.testBit C i.val
  choose ax hax using hA
  let cl : ℕ → ℕ → Finset (Lit n) := fun k C =>
    (Finset.univ.filter fun i : Fin n => i.val < k + 1).image fun i => (i, !Nat.testBit C i.val)
  have mem_cl : ∀ k C (x : Lit n), x ∈ cl k C ↔ x.1.val < k + 1 ∧ x.2 = !Nat.testBit C x.1.val := by
    intro k C x
    simp only [cl, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨hi, rfl⟩
    · rintro ⟨h1, h2⟩
      exact ⟨x.1, h1, by rw [← h2]⟩
  let st : Fin n → Fin L → RStep n m L := fun k C =>
    if h : k.val + 1 < n then
      if h' : C.val + 2 ^ (k.val + 1) < L then
        RStep.res ⟨k.val + 1, h⟩ C ⟨C.val + 2 ^ (k.val + 1), h'⟩
      else RStep.res ⟨0, hn⟩ C C
    else RStep.ax (ax C.val)
  have child : ∀ (k : ℕ) (C : ℕ), k + 1 < n → C < 2 ^ (k + 1) →
      C + 2 ^ (k + 1) < 2 ^ (k + 2) ∧ C + 2 ^ (k + 1) < L := by
    intro k C hk hC
    have e : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
    have : 2 ^ (k + 2) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine ⟨{
    used := fun k C => decide (C.val < 2 ^ (k.val + 1))
    clause := fun k C => cl k.val C.val
    step := st
    rootPivot := ⟨0, hn⟩
    rootLeft := ⟨0, by omega⟩
    rootRight := ⟨1, by omega⟩
    pos_depth := hn
    ax_ok := ?_
    res_ok := ?_
    root_ok := ?_ }⟩
  · intro k C A hu hs x hx
    have hu' : C.val < 2 ^ (k.val + 1) := by simpa using hu
    simp only [st] at hs
    split_ifs at hs with h h'
    simp only [RStep.ax.injEq] at hs
    subst hs
    rw [mem_cl]
    have hk : k.val + 1 = n := by have := k.isLt; omega
    refine ⟨by have := x.1.isLt; omega, ?_⟩
    have := hax C.val x hx
    revert this
    cases x.2 <;> cases Nat.testBit C.val x.1.val <;> simp
  · intro k C i l r hu hs
    have hu' : C.val < 2 ^ (k.val + 1) := by simpa using hu
    simp only [st] at hs
    split_ifs at hs with h h'
    swap
    · exact absurd (child k.val C.val h hu').2 h'
    simp only [RStep.res.injEq] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    have hc := child k.val C.val h hu'
    refine ⟨h, ?_, ?_, ?_⟩
    · simp only [decide_eq_true_eq]
      have : 2 ^ (k.val + 1) ≤ 2 ^ (k.val + 1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · simpa using hc.1
    · intro x hx
      rw [mem_cl]
      have tb : ∀ j, j < k.val + 1 →
          Nat.testBit (C.val + 2 ^ (k.val + 1)) j = Nat.testBit C.val j := by
        intro j hj
        rw [Nat.add_comm]
        exact Nat.testBit_two_pow_add_gt hj C.val
      have tk : Nat.testBit C.val (k.val + 1) = false := Nat.testBit_lt_two_pow hu'
      have tk' : Nat.testBit (C.val + 2 ^ (k.val + 1)) (k.val + 1) = true := by
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, tk]; rfl
      rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
        rw [mem_cl] at hx
        simp only at hx
        have : x.1.val ≠ k.val + 1 := by
          intro e
          apply hne
          have hx2 : x.2 = true := by rw [hx.2, e, tk]; rfl
          exact Prod.ext (Fin.ext e) hx2
        exact ⟨by omega, hx.2⟩
      · obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
        rw [mem_cl] at hx
        simp only at hx
        have : x.1.val ≠ k.val + 1 := by
          intro e
          apply hne
          have hx2 : x.2 = false := by rw [hx.2, e, tk']; rfl
          exact Prod.ext (Fin.ext e) hx2
        have hlt : x.1.val < k.val + 1 := by omega
        refine ⟨hlt, ?_⟩
        rw [hx.2, tb _ hlt]
  · refine ⟨by simp, by simp, ?_⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have key : ∀ (C : ℕ), x ∈ cl 0 C → x.1 = ⟨0, hn⟩ ∧ x.2 = !Nat.testBit C 0 := by
      intro C h
      rw [mem_cl] at h
      have e : x.1.val = 0 := by omega
      exact ⟨Fin.ext e, by rw [h.2, e]⟩
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
      obtain ⟨a, b⟩ := key 0 hx
      exact hne (Prod.ext a (by simpa using b))
    · obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
      obtain ⟨a, b⟩ := key 1 hx
      exact hne (Prod.ext a (by simpa using b))

end RefWPHP.Dev.Layer
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.T47
open RefWPHP RefWPHP.Supplement PKFormula Filter Topology RefWPHP.Dev.R5 RefWPHP.Dev.Layer
  RefWPHP.Dev.R4 RefWPHP.Dev.R RefWPHP.Dev.Size

/-- the translation of §3.3 with the explicit size bound, which does not depend on `n`, `m`. -/
theorem trans_bound {n m : ℕ} (φ : Fin m → Finset (Lit n)) {L D : ℕ} (π : LayeredRef φ L D)
    (k s : ℕ) (hk : 1 ≤ k) (hD : D ≤ s) (hs : s < L)
    (ρ : List (Cedent (RefVar n m s))) (hr : IsPKkRefutation k 0 (refCNF φ s) ρ) :
    ∃ ρ' : List (Cedent (Fin L × Fin (s / D))),
      IsPKkRefutation (2 * k) 0 (ontoPhpCNF L (s / D)) ρ' ∧
      derivSize ρ' ≤ derivSize ρ * (3601 * (L + 2) ^ (10 * k + 6)) := by
  obtain ⟨hρ, hlast⟩ := hr
  have H : Num L k := ⟨hk, by omega⟩
  obtain ⟨ρ', d1, d2, d3⟩ := translate (π := π) H hs hD ρ hρ ρ.length le_rfl
  rw [List.take_length] at d2 d3
  have hmem : ([] : Cedent (RefVar n m s)) ∈ ρ := List.mem_of_getLast? hlast
  have h0 : ([] : Cedent (Fin L × Fin (s / D))) ∈ ρ' := by
    have := d2 _ hmem
    simpa [trG] using this
  have fin := dr_snoc (Φ := ontoPhpCNF L (s / D)) (K := 2 * k) d1
    (PKStep.weak [] [] h0 (by simp)) (by simp)
  refine ⟨ρ' ++ [[]], ⟨fin, by simp⟩, ?_⟩
  have hw : wt ρ ≤ 2 * derivSize ρ := by
    unfold wt derivSize
    rw [← List.sum_map_mul_left]
    refine List.sum_le_sum fun Γ _ => ?_
    have : Γ.length ≤ (Γ.map size).sum := by
      have := List.card_nsmul_le_sum (Γ.map size) 1 (by
        intro z hz
        obtain ⟨y, _, rfl⟩ := List.mem_map.1 hz
        cases y <;> simp [size])
      simpa using this
    omega
  have hρ1 : 1 ≤ derivSize ρ := by
    have := List.single_le_sum (l := ρ.map fun Γ => 1 + (Γ.map size).sum)
      (fun _ _ => Nat.zero_le _) (1 + (([] : Cedent (RefVar n m s)).map size).sum)
      (List.mem_map_of_mem (f := fun Γ : Cedent (RefVar n m s) => 1 + (Γ.map size).sum) hmem)
    simpa [derivSize] using this
  have hs1 : derivSize (ρ' ++ [([] : Cedent (Fin L × Fin (s / D)))]) = derivSize ρ' + 1 := by
    rw [derivSize_append]; simp [derivSize]
  rw [hs1]
  have h1 : derivSize ρ' ≤ derivSize ρ * (2 * F L k) := by
    refine d3.trans ?_
    refine (Nat.mul_le_mul_left (F L k) hw).trans (le_of_eq ?_)
    ring
  have h2 := F_bound H
  have h3 : 1 ≤ (L + 2) ^ (10 * k + 6) := Nat.one_le_pow _ _ (by omega)
  have h4 : 2 * F L k + 1 ≤ 3601 * (L + 2) ^ (10 * k + 6) := by omega
  have h6 : derivSize ρ * (2 * F L k) + 1 ≤ derivSize ρ * (2 * F L k + 1) := by
    rw [Nat.mul_add, mul_one]; omega
  calc derivSize ρ' + 1 ≤ derivSize ρ * (2 * F L k) + 1 := by omega
    _ ≤ derivSize ρ * (2 * F L k + 1) := h6
    _ ≤ _ := Nat.mul_le_mul_left _ h4

theorem fanin_mono {V : Type} {k k' : ℕ} (h : k ≤ k') (x : PKFormula V) :
    FanInAt k 0 x → FanInAt k' 0 x := by
  cases x <;> simp [FanInAt] <;> omega

theorem ref_mono {V : Type} {Φ : Set (Cedent V)} {k k' : ℕ} (h : k ≤ k') {ρ : List (Cedent V)}
    (hr : IsPKkRefutation k 0 Φ ρ) : IsPKkRefutation k' 0 Φ ρ := by
  refine ⟨fun i hi => ?_, hr.2⟩
  obtain ⟨a, b⟩ := hr.1 i hi
  exact ⟨a, fun x hx => ⟨(b x hx).1, fanin_mono h x (b x hx).2⟩⟩

theorem ev_all (α β : ℝ) (hα : 0 < α) (hαβ : α < β) (k W₀ : ℕ) : ∀ᶠ W : ℕ in atTop,
    W₀ ≤ W ∧ 1 ≤ W ∧ 2 * W ^ 2 < 2 ^ ⌊(W : ℝ) ^ α⌋₊ ∧
    (10 * (k : ℝ) + 6) * ((W : ℝ) ^ α + 2) + 12 ≤ (W : ℝ) ^ β / 2 ∧
    ((2 * W : ℕ) : ℝ) ^ (β / 2) ≤ (W : ℝ) ^ β / 2 := by
  have hβ : 0 < β := hα.trans hαβ
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e1 : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ (Real.log 2 / 4) * ‖x ^ α‖ :=
    (isLittleO_log_rpow_atTop hα).def (by positivity)
  have e2 : ∀ᶠ x : ℝ in atTop, (5 : ℝ) ≤ x ^ α :=
    (tendsto_rpow_atTop hα).eventually_ge_atTop 5
  have e3 : ∀ᶠ x : ℝ in atTop, 60 * (k : ℝ) + 60 ≤ x ^ (β - α) :=
    (tendsto_rpow_atTop (by linarith)).eventually_ge_atTop _
  have e4 : ∀ᶠ x : ℝ in atTop, 2 * (2 : ℝ) ^ (β / 2) ≤ x ^ (β / 2) :=
    (tendsto_rpow_atTop (by linarith)).eventually_ge_atTop _
  have all := (e1.and (e2.and (e3.and (e4.and (eventually_ge_atTop (1 : ℝ))))))
  have nat := tendsto_natCast_atTop_atTop.eventually all
  filter_upwards [nat, eventually_ge_atTop (max W₀ 1)] with W h hW
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hWpos : (0 : ℝ) < W := by linarith
  have ha0 : 0 ≤ (W : ℝ) ^ α := by positivity
  refine ⟨le_trans (le_max_left _ _) hW, le_trans (le_max_right _ _) hW, ?_, ?_, ?_⟩
  · rw [Real.norm_of_nonneg (Real.log_nonneg h5), Real.norm_of_nonneg ha0] at h1
    have hfl : (W : ℝ) ^ α - 1 < (⌊(W : ℝ) ^ α⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one ((W : ℝ) ^ α)
      linarith
    have : (2 : ℝ) * (W : ℝ) ^ 2 < 2 ^ ⌊(W : ℝ) ^ α⌋₊ := by
      rw [← Real.log_lt_log_iff (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
      have a1 := mul_lt_mul_of_pos_right hfl hl2
      have a2 := mul_le_mul_of_nonneg_right h2 hl2.le
      push_cast
      nlinarith
    exact_mod_cast this
  · have e : (W : ℝ) ^ β = (W : ℝ) ^ α * (W : ℝ) ^ (β - α) := by
      rw [← Real.rpow_add hWpos]; congr 1; ring
    have a1 := mul_le_mul_of_nonneg_left h3 ha0
    rw [← e] at a1
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have a2 : (10 * (k : ℝ) + 6) * ((W : ℝ) ^ α + 2) ≤ (10 * (k : ℝ) + 6) * (3 * (W : ℝ) ^ α) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have a3 : 0 ≤ (k : ℝ) * (W : ℝ) ^ α := mul_nonneg k0 ha0
    nlinarith
  · have e : (W : ℝ) ^ β = (W : ℝ) ^ (β / 2) * (W : ℝ) ^ (β / 2) := by
      rw [← Real.rpow_add hWpos]; congr 1; ring
    push_cast
    rw [Real.mul_rpow (by norm_num) hWpos.le, e]
    have a1 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ (W : ℝ) ^ (β / 2) by positivity)
    linarith

theorem theorem_4_7 (h : OntoWPHPHypothesis) : ∀ k : ℕ, ∃ C : ℕ, ∃ γ : ℝ, 0 < γ ∧ ∃ n₀ : ℕ,
    ∀ {n m : ℕ} (φ : Fin m → Finset (Lit n)), n₀ ≤ n → Unsat φ → ∀ s : ℕ, n ^ C ≤ s →
      ∀ ρ : List (Cedent (RefVar n m s)), IsPKkRefutation k 0 (refCNF φ s) ρ →
        (2 : ℝ) ^ (((s : ℝ) / n) ^ γ) ≤ (derivSize ρ : ℝ) := by
  intro k
  set k' := max k 1 with hk'
  have hk1 : 1 ≤ k' := le_max_right _ _
  obtain ⟨α, β, hα, hαβ, n₁, hyp⟩ := h (2 * k')
  have hβ : 0 < β := hα.trans hαβ
  obtain ⟨W₁, hW₁⟩ := eventually_atTop.1 (ev_all α β hα hαβ k' n₁)
  set q := ⌈2 / α⌉₊ with hq
  refine ⟨q + 2, β / 2, by linarith, max W₁ 1, ?_⟩
  intro n m φ hn hU s hs ρ hρ
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnW1 : W₁ ≤ n := le_trans (le_max_left _ _) hn
  set W := s / n with hW
  have hWn : n ^ (q + 1) ≤ W := by
    rw [hW, Nat.le_div_iff_mul_le (by omega), ← pow_succ]
    exact hs
  have hnW : n ≤ W := le_trans (Nat.le_self_pow (by omega) n) hWn
  obtain ⟨hn₁W, hW1, hsmall, hbig, hroot⟩ := hW₁ W (hnW1.trans hnW)
  have hfl : n ≤ ⌊(W : ℝ) ^ α⌋₊ := by
    refine Nat.le_floor ?_
    have h1 : ((n : ℝ) ^ (q + 1)) ≤ (W : ℝ) := by exact_mod_cast hWn
    have h2 := Real.rpow_le_rpow (by positivity) h1 hα.le
    refine le_trans ?_ h2
    rw [← Real.rpow_natCast (n : ℝ) (q + 1), ← Real.rpow_mul (by positivity)]
    have h3 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * α := by
      have h4 : 2 / α ≤ (q : ℝ) := Nat.le_ceil _
      rw [div_le_iff₀ hα] at h4
      push_cast
      nlinarith
    have := Real.rpow_le_rpow_of_exponent_le (x := (n : ℝ)) (by exact_mod_cast hn1) h3
    simpa using this
  set e := ⌊(W : ℝ) ^ α⌋₊ with he
  set L := 2 ^ e with hL
  have hLn : 2 ^ n ≤ L := Nat.pow_le_pow_right (by omega) hfl
  have hns : n ≤ s := hnW.trans (Nat.div_le_self _ _)
  have hsW : s ≤ 2 * W ^ 2 := by
    have h1 := Nat.div_add_mod s n
    have h2 := Nat.mod_lt s (show 0 < n by omega)
    rw [← hW] at h1
    have h3 : n * W ≤ W * W := Nat.mul_le_mul_right _ hnW
    have h4 : W * 1 ≤ W * W := Nat.mul_le_mul_left _ hW1
    rw [sq]; omega
  have hsL : s < L := lt_of_le_of_lt hsW hsmall
  obtain ⟨π⟩ := tree φ hU hn1 L hLn
  have hρ' := ref_mono (le_max_left k 1) hρ
  obtain ⟨ρ', r1, r2⟩ := trans_bound φ π k' s hk1 hns hsL ρ hρ'
  have low := hyp W hn₁W ρ' r1
  have hT : (2 : ℝ) ^ ((W : ℝ) ^ β / 2) ≤ (derivSize ρ : ℝ) := by
    have up : derivSize ρ' ≤ derivSize ρ * 2 ^ ((e + 2) * (10 * k' + 6) + 12) := by
      refine r2.trans (Nat.mul_le_mul_left _ ?_)
      have h1 : L + 2 ≤ 2 ^ (e + 2) := by
        have : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by omega)
        rw [pow_add, hL]; omega
      have h2 := Nat.pow_le_pow_left h1 (10 * k' + 6)
      rw [← pow_mul] at h2
      rw [pow_add _ _ 12, mul_comm (2 ^ _) (2 ^ 12)]
      exact Nat.mul_le_mul (by norm_num) h2
    have upR : (derivSize ρ' : ℝ) ≤
        (derivSize ρ : ℝ) * (2 : ℝ) ^ ((((e + 2) * (10 * k' + 6) + 12 : ℕ)) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast up
    have ex : ((((e + 2) * (10 * k' + 6) + 12 : ℕ)) : ℝ) ≤ (W : ℝ) ^ β / 2 := by
      refine le_trans ?_ hbig
      have h1 : (e : ℝ) ≤ (W : ℝ) ^ α := Nat.floor_le (by positivity)
      have h2 : ((e : ℝ) + 2) * (10 * (k' : ℝ) + 6) ≤ ((W : ℝ) ^ α + 2) * (10 * (k' : ℝ) + 6) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      rw [mul_comm (10 * (k' : ℝ) + 6)]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linarith only [h2]
    have h3 : (2 : ℝ) ^ ((W : ℝ) ^ β) ≤ (derivSize ρ : ℝ) * (2 : ℝ) ^ ((W : ℝ) ^ β / 2) :=
      low.trans (upR.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) ex) (Nat.cast_nonneg _)))
    have h4 : (2 : ℝ) ^ ((W : ℝ) ^ β) =
        (2 : ℝ) ^ ((W : ℝ) ^ β / 2) * (2 : ℝ) ^ ((W : ℝ) ^ β / 2) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    rw [h4] at h3
    exact le_of_mul_le_mul_right h3 (by positivity)
  refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hT
  refine le_trans (Real.rpow_le_rpow (by positivity) ?_ (by linarith)) hroot
  have h1 := Nat.div_add_mod s n
  have h2 := Nat.mod_lt s (show 0 < n by omega)
  rw [← hW] at h1
  have h3 : s ≤ n * (2 * W) := by
    have : n * 1 ≤ n * W := Nat.mul_le_mul_left _ hW1
    have e' : n * (2 * W) = n * W + n * W := by ring
    omega
  rw [div_le_iff₀ (by exact_mod_cast (show 0 < n by omega)), mul_comm]
  exact_mod_cast h3

end RefWPHP.Dev.T47
end

theorem solution : type_of% @RefWPHP.Dev.T47.theorem_4_7 := @RefWPHP.Dev.T47.theorem_4_7
