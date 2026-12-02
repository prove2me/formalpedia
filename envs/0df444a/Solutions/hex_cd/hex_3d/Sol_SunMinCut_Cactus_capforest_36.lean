-- Prove2me | solution 1 for SunMinCut.Cactus.capforest_36
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:07:40.475156+00:00
-- url     : https://prove2.me/submissions/066d261d-2479-4eea-9453-5d7b53183166

import Mathlib
import Definitions.hex_8f.hex_4e.Def_CombOpt_MinCut_CapGraph_IsLegalOrdering
import Definitions.hex_cc.hex_e6.Def_SunMinCut_Cactus_Graph
import Definitions.hex_64.hex_49.Def_SunMinCut_Cactus_Processes

section
open CombOpt.MinCut

namespace SunMinCut.Dev.CF
open SunMinCut.Cactus

variable {n m : ℕ}

open Classical in
/-- weight between vertex `v` and the set `P` (edges `v–z`, `z ∈ P`). -/
noncomputable def wv (G : Graph n m) (v : Fin n) (P : Finset (Fin n)) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e => ∃ z ∈ P, G.ends e = s(v, z)), G.u e

open Classical in
lemma delta_inter [DecidableEq (Fin m)] (G : Graph n m) (v : Fin n) (P : Finset (Fin n)) (hv : v ∉ P) :
    G.delta P ∩ G.delta {v} = Finset.univ.filter (fun e => ∃ z ∈ P, G.ends e = s(v, z)) := by
  ext e
  obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep (G.ends e)
  have h : G.ends e = s(x, y) := hxy.symm
  simp only [CapGraph.delta, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, h, Sym2.mem_iff]
  constructor
  · rintro ⟨⟨⟨a, ha, haP⟩, _⟩, ⟨c, hc, hcv⟩, ⟨d, hd, hdv⟩⟩
    refine ⟨a, haP, ?_⟩
    have hav : a ≠ v := fun h => hv (h ▸ haP)
    rw [Sym2.eq_iff]
    subst hcv
    rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
      simp_all
  · rintro ⟨z, hz, hxy⟩
    have hzv : z ≠ v := fun h => hv (h ▸ hz)
    rw [Sym2.eq_iff] at hxy
    refine ⟨⟨⟨z, ?_, hz⟩, ⟨v, ?_, hv⟩⟩, ⟨v, ?_, rfl⟩, ⟨z, ?_, hzv⟩⟩ <;>
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

section core
variable (G : Graph n m) (σ : Fin n ≃ Fin n) (S : Finset (Fin n))

def pre (k : ℕ) : Finset (Fin n) := Finset.univ.filter fun v => (σ.symm v).val < k

lemma mem_pre (k : ℕ) (v : Fin n) : v ∈ pre σ k ↔ (σ.symm v).val < k := by simp [pre]

open Classical in
noncomputable def crossIn (t : ℕ) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e => e ∈ G.delta S ∧ ∀ z ∈ G.ends e, (σ.symm z).val < t), G.u e

def Act (k : ℕ) : Prop :=
  ∃ hk : k < n, 1 ≤ k ∧ (σ ⟨k - 1, by omega⟩ ∈ S ↔ σ ⟨k, hk⟩ ∉ S)

lemma same_side (q : ℕ) : ∀ (hq : q < n) (k0 : ℕ) (hk0 : k0 ≤ q),
    (∀ p, k0 < p → p ≤ q → ¬ Act σ S p) →
    (σ ⟨k0, by omega⟩ ∈ S ↔ σ ⟨q, hq⟩ ∈ S) := by
  induction q with
  | zero =>
    intro hq k0 hk0 _
    have : k0 = 0 := by omega
    subst this; exact Iff.rfl
  | succ q ih =>
    intro hq k0 hk0 hna
    rcases Nat.eq_or_lt_of_le hk0 with h | h
    · subst h; exact Iff.rfl
    · have h1 := ih (by omega) k0 (by omega) (fun p hp hpq => hna p hp (by omega))
      have h2 := hna (q + 1) h le_rfl
      have e : (⟨q + 1 - 1, by omega⟩ : Fin n) = ⟨q, by omega⟩ := by ext; simp
      have h3 : ¬ (σ ⟨q, by omega⟩ ∈ S ↔ σ ⟨q + 1, hq⟩ ∉ S) :=
        fun h => h2 ⟨hq, by omega, by rw [e]; exact h⟩
      rw [h1]
      tauto


lemma pos_vt (k : ℕ) (hk : k < n) : (σ.symm (σ ⟨k, hk⟩)).val = k := by simp

open Classical in
lemma cross_mem (u z : Fin n) (e : Fin m) (t : ℕ) (he : G.ends e = s(u, z))
    (hu : (σ.symm u).val < t) (hz : (σ.symm z).val < t) (hs : u ∈ S ↔ z ∉ S) :
    e ∈ Finset.univ.filter (fun e => e ∈ G.delta S ∧ ∀ z ∈ G.ends e, (σ.symm z).val < t) := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, CapGraph.delta, he, Sym2.mem_iff]
  refine ⟨?_, ?_⟩
  · by_cases h : u ∈ S
    · exact ⟨⟨u, Or.inl rfl, h⟩, ⟨z, Or.inr rfl, hs.1 h⟩⟩
    · have : z ∈ S := by by_contra h2; exact h (hs.2 h2)
      exact ⟨⟨z, Or.inr rfl, this⟩, ⟨u, Or.inl rfl, h⟩⟩
  · rintro w (rfl | rfl) <;> assumption

lemma side_lemma (k : ℕ) (hk : k < n) (hk1 : 1 ≤ k) (kk : ℕ)
    (H : ∀ p, kk < p → p < k → ¬ Act σ S p) (hact : Act σ S k) :
    ∀ z, kk ≤ (σ.symm z).val → (σ.symm z).val < k → (z ∈ S ↔ σ ⟨k, hk⟩ ∉ S) := by
  intro z h1 h2
  obtain ⟨_, _, hs⟩ := hact
  have := same_side σ S (k - 1) (by omega) (σ.symm z).val (by omega)
    (fun p hp hpq => H p (by omega) (by omega))
  have hz : σ ⟨(σ.symm z).val, by omega⟩ = z := by
    have : (⟨(σ.symm z).val, by omega⟩ : Fin n) = σ.symm z := rfl
    rw [this]; simp
  rw [hz] at this
  rw [this]; exact hs


open Classical in
lemma core_A (hnn : ∀ e, 0 ≤ G.u e)
    (hleg : ∀ k l (hk : k < n) (hl : l < n), 1 ≤ k → k < l →
      wv G (σ ⟨l, hl⟩) (pre σ k) ≤ wv G (σ ⟨k, hk⟩) (pre σ k)) :
    ∀ k (hk : k < n), Act σ S k → wv G (σ ⟨k, hk⟩) (pre σ k) ≤ crossIn G σ S (k + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk hact
  have hact' := hact
  obtain ⟨_, hk1, _⟩ := hact'
  set u := σ ⟨k, hk⟩ with hu
  have hposu : (σ.symm u).val = k := pos_vt σ k hk
  by_cases hex : ∃ k', k' < k ∧ Act σ S k'
  · -- previous active index
    set k' := Nat.findGreatest (fun k' => k' < k ∧ Act σ S k') k with hk'
    have hspec : k' < k ∧ Act σ S k' := by
      have := Nat.findGreatest_spec (P := fun k' => k' < k ∧ Act σ S k') (m := hex.choose)
        (n := k) hex.choose_spec.1.le hex.choose_spec
      exact this
    have hH : ∀ p, k' < p → p < k → ¬ Act σ S p := by
      intro p hp1 hp2 hap
      have := Nat.findGreatest_is_greatest (P := fun k' => k' < k ∧ Act σ S k') (n := k)
        (k := p) hp1 hp2.le
      exact this ⟨hp2, hap⟩
    obtain ⟨hk'k, hact'⟩ := hspec
    have hk'n : k' < n := by omega
    obtain ⟨_, hk'1, _⟩ := id hact'
    have hside := side_lemma σ S k hk hk1 k' hH hact
    have IH := ih k' hk'k hk'n hact'
    have hlegk := hleg k' k hk'n hk hk'1 hk'k
    -- split the sum
    let E1 := Finset.univ.filter (fun e => ∃ z ∈ pre σ k', G.ends e = s(u, z))
    let E2 := Finset.univ.filter (fun e => ∃ z, k' ≤ (σ.symm z).val ∧ (σ.symm z).val < k ∧
      G.ends e = s(u, z))
    let F := Finset.univ.filter (fun e => ∃ z ∈ pre σ k, G.ends e = s(u, z))
    have hF : F ⊆ E1 ∪ E2 := by
      intro e he
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, mem_pre] at he
      obtain ⟨z, hz, hez⟩ := he
      simp only [E1, E2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_pre]
      by_cases h : (σ.symm z).val < k'
      · exact Or.inl ⟨z, h, hez⟩
      · exact Or.inr ⟨z, by omega, hz, hez⟩
    have hs1 : ∑ e ∈ F, G.u e ≤ ∑ e ∈ E1 ∪ E2, G.u e :=
      Finset.sum_le_sum_of_subset_of_nonneg hF (fun e _ _ => hnn e)
    have hs2 : ∑ e ∈ E1 ∪ E2, G.u e ≤ ∑ e ∈ E1, G.u e + ∑ e ∈ E2, G.u e := by
      have := Finset.sum_union_inter (s₁ := E1) (s₂ := E2) (f := G.u)
      have h0 : 0 ≤ ∑ e ∈ E1 ∩ E2, G.u e := Finset.sum_nonneg fun e _ => hnn e
      linarith
    -- cross set
    let C := fun t => Finset.univ.filter (fun e => e ∈ G.delta S ∧ ∀ z ∈ G.ends e, (σ.symm z).val < t)
    have hC1 : C (k' + 1) ⊆ C (k + 1) := by
      intro e he
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨he.1, fun z hz => by have := he.2 z hz; omega⟩
    have hE2 : E2 ⊆ C (k + 1) := by
      intro e he
      simp only [E2, Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨z, hz1, hz2, hez⟩ := he
      exact cross_mem G σ S u z e (k + 1) hez (by omega) (by omega)
        (by rw [hside z hz1 hz2]; tauto)
    have hdisj : Disjoint (C (k' + 1)) E2 := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at he1
      simp only [E2, Finset.mem_filter, Finset.mem_univ, true_and] at he2
      obtain ⟨z, hz1, hz2, hez⟩ := he2
      have := he1.2 u (by rw [hez]; simp)
      omega
    have hcr : ∑ e ∈ C (k' + 1), G.u e + ∑ e ∈ E2, G.u e ≤ crossIn G σ S (k + 1) := by
      rw [← Finset.sum_union hdisj]
      unfold crossIn
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hC1 hE2)
        (fun e _ _ => hnn e)
    have hIH : wv G (σ ⟨k', hk'n⟩) (pre σ k') ≤ ∑ e ∈ C (k' + 1), G.u e := IH
    have : wv G u (pre σ k) = ∑ e ∈ F, G.u e := rfl
    have : wv G u (pre σ k') = ∑ e ∈ E1, G.u e := rfl
    linarith
  · push Not at hex
    have hH : ∀ p, 0 < p → p < k → ¬ Act σ S p := fun p _ hp hap => hex p hp hap
    have hside := side_lemma σ S k hk hk1 0 hH hact
    let C := Finset.univ.filter (fun e => e ∈ G.delta S ∧ ∀ z ∈ G.ends e, (σ.symm z).val < k + 1)
    have hsub : Finset.univ.filter (fun e => ∃ z ∈ pre σ k, G.ends e = s(u, z)) ⊆ C := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_pre] at he
      obtain ⟨z, hz, hez⟩ := he
      exact cross_mem G σ S u z e (k + 1) hez (by omega) (by omega)
        (by rw [hside z (Nat.zero_le _) hz]; tauto)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hnn e)


open Classical in
lemma wv_mono (P Q : Finset (Fin n)) (h : P ⊆ Q) (hnn : ∀ e, 0 ≤ G.u e) (v : Fin n) :
    wv G v P ≤ wv G v Q := by
  unfold wv
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => hnn e)
  intro e he
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  obtain ⟨z, hz, hez⟩ := he
  exact ⟨z, h hz, hez⟩

lemma core_B (hnn : ∀ e, 0 ≤ G.u e)
    (hleg : ∀ k l (hk : k < n) (hl : l < n), 1 ≤ k → k < l →
      wv G (σ ⟨l, hl⟩) (pre σ k) ≤ wv G (σ ⟨k, hk⟩) (pre σ k))
    (i j : ℕ) (hi : i < n) (hj : j < n) (hij : i < j)
    (hsep : σ ⟨i, hi⟩ ∈ S ↔ σ ⟨j, hj⟩ ∉ S) :
    wv G (σ ⟨j, hj⟩) (pre σ (i + 1)) ≤ cutw G S := by
  classical
  have hex : ∃ p, i < p ∧ p ≤ j ∧ Act σ S p := by
    by_contra hno
    push Not at hno
    have := same_side σ S j hj i hij.le (fun p hp hpj => hno p hp hpj)
    tauto
  obtain ⟨k, hik, hkj, hk⟩ := hex
  have hkn : k < n := by omega
  have hA := core_A G σ S hnn hleg k hkn hk
  have hcr : crossIn G σ S (k + 1) ≤ cutw G S := by
    unfold crossIn cutw CapGraph.uSum
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => hnn e)
    intro e he
    exact (Finset.mem_filter.1 he).2.1
  have hmono : wv G (σ ⟨j, hj⟩) (pre σ (i + 1)) ≤ wv G (σ ⟨j, hj⟩) (pre σ k) :=
    wv_mono G _ _ (fun v hv => by rw [mem_pre] at hv ⊢; omega) hnn _
  rcases Nat.eq_or_lt_of_le hkj with h | h
  · subst h
    linarith
  · have hk1 : 1 ≤ k := by omega
    have := hleg k j hkn hj hk1 h
    linarith

end core

lemma hleg_of_legal (G : Graph n m) (σ : Fin n ≃ Fin n) (hσ : G.IsLegalOrdering σ) :
    ∀ k l (hk : k < n) (hl : l < n), 1 ≤ k → k < l →
      wv G (σ ⟨l, hl⟩) (pre σ k) ≤ wv G (σ ⟨k, hk⟩) (pre σ k) := by
  classical
  intro k l hk hl hk1 hkl
  have h := hσ ⟨k, hk⟩ ⟨l, hl⟩ hk1 (by exact_mod_cast hkl)
  have hP : (Finset.univ.filter (fun k' : Fin n => k' < ⟨k, hk⟩)).map σ.toEmbedding = pre σ k := by
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, mem_pre,
      Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa [Fin.lt_def] using ha
    · intro hv
      exact ⟨σ.symm v, hv, by simp⟩
  rw [hP] at h
  have hl' : σ ⟨l, hl⟩ ∉ pre σ k := by rw [mem_pre]; simp; omega
  have hk' : σ ⟨k, hk⟩ ∉ pre σ k := by rw [mem_pre]; simp
  have e1 := @delta_inter n m (fun a b => Classical.propDecidable (a = b)) G (σ ⟨l, hl⟩) (pre σ k) hl'
  have e2 := @delta_inter n m (fun a b => Classical.propDecidable (a = b)) G (σ ⟨k, hk⟩) (pre σ k) hk'
  rw [e1, e2] at h
  exact h

end SunMinCut.Dev.CF

namespace SunMinCut.Cactus
open SunMinCut.Dev.CF

theorem chk_capforest_36 (n m : ℕ) (hn : 2 ≤ n) (G : Graph n m) (hpos : Positive G)
    (hconn : Connected G) (σ : Fin n ≃ Fin n) (hσ : G.IsLegalOrdering σ) (e : Fin m)
    (he : ¬ (G.ends e).IsDiag) (S : Finset (Fin n))
    (hS : (∃ a ∈ G.ends e, a ∈ S) ∧ ∃ b ∈ G.ends e, b ∉ S) :
    capforestLabel G σ e ≤ cutw G S := by
  classical
  have hnn : ∀ e, 0 ≤ G.u e := fun e => (hpos e).le
  have hleg := hleg_of_legal G σ hσ
  unfold capforestLabel
  set p := Quot.out (G.ends e) with hp
  have hends : G.ends e = s(p.1, p.2) := (Quot.out_eq (G.ends e)).symm
  have hxy : p.1 ≠ p.2 := by
    intro h; apply he; rw [hends, h]; exact Sym2.mk_isDiag_iff.2 rfl
  -- a, b
  have key : ∀ a b : Fin n, G.ends e = s(a, b) → (σ.symm a).val < (σ.symm b).val →
      (∑ e' ∈ Finset.univ.filter (fun e' => ∃ z, G.ends e' = s(z, b) ∧ σ.symm z < σ.symm a), G.u e') +
        ∑ e' ∈ Finset.univ.filter (fun e' => G.ends e' = G.ends e ∧ e' ≤ e), G.u e' ≤ cutw G S := by
    intro a b hab hlt
    have hne : a ≠ b := fun h => by
      subst h
      have : ¬ (G.ends e).IsDiag := he
      rw [hab] at this; exact this (Sym2.mk_isDiag_iff.2 rfl)
    have hsep : a ∈ S ↔ b ∉ S := by
      obtain ⟨⟨p, hp, hpS⟩, ⟨q, hq, hqS⟩⟩ := hS
      rw [hab, Sym2.mem_iff] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> tauto
    have hi : (σ.symm a).val < n := (σ.symm a).isLt
    have hj : (σ.symm b).val < n := (σ.symm b).isLt
    have hcore := core_B G σ S hnn hleg (σ.symm a).val (σ.symm b).val hi hj hlt (by simpa using hsep)
    simp only [Fin.eta, Equiv.apply_symm_apply] at hcore
    refine le_trans ?_ hcore
    unfold wv
    rw [← Finset.sum_union]
    · apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => hnn e)
      intro e' he'
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_pre] at he' ⊢
      rcases he' with ⟨z, hz, hlt'⟩ | ⟨hends', _⟩
      · exact ⟨z, by have := Fin.lt_def.1 hlt'; omega, by rw [hz, Sym2.eq_swap]⟩
      · exact ⟨a, by omega, by rw [hends', hab, Sym2.eq_swap]⟩
    · rw [Finset.disjoint_left]
      intro e' h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨z, hz, hlt'⟩ := h1
      have : s(z, b) = s(a, b) := by rw [← hz, h2.1, hab]
      rw [Sym2.eq_iff] at this
      rcases this with ⟨rfl, _⟩ | this
      · exact lt_irrefl _ hlt'
      · exact absurd this.2.symm hne
  by_cases hlt : σ.symm p.1 < σ.symm p.2
  · simp only [hlt, if_true]
    exact key p.1 p.2 hends (Fin.lt_def.1 hlt)
  · have hlt2 : σ.symm p.2 < σ.symm p.1 := by
      rcases lt_trichotomy (σ.symm p.1) (σ.symm p.2) with h | h | h
      · exact absurd h hlt
      · exact absurd (σ.symm.injective h) hxy
      · exact h
    simp only [hlt, if_false]
    exact key p.2 p.1 (by rw [hends, Sym2.eq_swap]) (Fin.lt_def.1 hlt2)

end SunMinCut.Cactus
end

open SunMinCut.Cactus in
theorem solution : type_of% @SunMinCut.Cactus.chk_capforest_36 := @SunMinCut.Cactus.chk_capforest_36
