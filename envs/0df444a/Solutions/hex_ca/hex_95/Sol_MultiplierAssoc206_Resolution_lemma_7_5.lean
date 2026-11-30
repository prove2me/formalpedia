-- Prove2me | solution 1 for MultiplierAssoc206.Resolution.lemma_7_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:08:03.413433+00:00
-- url     : https://prove2.me/submissions/011c5da4-db90-4c85-b334-c3ad1f8608fb

import Mathlib
import Definitions.hex_86.hex_23.Def_MultiplierAssoc206_Resolution_Rho
open Classical
namespace MultiplierAssoc206.Resolution.R75
open MultiplierAssoc206.Resolution
theorem bitsVal_single {n : ℕ} (a : Fin n) :
    bitsVal (fun i : Fin n => decide (i = a)) = 2 ^ (a : ℕ) := by
  unfold bitsVal
  simp
theorem out_ne_of_lt {n : ℕ} (Mn : MulEncoding n) (hMn : Mn.IsExact) (c c' : Fin (2 * n))
    (hcc : c < c') : Mn.out c ≠ Mn.out c' := by
  intro h
  have hcc' : (c : ℕ) < c' := hcc
  have hc' := c'.2
  let a : Fin n := ⟨min (c : ℕ) (n - 1), by omega⟩
  let b : Fin n := ⟨(c : ℕ) - min (c : ℕ) (n - 1), by omega⟩
  have hab : (a : ℕ) + b = c := by simp only [a, b]; omega
  have h1 := hMn.2 (fun i => decide (i = a)) (fun i => decide (i = b)) c
  have h2 := hMn.2 (fun i => decide (i = a)) (fun i => decide (i = b)) c'
  rw [h] at h1
  rw [h1, bitsVal_single, bitsVal_single, ← pow_add, hab, Nat.testBit_two_pow_self,
    Nat.testBit_two_pow_of_ne (by omega)] at h2
  exact absurd h2 (by decide)
theorem out_injective {n : ℕ} (Mn : MulEncoding n) (hMn : Mn.IsExact) :
    Function.Injective Mn.out := by
  intro c c' h
  rcases lt_trichotomy c c' with hlt | heq | hgt
  · exact absurd h (out_ne_of_lt Mn hMn c c' hlt)
  · exact heq
  · exact absurd h.symm (out_ne_of_lt Mn hMn c' c hgt)
section
variable (Mul : (n : ℕ) → MulEncoding n) (n : ℕ) {U V : Type} [Fintype U] [Fintype V]
  {E : Finset (U × V)} {g n₀ : ℕ} (M : IndexMaps E g n₀)
theorem rho_xy_out (hinj : Function.Injective (Mul n).out) (k : Fin (2 * n)) :
    rho Mul n M (.xy ((Mul n).out k)) = rhoInnerXY M (k : ℕ) := by
  have h : ∃ c : Fin (2 * n), (Mul n).out c = (Mul n).out k := ⟨k, rfl⟩
  simp only [rho, dif_pos h]
  rw [hinj (Classical.choose_spec h)]
theorem rho_yz_out (hinj : Function.Injective (Mul n).out) (k : Fin (2 * n)) :
    rho Mul n M (.yz ((Mul n).out k)) = rhoInnerYZ M (k : ℕ) := by
  have h : ∃ c : Fin (2 * n), (Mul n).out c = (Mul n).out k := ⟨k, rfl⟩
  simp only [rho, dif_pos h]
  rw [hinj (Classical.choose_spec h)]
theorem nfz_xy (i j : Fin n) : ¬ ForcedZero (restrXY Mul n M) i j ↔
    (∃ u, M.i u = (i : ℕ)) ∧ (∃ e, M.j e = (j : ℕ)) := by
  unfold ForcedZero restrXY
  simp only [rho]
  by_cases h1 : ∃ u, M.i u = (i : ℕ) <;> by_cases h2 : ∃ e, M.j e = (j : ℕ) <;> simp [h1, h2]
theorem nfz_yz (i j : Fin n) : ¬ ForcedZero (restrYZ Mul n M) i j ↔
    (∃ e, M.j e = (i : ℕ)) ∧ (∃ v, M.k v = (j : ℕ)) := by
  unfold ForcedZero restrYZ
  simp only [rho]
  by_cases h1 : ∃ e, M.j e = (i : ℕ) <;> by_cases h2 : ∃ v, M.k v = (j : ℕ) <;> simp [h1, h2]
theorem rhoInnerXY_ne {c : ℕ} (h : rhoInnerXY M c ≠ some false) :
    (∃ v, M.cxy v = c) ∨ ∃ (u : U) (e : Edge E), u ≠ e.1.1 ∧ M.i u + M.j e = c := by
  unfold rhoInnerXY at h
  split_ifs at h with h1 h2 h3
  · exact Or.inl h1
  · exact absurd rfl h
  · exact Or.inr h3
  · exact absurd rfl h
theorem rhoInnerYZ_ne {c : ℕ} (h : rhoInnerYZ M c ≠ some false) :
    (∃ u, M.cyz u = c) ∨ ∃ (e : Edge E) (v : V), v ≠ e.1.2 ∧ M.j e + M.k v = c := by
  unfold rhoInnerYZ at h
  split_ifs at h with h1 h2 h3
  · exact Or.inl h1
  · exact absurd rfl h
  · exact Or.inr h3
  · exact absurd rfl h
end
section Setup
variable {U V : Type} [Fintype U] [Fintype V]
theorem mem_star_inr {E : Finset (U × V)} (v : V) (e : Edge E) :
    e ∈ star E (Sum.inr v) ↔ e.1.2 = v := by
  unfold star; rw [Finset.mem_filter]; simp [Incident]
theorem mem_star_inl {E : Finset (U × V)} (u : U) (e : Edge E) :
    e ∈ star E (Sum.inl u) ↔ e.1.1 = u := by
  unfold star; rw [Finset.mem_filter]; simp [Incident]
theorem two_pow_strip (m : ℕ) : m + 1 < 2 ^ (stripWidth m - 1) := by
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) (m + 2)
  have : stripWidth m - 1 = Nat.clog 2 (m + 2) + 1 := by unfold stripWidth; omega
  rw [this, pow_succ]; omega
theorem star_inr_card_le (E : Finset (U × V)) (v : V) :
    (star E (Sum.inr v)).card ≤ Fintype.card U := by
  calc (star E (Sum.inr v)).card ≤ (Finset.univ : Finset U).card := by
        apply Finset.card_le_card_of_injOn (fun e => e.1.1)
        · intro a _; simp
        · intro e he e' he' h
          rw [Finset.mem_coe, mem_star_inr] at he he'
          exact Subtype.ext (Prod.ext h (he.trans he'.symm))
    _ = Fintype.card U := Finset.card_univ
theorem star_inl_card_le (E : Finset (U × V)) (u : U) :
    (star E (Sum.inl u)).card ≤ Fintype.card V := by
  calc (star E (Sum.inl u)).card ≤ (Finset.univ : Finset V).card := by
        apply Finset.card_le_card_of_injOn (fun e => e.1.2)
        · intro a _; simp
        · intro e he e' he' h
          rw [Finset.mem_coe, mem_star_inl] at he he'
          exact Subtype.ext (Prod.ext (he.trans he'.symm) h)
    _ = Fintype.card V := Finset.card_univ
variable {E : Finset (U × V)} {g n₀ : ℕ} (M : IndexMaps E g n₀)
theorem edge_of_v (hE : NoIsolated E) (v : V) : ∃ e : Edge E, e.1.2 = v := by
  obtain ⟨e, he⟩ := hE (Sum.inr v)
  rw [mem_star_inr] at he
  exact ⟨e, he⟩
theorem edge_of_u (hE : NoIsolated E) (u : U) : ∃ e : Edge E, e.1.1 = u := by
  obtain ⟨e, he⟩ := hE (Sum.inl u)
  rw [mem_star_inl] at he
  exact ⟨e, he⟩
theorem i_lt (hE : NoIsolated E) (u : U) : M.i u < n₀ := by
  obtain ⟨e, _⟩ := edge_of_u hE u; have := M.lt_n₀ u e e.1.2; omega
theorem j_lt (e : Edge E) : M.j e < n₀ := by
  have := M.lt_n₀ e.1.1 e e.1.2; omega
theorem k_lt (hE : NoIsolated E) (v : V) : M.k v < n₀ := by
  obtain ⟨e, _⟩ := edge_of_v hE v; have := M.lt_n₀ e.1.1 e v; omega
theorem cxy_eq (hE : NoIsolated E) (v : V) :
    ∃ e : Edge E, e.1.2 = v ∧ M.i e.1.1 + M.j e = M.cxy v := by
  obtain ⟨e, he⟩ := edge_of_v hE v
  subst he; exact ⟨e, rfl, M.xy_common e⟩
theorem cyz_eq (hE : NoIsolated E) (u : U) :
    ∃ e : Edge E, e.1.1 = u ∧ M.j e + M.k e.1.2 = M.cyz u := by
  obtain ⟨e, he⟩ := edge_of_u hE u
  subst he; exact ⟨e, rfl, M.yz_common e⟩
theorem cxy_lt (hE : NoIsolated E) (v : V) : M.cxy v < n₀ := by
  obtain ⟨e, he, h⟩ := cxy_eq M hE v; have := M.lt_n₀ e.1.1 e v; omega
theorem cyz_lt (hE : NoIsolated E) (u : U) : M.cyz u < n₀ := by
  obtain ⟨e, he, h⟩ := cyz_eq M hE u; have := M.lt_n₀ u e e.1.2; omega
theorem K_eq_xy (hE : NoIsolated E) (v : V) : M.cxy v + M.k v = M.K := by
  obtain ⟨e, he⟩ := edge_of_v hE v
  subst he; have := M.K_spec e; have := M.xy_common e; omega
theorem K_eq_yz (hE : NoIsolated E) (u : U) : M.i u + M.cyz u = M.K := by
  obtain ⟨e, he⟩ := edge_of_u hE u
  subst he; have := M.K_spec e; have := M.yz_common e; omega
theorem dvd_cxy (hE : NoIsolated E) (v : V) : g ∣ M.cxy v := by
  obtain ⟨e, _, h⟩ := cxy_eq M hE v; rw [← h]; exact dvd_add (M.i_dvd _) (M.j_dvd _)
theorem dvd_cyz (hE : NoIsolated E) (u : U) : g ∣ M.cyz u := by
  obtain ⟨e, _, h⟩ := cyz_eq M hE u; rw [← h]; exact dvd_add (M.j_dvd _) (M.k_dvd _)
theorem dvd_K (hE : NoIsolated E) (v : V) : g ∣ M.K := by
  rw [← K_eq_xy M hE v]; exact dvd_add (dvd_cxy M hE v) (M.k_dvd v)
end Setup
theorem pair_inj (n : ℕ) : Function.Injective (fun p : Fin n × Fin n => ((p.1 : ℕ), (p.2 : ℕ))) := by
  intro p q h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
section Inner
variable (Mul : (n : ℕ) → MulEncoding n) (n : ℕ) {U V : Type} [Fintype U] [Fintype V]
  {E : Finset (U × V)} {g n₀ : ℕ} (M : IndexMaps E g n₀)
theorem L_xy1 (i j : Fin n) (h : ¬ ForcedZero (restrXY Mul n M) i j) : g ∣ (i : ℕ) + j := by
  obtain ⟨⟨u, hu⟩, ⟨e, he⟩⟩ := (nfz_xy Mul n M i j).1 h
  rw [← hu, ← he]; exact dvd_add (M.i_dvd u) (M.j_dvd e)
theorem L_yz1 (i j : Fin n) (h : ¬ ForcedZero (restrYZ Mul n M) i j) : g ∣ (i : ℕ) + j := by
  obtain ⟨⟨e, he⟩, ⟨v, hv⟩⟩ := (nfz_yz Mul n M i j).1 h
  rw [← he, ← hv]; exact dvd_add (M.j_dvd e) (M.k_dvd v)
theorem L_xy2 (hE : NoIsolated E) (hn : n₀ ≤ n) (v : V) :
    (freeInColumn (restrXY Mul n M) (M.cxy v)).image (fun p => ((p.1 : ℕ), (p.2 : ℕ))) =
      (star E (Sum.inr v)).image (fun e => (M.i e.1.1, M.j e)) := by
  ext ⟨a, b⟩
  simp only [Finset.mem_image, freeInColumn, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_star_inr, mem_star_inl, Prod.mk.injEq]
  constructor
  · rintro ⟨p, ⟨hp, hsum⟩, rfl, rfl⟩
    rw [nfz_xy] at hp
    obtain ⟨⟨u, hu⟩, ⟨e, he⟩⟩ := hp
    obtain ⟨e₀, he₀, hc₀⟩ := cxy_eq M hE v
    have hue : u = e.1.1 := by
      by_contra hne
      have := M.xy_own u e hne e₀.1.1 e₀ (by
        intro h; simp only [Prod.mk.injEq] at h; exact hne (by rw [← h.1, h.2]))
      omega
    subst hue
    have := M.xy_common e
    exact ⟨e, M.cxy_inj (by omega), hu, he⟩
  · rintro ⟨e, hev, rfl, rfl⟩
    have h1 := i_lt M hE e.1.1
    have h2 := j_lt M e
    refine ⟨(⟨M.i e.1.1, by omega⟩, ⟨M.j e, by omega⟩), ⟨?_, ?_⟩, rfl, rfl⟩
    · rw [nfz_xy]; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · have := M.xy_common e; rw [hev] at this; simpa using this
theorem L_yz2 (hE : NoIsolated E) (hn : n₀ ≤ n) (u : U) :
    (freeInColumn (restrYZ Mul n M) (M.cyz u)).image (fun p => ((p.1 : ℕ), (p.2 : ℕ))) =
      (star E (Sum.inl u)).image (fun e => (M.j e, M.k e.1.2)) := by
  ext ⟨a, b⟩
  simp only [Finset.mem_image, freeInColumn, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_star_inr, mem_star_inl, Prod.mk.injEq]
  constructor
  · rintro ⟨p, ⟨hp, hsum⟩, rfl, rfl⟩
    rw [nfz_yz] at hp
    obtain ⟨⟨e, he⟩, ⟨v, hv⟩⟩ := hp
    obtain ⟨e₀, he₀, hc₀⟩ := cyz_eq M hE u
    have hve : v = e.1.2 := by
      by_contra hne
      have := M.yz_own e v hne e₀ e₀.1.2 (by
        intro h; simp only [Prod.mk.injEq] at h; exact hne (by rw [← h.2, h.1]))
      omega
    subst hve
    have := M.yz_common e
    exact ⟨e, M.cyz_inj (by omega), he, hv⟩
  · rintro ⟨e, heu, rfl, rfl⟩
    have h1 := k_lt M hE e.1.2
    have h2 := j_lt M e
    refine ⟨(⟨M.j e, by omega⟩, ⟨M.k e.1.2, by omega⟩), ⟨?_, ?_⟩, rfl, rfl⟩
    · rw [nfz_yz]; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · have := M.yz_common e; rw [heu] at this; simpa using this
theorem L_xy3 (c : ℕ) : ∀ p ∈ freeInColumn (restrXY Mul n M) c,
    (restrXY Mul n M).1 p.1 = some true ∧ (restrXY Mul n M).2 p.2 = none := by
  intro p hp
  simp only [freeInColumn, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨⟨u, hu⟩, ⟨e, he⟩⟩ := (nfz_xy Mul n M p.1 p.2).1 hp.1
  constructor
  · simp only [restrXY, rho]; exact congrArg some (decide_eq_true ⟨u, hu⟩)
  · simp only [restrXY, rho]; rw [if_pos ⟨e, he⟩]
theorem L_yz3 (c : ℕ) : ∀ p ∈ freeInColumn (restrYZ Mul n M) c,
    (restrYZ Mul n M).1 p.1 = none ∧ (restrYZ Mul n M).2 p.2 = some true := by
  intro p hp
  simp only [freeInColumn, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨⟨e, he⟩, ⟨v, hv⟩⟩ := (nfz_yz Mul n M p.1 p.2).1 hp.1
  constructor
  · simp only [restrYZ, rho]; rw [if_pos ⟨e, he⟩]
  · simp only [restrYZ, rho]; exact congrArg some (decide_eq_true ⟨v, hv⟩)
theorem L_xy4 (c : ℕ) (hc : ∀ v : V, c ≠ M.cxy v) :
    (freeInColumn (restrXY Mul n M) c).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  simp only [freeInColumn, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  obtain ⟨hp, hps⟩ := hp; obtain ⟨hq, hqs⟩ := hq
  rw [nfz_xy] at hp hq
  obtain ⟨⟨u, hu⟩, ⟨e, he⟩⟩ := hp
  obtain ⟨⟨u', hu'⟩, ⟨e', he'⟩⟩ := hq
  have hne : u ≠ e.1.1 := by
    rintro rfl; exact hc e.1.2 (by have := M.xy_common e; omega)
  have heq : (u', e') = (u, e) := by
    by_contra h; exact M.xy_own u e hne u' e' h (by omega)
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
theorem L_yz4 (c : ℕ) (hc : ∀ u : U, c ≠ M.cyz u) :
    (freeInColumn (restrYZ Mul n M) c).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  simp only [freeInColumn, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  obtain ⟨hp, hps⟩ := hp; obtain ⟨hq, hqs⟩ := hq
  rw [nfz_yz] at hp hq
  obtain ⟨⟨e, he⟩, ⟨v, hv⟩⟩ := hp
  obtain ⟨⟨e', he'⟩, ⟨v', hv'⟩⟩ := hq
  have hne : v ≠ e.1.2 := by
    rintro rfl; exact hc e.1.1 (by have := M.yz_common e; omega)
  have heq : (e', v') = (e, v) := by
    by_contra h; exact M.yz_own e v hne e' v' h (by omega)
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
theorem card_free_xy (hE : NoIsolated E) (hn : n₀ ≤ n) (v : V) :
    (freeInColumn (restrXY Mul n M) (M.cxy v)).card ≤ Fintype.card U := by
  rw [← Finset.card_image_of_injective _ (pair_inj n), L_xy2 Mul n M hE hn v]
  exact Finset.card_image_le.trans (star_inr_card_le E v)
theorem card_free_yz (hE : NoIsolated E) (hn : n₀ ≤ n) (u : U) :
    (freeInColumn (restrYZ Mul n M) (M.cyz u)).card ≤ Fintype.card V := by
  rw [← Finset.card_image_of_injective _ (pair_inj n), L_yz2 Mul n M hE hn u]
  exact Finset.card_image_le.trans (star_inl_card_le E u)
theorem xxyz_ne (hinj : Function.Injective (Mul n).out) (a : Fin (2 * n))
    (h : (restrXYZ Mul n M).1 a ≠ some false) : rhoInnerXY M (a : ℕ) ≠ some false := by
  simp only [restrXYZ] at h; rwa [rho_xy_out Mul n M hinj] at h
theorem zxyz_ne (b : Fin (2 * n)) (h : (restrXYZ Mul n M).2 b ≠ some false) :
    ∃ v, M.k v = (b : ℕ) := by
  simp only [restrXYZ] at h
  split_ifs at h with hbn
  · simp only [rho] at h; by_contra hno; exact h (by simp [hno])
  · exact absurd rfl h
theorem yxyz'_ne (hinj : Function.Injective (Mul n).out) (b : Fin (2 * n))
    (h : (restrXYZ' Mul n M).2 b ≠ some false) : rhoInnerYZ M (b : ℕ) ≠ some false := by
  simp only [restrXYZ'] at h; rwa [rho_yz_out Mul n M hinj] at h
theorem xxyz'_ne (a : Fin (2 * n)) (h : (restrXYZ' Mul n M).1 a ≠ some false) :
    ∃ u, M.i u = (a : ℕ) := by
  simp only [restrXYZ'] at h
  split_ifs at h with hbn
  · simp only [rho] at h; by_contra hno; exact h (by simp [hno])
  · exact absurd rfl h
end Inner
section Sparse
variable (Mul : (n : ℕ) → MulEncoding n) (n : ℕ) {U V : Type} [Fintype U] [Fintype V]
  {E : Finset (U × V)} {n₀ : ℕ} (m : ℕ) (M : IndexMaps E (stripWidth m) n₀)
theorem gs_xy (hU : Fintype.card U = m + 1) (hE : NoIsolated E) (hn : n₀ ≤ n) :
    IsGSparse (stripWidth m) (restrXY Mul n M) := by
  refine ⟨L_xy1 Mul n M, fun c _ => ?_⟩
  have h2 := two_pow_strip m
  by_cases hc : ∃ v, c = M.cxy v
  · obtain ⟨v, rfl⟩ := hc; have := card_free_xy Mul n M hE hn v; omega
  · have := L_xy4 Mul n M c (fun v h => hc ⟨v, h⟩); omega
theorem gs_yz (hU : Fintype.card U = m + 1) (hV : Fintype.card V = m) (hE : NoIsolated E)
    (hn : n₀ ≤ n) : IsGSparse (stripWidth m) (restrYZ Mul n M) := by
  refine ⟨L_yz1 Mul n M, fun c _ => ?_⟩
  have h2 := two_pow_strip m
  by_cases hc : ∃ u, c = M.cyz u
  · obtain ⟨u, rfl⟩ := hc; have := card_free_yz Mul n M hE hn u; omega
  · have := L_yz4 Mul n M c (fun u h => hc ⟨u, h⟩); omega
theorem gs_xyz (hV : Fintype.card V = m) (hE : NoIsolated E)
    (hinj : Function.Injective (Mul n).out) :
    IsGSparse (stripWidth m) (restrXYZ Mul n M) := by
  constructor
  · intro a b h
    have ha := xxyz_ne Mul n M hinj a (fun h' => h (Or.inl h'))
    obtain ⟨v, hv⟩ := zxyz_ne Mul n M b (fun h' => h (Or.inr h'))
    rcases rhoInnerXY_ne M ha with ⟨v', hv'⟩ | ⟨u, e, -, hue⟩
    · rw [← hv', ← hv]; exact dvd_add (dvd_cxy M hE v') (M.k_dvd v)
    · rw [← hue, ← hv]; exact dvd_add (dvd_add (M.i_dvd u) (M.j_dvd e)) (M.k_dvd v)
  · intro c _
    have h2 := two_pow_strip m
    have hsub : (freeInColumn (restrXYZ Mul n M) c).image (fun p => (p.2 : ℕ)) ⊆
        Finset.univ.image M.k := by
      intro x hx
      simp only [Finset.mem_image, freeInColumn, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx ⊢
      obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hx
      exact zxyz_ne Mul n M p.2 (fun h' => hp (Or.inr h'))
    have hcard : (freeInColumn (restrXYZ Mul n M) c).card =
        ((freeInColumn (restrXYZ Mul n M) c).image (fun p => (p.2 : ℕ))).card := by
      rw [Finset.card_image_of_injOn]
      intro p hp q hq h
      simp only [Finset.coe_filter, freeInColumn, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hp hq h
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext h)
    have := Finset.card_le_card hsub
    have h3 : (Finset.univ.image M.k).card ≤ Fintype.card V :=
      Finset.card_image_le.trans (by simp)
    omega
theorem gs_xyz' (hU : Fintype.card U = m + 1) (hE : NoIsolated E)
    (hinj : Function.Injective (Mul n).out) :
    IsGSparse (stripWidth m) (restrXYZ' Mul n M) := by
  constructor
  · intro a b h
    obtain ⟨u, hu⟩ := xxyz'_ne Mul n M a (fun h' => h (Or.inl h'))
    have hb := yxyz'_ne Mul n M hinj b (fun h' => h (Or.inr h'))
    rcases rhoInnerYZ_ne M hb with ⟨u', hu'⟩ | ⟨e, v, -, hev⟩
    · rw [← hu', ← hu]; exact dvd_add (M.i_dvd u) (dvd_cyz M hE u')
    · rw [← hev, ← hu]; exact dvd_add (M.i_dvd u) (dvd_add (M.j_dvd e) (M.k_dvd v))
  · intro c _
    have h2 := two_pow_strip m
    have hsub : (freeInColumn (restrXYZ' Mul n M) c).image (fun p => (p.1 : ℕ)) ⊆
        Finset.univ.image M.i := by
      intro x hx
      simp only [Finset.mem_image, freeInColumn, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx ⊢
      obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hx
      exact xxyz'_ne Mul n M p.1 (fun h' => hp (Or.inl h'))
    have hcard : (freeInColumn (restrXYZ' Mul n M) c).card =
        ((freeInColumn (restrXYZ' Mul n M) c).image (fun p => (p.1 : ℕ))).card := by
      rw [Finset.card_image_of_injOn]
      intro p hp q hq h
      simp only [Finset.coe_filter, freeInColumn, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hp hq h
      exact Prod.ext (Fin.ext h) (Fin.ext (by omega))
    have := Finset.card_le_card hsub
    have h3 : (Finset.univ.image M.i).card ≤ Fintype.card U :=
      Finset.card_image_le.trans (by simp)
    omega
end Sparse
end MultiplierAssoc206.Resolution.R75
open MultiplierAssoc206.Resolution
theorem solution (Mul : (n : ℕ) → MulEncoding n) (hMul : StripLocal Mul)
    (m : ℕ) {U V : Type} [Fintype U] [Fintype V] (hU : Fintype.card U = m + 1)
    (hV : Fintype.card V = m) (E : Finset (U × V)) (hE : NoIsolated E)
    {n₀ : ℕ} (M : IndexMaps E (stripWidth m) n₀) (n : ℕ) (hn : n₀ ≤ n) :
    ((∀ i j : Fin n, ¬ ForcedZero (restrXY Mul n M) i j → stripWidth m ∣ (i : ℕ) + j) ∧
      (∀ v : V, (freeInColumn (restrXY Mul n M) (M.cxy v)).image
          (fun p => ((p.1 : ℕ), (p.2 : ℕ))) =
        (star E (Sum.inr v)).image (fun e => (M.i e.1.1, M.j e))) ∧
      (∀ v : V, ∀ p ∈ freeInColumn (restrXY Mul n M) (M.cxy v),
        (restrXY Mul n M).1 p.1 = some true ∧ (restrXY Mul n M).2 p.2 = none) ∧
      (∀ c : ℕ, stripWidth m ∣ c → (∀ v : V, c ≠ M.cxy v) →
        (freeInColumn (restrXY Mul n M) c).card ≤ 1)) ∧
    ((∀ i j : Fin n, ¬ ForcedZero (restrYZ Mul n M) i j → stripWidth m ∣ (i : ℕ) + j) ∧
      (∀ u : U, (freeInColumn (restrYZ Mul n M) (M.cyz u)).image
          (fun p => ((p.1 : ℕ), (p.2 : ℕ))) =
        (star E (Sum.inl u)).image (fun e => (M.j e, M.k e.1.2))) ∧
      (∀ u : U, ∀ p ∈ freeInColumn (restrYZ Mul n M) (M.cyz u),
        (restrYZ Mul n M).1 p.1 = none ∧ (restrYZ Mul n M).2 p.2 = some true) ∧
      (∀ c : ℕ, stripWidth m ∣ c → (∀ u : U, c ≠ M.cyz u) →
        (freeInColumn (restrYZ Mul n M) c).card ≤ 1)) ∧
    (IsGSparse (stripWidth m) (restrXY Mul n M) ∧ IsGSparse (stripWidth m) (restrYZ Mul n M) ∧
      IsGSparse (stripWidth m) (restrXYZ Mul n M) ∧
      IsGSparse (stripWidth m) (restrXYZ' Mul n M)) := by
  have hinj := MultiplierAssoc206.Resolution.R75.out_injective (Mul n) (hMul.1 n)
  open MultiplierAssoc206.Resolution.R75 in
  exact ⟨⟨L_xy1 Mul n M, L_xy2 Mul n M hE hn, fun v => L_xy3 Mul n M _,
      fun c _ hc => L_xy4 Mul n M c hc⟩,
    ⟨L_yz1 Mul n M, L_yz2 Mul n M hE hn, fun u => L_yz3 Mul n M _,
      fun c _ hc => L_yz4 Mul n M c hc⟩,
    ⟨gs_xy Mul n m M hU hE hn, gs_yz Mul n m M hU hV hE hn, gs_xyz Mul n m M hV hE hinj,
      gs_xyz' Mul n m M hU hE hinj⟩⟩
