-- Prove2me | solution 1 for AHU.UnionFind.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-14T15:06:20.64319+00:00
-- url     : https://prove2.me/submissions/0f338399-c0a0-443b-9d75-9914a48c1837

import Mathlib
import Definitions.hex_95.hex_e3.Def_AHU_UnionFind_Algorithm43
import Definitions.hex_9f.hex_dc.Def_AHU_UnionFind_Rank
import Theorems.hex_39.hex_60.Thm_AHU_UnionFind_lemma_4_1

open AHU.UnionFind

namespace Lemma42Helper

lemma anc_add {V : Type*} (f : V → Option V) (v : V) (d₁ d₂ : ℕ) :
    anc f v (d₁ + d₂) = (anc f v d₁).bind (fun u => anc f u d₂) := by
  induction d₂ with
  | zero => simp [anc]
  | succ d₂ ih =>
    rw [← Nat.add_assoc]
    change (anc f v (d₁ + d₂)).bind f = _
    rw [ih, Option.bind_assoc]
    rfl

lemma anc_succ_left {V : Type*} (f : V → Option V) (v : V) (d : ℕ) :
    anc f v (d + 1) = (f v).bind (fun u => anc f u d) := by
  rw [Nat.add_comm, anc_add]
  rfl

lemma anc_eq_some_of_add {V : Type*} {f : V → Option V} {v u w : V} {d₁ d₂ : ℕ}
    (h₁ : anc f v d₁ = some u) (h₂ : anc f u d₂ = some w) :
    anc f v (d₁ + d₂) = some w := by
  rw [anc_add, h₁]
  exact h₂

lemma anc_none_of_root {V : Type*} {f : V → Option V} {r : V} (hr : f r = none)
    {d : ℕ} (hd : 0 < d) : anc f r d = none := by
  cases d with
  | zero => omega
  | succ d => rw [anc_succ_left, hr]; rfl

lemma anc_root_unique {V : Type*} {f : V → Option V} {v r₁ r₂ : V} {d₁ d₂ : ℕ}
    (h₁ : anc f v d₁ = some r₁) (h₂ : anc f v d₂ = some r₂)
    (hr₁ : f r₁ = none) (hr₂ : f r₂ = none) :
    d₁ = d₂ ∧ r₁ = r₂ := by
  by_cases hlt : d₁ < d₂
  · have hsub : d₁ + (d₂ - d₁) = d₂ := by omega
    rw [← hsub, anc_add, h₁] at h₂
    have hnone := anc_none_of_root hr₁ (d := d₂ - d₁) (by omega)
    simp [hnone] at h₂
  · by_cases hgt : d₂ < d₁
    · have hsub : d₂ + (d₁ - d₂) = d₁ := by omega
      rw [← hsub, anc_add, h₂] at h₁
      have hnone := anc_none_of_root hr₂ (d := d₁ - d₂) (by omega)
      simp [hnone] at h₁
    · have heq : d₁ = d₂ := by omega
      subst heq
      rw [h₁] at h₂
      exact ⟨rfl, Option.some.inj h₂⟩

def IsForest {n : ℕ} (f : Fin n → Option (Fin n)) : Prop :=
  ∀ v : Fin n, ∃ r : Fin n, f r = none ∧ IsDesc f v r

lemma anc_self_imp_zero {n : ℕ} {f : Fin n → Option (Fin n)} (hf : IsForest f)
    {v : Fin n} {d : ℕ} (h : anc f v d = some v) : d = 0 := by
  by_contra hd0
  rcases hf v with ⟨r, hr, k, hk⟩
  have hk2 : anc f v (d + k) = some r := anc_eq_some_of_add h hk
  have heq := (anc_root_unique hk hk2 hr hr).1
  omega

lemma anc_le_of_eq_some {V : Type*} {f : V → Option V} {v w : V} {d i : ℕ}
    (h : anc f v d = some w) (hi : i ≤ d) :
    ∃ u : V, anc f v i = some u ∧ anc f u (d - i) = some w := by
  have hsub : i + (d - i) = d := by omega
  rw [← hsub, anc_add] at h
  cases hanc : anc f v i with
  | none => rw [hanc] at h; simp at h
  | some u => rw [hanc] at h; exact ⟨u, rfl, h⟩

lemma anc_dist_lt_n {n : ℕ} {f : Fin n → Option (Fin n)} (hf : IsForest f)
    {v w : Fin n} {d : ℕ} (h : anc f v d = some w) : d < n := by
  classical
  have hget : ∀ i : Fin (d + 1), ∃ u : Fin n, anc f v i.val = some u := by
    intro i
    rcases anc_le_of_eq_some h (Nat.le_of_lt_succ i.isLt) with ⟨u, hu, _⟩
    exact ⟨u, hu⟩
  choose g hg using hget
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · rcases anc_le_of_eq_some (hg j) (Nat.le_of_lt hlt) with ⟨u, hu, hdiff⟩
      rw [hg i] at hu
      have hu_eq : g i = u := Option.some.inj hu
      rw [← hu_eq, hij] at hdiff
      have hzero := anc_self_imp_zero hf hdiff
      omega
    · exact hne (Fin.ext heq)
    · rcases anc_le_of_eq_some (hg i) (Nat.le_of_lt hgt) with ⟨u, hu, hdiff⟩
      rw [hg j] at hu
      have hu_eq : g j = u := Option.some.inj hu
      rw [← hu_eq, ← hij] at hdiff
      have hzero := anc_self_imp_zero hf hdiff
      omega
  have hcard := Fintype.card_le_of_injective g hinj
  simp only [Fintype.card_fin] at hcard
  omega

lemma le_height_of_anc_gen {V : Type*} [Fintype V] {f : V → Option V} {v w : V} {d : ℕ}
    (hd : d ≤ Fintype.card V) (h : anc f w d = some v) : d ≤ height f v := by
  classical
  unfold height
  exact Nat.le_findGreatest hd ⟨w, h⟩

lemma exists_anc_height_gen {V : Type*} [Fintype V] (f : V → Option V) (v : V) :
    ∃ w : V, anc f w (height f v) = some v := by
  classical
  unfold height
  exact Nat.findGreatest_spec (P := fun d => ∃ w : V, anc f w d = some v) (m := 0) (Nat.zero_le _) ⟨v, rfl⟩

lemma le_height_of_anc {n : ℕ} {f : Fin n → Option (Fin n)} (hf : IsForest f)
    {v w : Fin n} {d : ℕ} (h : anc f w d = some v) : d ≤ height f v :=
  le_height_of_anc_gen (by simpa using Nat.le_of_lt (anc_dist_lt_n hf h)) h

lemma exists_anc_height {n : ℕ} {f : Fin n → Option (Fin n)} (v : Fin n) :
    ∃ w : Fin n, anc f w (height f v) = some v :=
  exists_anc_height_gen f v

lemma height_lt_of_proper_desc {n : ℕ} {f : Fin n → Option (Fin n)} (hf : IsForest f)
    {u v : Fin n} {k : ℕ} (hk : 0 < k) (huv : anc f u k = some v) :
    height f u < height f v := by
  rcases exists_anc_height (f := f) u with ⟨w, hw⟩
  have hle := le_height_of_anc hf (anc_eq_some_of_add hw huv)
  omega

lemma link_anc_of_anc {n : ℕ} {f : Fin n → Option (Fin n)} {small large : Fin n}
    (hsmall : f small = none) {w v : Fin n} {d : ℕ} (h : anc f w d = some v) :
    anc (Function.update f small (some large)) w d = some v := by
  induction d generalizing w with
  | zero => exact h
  | succ d ih =>
    rw [anc_succ_left] at h ⊢
    cases hfw : f w with
    | none => rw [hfw] at h; simp at h
    | some u =>
      rw [hfw] at h
      simp only [Option.bind_some] at h
      have hne : w ≠ small := by
        intro heq; subst heq; rw [hsmall] at hfw; simp at hfw
      rw [Function.update_of_ne hne, hfw]
      exact ih h

lemma link_anc_iff_of_ne_large {n : ℕ} {f : Fin n → Option (Fin n)} {small large v : Fin n}
    (hsmall : f small = none) (hlarge : f large = none) (hne : small ≠ large)
    (hv : v ≠ large) (w : Fin n) (d : ℕ) :
    anc (Function.update f small (some large)) w d = some v ↔ anc f w d = some v := by
  constructor
  · intro h
    induction d generalizing w with
    | zero => exact h
    | succ d ih =>
      rw [anc_succ_left] at h
      by_cases hws : w = small
      · subst hws
        rw [Function.update_self] at h
        simp only [Option.bind_some] at h
        have hflarge : Function.update f w (some large) large = none := by
          rw [Function.update_of_ne (Ne.symm hne), hlarge]
        cases d with
        | zero =>
          simp only [anc, Option.some.injEq] at h
          exact (hv h.symm).elim
        | succ d' =>
          rw [anc_none_of_root hflarge (Nat.succ_pos d')] at h
          simp at h
      · rw [Function.update_of_ne hws] at h
        cases hfw : f w with
        | none => rw [hfw] at h; simp at h
        | some u =>
          rw [hfw] at h
          simp only [Option.bind_some] at h
          rw [anc_succ_left, hfw]
          exact ih u h
  · exact link_anc_of_anc hsmall

lemma run_append_split {n : ℕ} {pc : Bool} {tie : ℕ → Bool} {m : ℕ}
    {s s'' : State n} {σ₁ σ₂ : List (Instr n)} {cost : ℕ}
    (h : RunWith pc tie m s (σ₁ ++ σ₂) cost s'') :
    ∃ m' s' c₁ c₂, cost = c₁ + c₂ ∧ RunWith pc tie m s σ₁ c₁ s' ∧ RunWith pc tie m' s' σ₂ c₂ s'' := by
  induction σ₁ generalizing m s cost with
  | nil =>
    exact ⟨m, s, 0, cost, (Nat.zero_add _).symm, RunWith.nil m s, h⟩
  | cons ins rest ih =>
    cases h with
    | @cons _ m₁ _ s₁ _ _ _ c c' hstep hrest =>
      rcases ih hrest with ⟨m', s', c₁, c₂, rfl, h1, h2⟩
      exact ⟨m', s', c + c₁, c₂, (Nat.add_assoc _ _ _).symm, RunWith.cons hstep h1, h2⟩

lemma union_run_inv {n : ℕ} {tie : ℕ → Bool} {τ : List (Instr n)} {cost : ℕ} {s : State n}
    (hunions : ∀ ins ∈ τ, ins.isUnion = true)
    (hrun : Run tie 0 (init n) τ cost s) :
    IsForest s.father ∧ ∀ v : Fin n, 2 ^ height s.father v ≤ (treeVerts s.father v).card := by
  induction τ using List.reverseRecOn generalizing cost s with
  | nil =>
    cases hrun
    refine ⟨fun v => ⟨v, rfl, 0, rfl⟩, ?_⟩
    intro v
    have hf : IsForest (init n).father := fun x => ⟨x, rfl, 0, rfl⟩
    have hh0 : height (init n).father v = 0 := by
      rcases exists_anc_height (f := (init n).father) v with ⟨w, hw⟩
      cases hval : height (init n).father v with
      | zero => rfl
      | succ d =>
        rw [hval, anc_succ_left] at hw
        simp [init] at hw
    rw [hh0, pow_zero]
    have hvmem : v ∈ treeVerts (init n).father v := by
      classical
      unfold treeVerts
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ v, 0, rfl⟩
    exact Finset.one_le_card.mpr ⟨v, hvmem⟩
  | append_singleton τ₁ ins ih =>
    rcases run_append_split hrun with ⟨m₁, s₁, c₁, c₂, _, hrun₁, hrun₂⟩
    have hunions₁ : ∀ x ∈ τ₁, x.isUnion = true := fun x hx => hunions x (List.mem_append_left _ hx)
    have hins : ins.isUnion = true := hunions ins (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    rcases ih hunions₁ hrun₁ with ⟨hforest₁, hpow₁⟩
    cases hrun₂ with
    | cons hstep hnil =>
      cases hnil
      cases hstep with
      | find => simp [Instr.isUnion] at hins
      | @union i j k ri rj hri hrj hne _ =>
        set sl := s₁.smallLarge ri rj (tie m₁)
        set small := sl.1
        set large := sl.2
        have hsl : (small = ri ∧ large = rj) ∨ (small = rj ∧ large = ri) := by
          dsimp only [small, large, sl, State.smallLarge]
          split_ifs <;> simp
        have hsmall : s₁.father small = none := by
          rcases hsl with ⟨hs, _⟩ | ⟨hs, _⟩ <;> rw [hs] <;> [exact hri.1; exact hrj.1]
        have hlarge : s₁.father large = none := by
          rcases hsl with ⟨_, hl⟩ | ⟨_, hl⟩ <;> rw [hl] <;> [exact hrj.1; exact hri.1]
        have hsl_ne : small ≠ large := by
          rcases hsl with ⟨hs, hl⟩ | ⟨hs, hl⟩ <;> rw [hs, hl] <;> [exact hne; exact Ne.symm hne]
        have hlarge' : (s₁.link small large k).father large = none := by
          simp [State.link, Function.update_of_ne (Ne.symm hsl_ne), hlarge]
        have hforest' : IsForest (s₁.link small large k).father := by
          intro v
          rcases hforest₁ v with ⟨r', hr', d, hd⟩
          have hd' : anc (s₁.link small large k).father v d = some r' :=
            link_anc_of_anc (large := large) hsmall hd
          by_cases hrs : r' = small
          · subst hrs
            refine ⟨large, hlarge', d + 1, ?_⟩
            change (anc (s₁.link small large k).father v d).bind (s₁.link small large k).father = some large
            rw [hd']
            simp [State.link, Function.update_self]
          · refine ⟨r', ?_, d, hd'⟩
            simp [State.link, Function.update_of_ne hrs, hr']
        refine ⟨hforest', ?_⟩
        intro v
        by_cases hvl : v = large
        · subst hvl
          exact AHU.UnionFind.lemma_4_1 true tie (τ₁ ++ [.union i j k]) cost
            (s₁.link small large k) hrun large hlarge'
            (height (s₁.link small large k).father large) le_rfl
        · have hanc_iff : ∀ w d, anc (s₁.link small large k).father w d = some v ↔ anc s₁.father w d = some v :=
            link_anc_iff_of_ne_large hsmall hlarge hsl_ne hvl
          have hht : height (s₁.link small large k).father v = height s₁.father v := by
            unfold height
            congr 1
            funext d
            exact propext ⟨fun ⟨w, hw⟩ => ⟨w, (hanc_iff w d).mp hw⟩, fun ⟨w, hw⟩ => ⟨w, (hanc_iff w d).mpr hw⟩⟩
          have htv : treeVerts (s₁.link small large k).father v = treeVerts s₁.father v := by
            classical
            ext w
            unfold treeVerts
            rw [Finset.mem_filter, Finset.mem_filter]
            exact ⟨fun ⟨hw, d, hd⟩ => ⟨hw, d, (hanc_iff w d).mp hd⟩,
                   fun ⟨hw, d, hd⟩ => ⟨hw, d, (hanc_iff w d).mpr hd⟩⟩
          rw [hht, htv]
          exact hpow₁ v

lemma same_rank_disjoint {n : ℕ} {s' : State n} (hf : IsForest s'.father)
    {u v : Fin n} (hne : u ≠ v) (hr : rank s' u = rank s' v) :
    Disjoint (treeVerts s'.father u) (treeVerts s'.father v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  simp only [treeVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hwu hwv
  rcases hwu with ⟨d₁, hd₁⟩
  rcases hwv with ⟨d₂, hd₂⟩
  by_cases hlt : d₁ < d₂
  · rcases anc_le_of_eq_some hd₂ (Nat.le_of_lt hlt) with ⟨x, hx, hdiff⟩
    rw [hd₁] at hx
    have hxu : u = x := Option.some.inj hx
    rw [← hxu] at hdiff
    have hlt_r := height_lt_of_proper_desc hf (by omega) hdiff
    unfold rank at hr
    omega
  · by_cases hgt : d₂ < d₁
    · rcases anc_le_of_eq_some hd₁ (Nat.le_of_lt hgt) with ⟨x, hx, hdiff⟩
      rw [hd₂] at hx
      have hxv : v = x := Option.some.inj hx
      rw [← hxv] at hdiff
      have hlt_r := height_lt_of_proper_desc hf (by omega) hdiff
      unfold rank at hr
      omega
    · have heq : d₁ = d₂ := by omega
      subst heq
      rw [hd₁] at hd₂
      exact hne (Option.some.inj hd₂)

end Lemma42Helper

open Classical in
theorem solution {n : ℕ} (tie : ℕ → Bool) (σ : List (Instr n)) (s' : State n)
    (hs' : IsRankForest tie σ s') (r : ℕ) :
    ((Finset.univ.filter (fun v : Fin n => rank s' v = r)).card : ℝ) ≤ (n : ℝ) / 2 ^ r := by
  rcases hs' with ⟨cost, hrun⟩
  have hunions : ∀ ins ∈ unionsOnly σ, ins.isUnion = true := by
    intro ins hins
    exact (List.mem_filter.mp hins).2
  rcases Lemma42Helper.union_run_inv hunions hrun with ⟨hforest, hpow⟩
  set S : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => rank s' v = r)
  have hdisj : (S : Set (Fin n)).PairwiseDisjoint (treeVerts s'.father) := by
    intro u hu v hv hne
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact Lemma42Helper.same_rank_disjoint hforest hne (hu.trans hv.symm)
  have hcard_nat : S.card * 2 ^ r ≤ n := by
    calc S.card * 2 ^ r
        = ∑ _v ∈ S, 2 ^ r := by simp
      _ ≤ ∑ v ∈ S, (treeVerts s'.father v).card := by
          apply Finset.sum_le_sum
          intro v hv
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          rw [← hv]
          exact hpow v
      _ = (S.biUnion (treeVerts s'.father)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  have hpos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  rw [le_div_iff₀ hpos]
  exact_mod_cast hcard_nat
