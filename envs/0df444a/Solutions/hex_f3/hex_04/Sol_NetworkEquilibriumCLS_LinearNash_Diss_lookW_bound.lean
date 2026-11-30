-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.Diss.lookW_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:01:55.365781+00:00
-- url     : https://prove2.me/submissions/c43e3b38-4ce5-4b10-86be-e5a9b13cfdca

import Definitions.hex_a9.hex_3b.Def_NetworkEquilibriumCLS_LinearNash_DissColors

namespace KGAux
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

theorem two_cases (κ : ℕ) (h : κ < 2) : κ = 0 ∨ κ = 1 := by omega

theorem sum_flatMap' {α : Type} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem sum_le' {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

def lw (v : ℕ) (g : Gadget) : ℕ := (g.gates.zipIdx.map (fun pj =>
    (if pj.1.1 < g.inputs.length ∧ g.inputs.getD pj.1.1 0 = v then g.gw pj.2 else 0) +
    (if pj.1.2 < g.inputs.length ∧ g.inputs.getD pj.1.2 0 = v then g.gw pj.2 else 0))).sum

theorem lookW_eq (H : BNet) (v : ℕ) : H.lookW v = (H.G.map (lw v)).sum := by
  unfold BNet.lookW; rw [sum_flatMap']; rfl

theorem tot_eq (g : Gadget) : g.tot = (g.gates.zipIdx.map (fun pj => 3 * g.gw pj.2)).sum + g.outs.length * g.scale := by
  unfold Gadget.tot Gadget.edgesAt
  simp only [List.map_append, List.sum_append, List.map_flatMap, List.map_map]
  rw [sum_flatMap']
  congr 1
  · congr 1; apply List.map_congr_left; intro pj _; simp; ring
  · simp [Function.comp_def]

theorem lw_le (v : ℕ) (g : Gadget) : lw v g ≤ g.tot := by
  rw [tot_eq]
  refine le_trans ?_ (Nat.le_add_right _ _)
  apply sum_le'
  intro pj _
  split_ifs <;> omega

theorem lw_zero (v : ℕ) (g : Gadget) (h : v ∉ g.inputs) : lw v g = 0 := by
  unfold lw
  apply List.sum_eq_zero
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨pj, _, rfl⟩ := hx
  have : ∀ r, ¬ (r < g.inputs.length ∧ g.inputs.getD r 0 = v) := by
    rintro r ⟨hr, he⟩
    apply h
    rw [← he, List.getD_eq_getElem _ _ hr]
    exact List.getElem_mem hr
  rw [if_neg (this _), if_neg (this _)]; rfl

theorem tot_scale (g : Gadget) (s : ℕ) (h : g.scale = 1) : Gadget.tot {g with scale := s} = s * g.tot := by
  rw [tot_eq, tot_eq]
  simp only [Gadget.gw, h, mul_one]
  rw [Nat.mul_add, ← List.sum_map_mul_left]
  congr 1
  · congr 1; apply List.map_congr_left; intro pj _; ring
  · ring

theorem famLW_le (v s : ℕ) (F : List Gadget) (h : ∀ g ∈ F, g.scale = 1) :
    ((withScale s F).map (lw v)).sum ≤ s * gTot F := by
  unfold withScale gTot
  rw [List.map_map, ← List.sum_map_mul_left]
  apply sum_le'
  intro g hg
  simp only [Function.comp_apply]
  rw [← tot_scale g s (h g hg)]
  exact lw_le v _

theorem famLW_zero (v s : ℕ) (F : List Gadget) (h : ∀ g ∈ F, v ∉ g.inputs) :
    ((withScale s F).map (lw v)).sum = 0 := by
  unfold withScale
  rw [List.map_map]
  apply List.sum_eq_zero
  intro x hx
  simp only [List.mem_map, Function.comp_apply] at hx
  obtain ⟨g, hg, rfl⟩ := hx
  exact lw_zero v _ (h g hg)

theorem lookW_split (D : NorCkt) (v : ℕ) : (dissNet D).lookW v =
    ((withScale (b8 D) (gad8 D)).map (lw v)).sum + ((withScale (b9 D) [gad9 D 0, gad9 D 1]).map (lw v)).sum +
    ((withScale (b10 D) [gad10 D]).map (lw v)).sum + ((withScale (b12 D) (gad12 D)).map (lw v)).sum +
    ((withScale (b13 D) (gad13 D)).map (lw v)).sum + ((withScale (b14 D) (gad14 D)).map (lw v)).sum +
    ((withScale b15 (gad15 D)).map (lw v)).sum := by
  rw [lookW_eq]
  simp only [dissNet, List.map_append, List.sum_append]

theorem sc8 (D : NorCkt) : ∀ g ∈ gad8 D, g.scale = 1 := by
  intro g hg; simp only [gad8, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map] at hg
  rcases hg with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩ <;> rfl
theorem sc9 (D : NorCkt) : ∀ g ∈ [gad9 D 0, gad9 D 1], g.scale = 1 := by
  intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl <;> rfl
theorem sc10 (D : NorCkt) : ∀ g ∈ [gad10 D], g.scale = 1 := by
  intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; rfl
theorem sc12 (D : NorCkt) : ∀ g ∈ gad12 D, g.scale = 1 := by
  intro g hg; simp only [gad12, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map] at hg
  rcases hg with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩ <;> rfl
theorem sc13 (D : NorCkt) : ∀ g ∈ gad13 D, g.scale = 1 := by
  intro g hg; simp only [gad13, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map] at hg
  rcases hg with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩ <;> rfl
theorem sc14 (D : NorCkt) : ∀ g ∈ gad14 D, g.scale = 1 := by
  intro g hg; simp only [gad14, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map] at hg
  rcases hg with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩ <;> split_ifs <;> rfl
theorem sc15 (D : NorCkt) : ∀ g ∈ gad15 D, g.scale = 1 := by
  intro g hg; simp only [gad15, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map] at hg
  rcases hg with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩ <;> rfl

theorem in8 (D : NorCkt) : ∀ g ∈ gad8 D, ∀ u ∈ g.inputs, ∃ κ < 2, ∃ t < D.n, u = v7 D κ (t + 1) 4 := by
  intro g hg u hu
  simp only [gad8, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map,
    List.mem_range] at hg
  rcases hg with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> simp [copyGad] at hu <;> subst hu
  exacts [⟨0, by omega, t, ht, rfl⟩, ⟨1, by omega, t, ht, rfl⟩]

theorem in9 (D : NorCkt) : ∀ g ∈ [gad9 D 0, gad9 D 1], ∀ u ∈ g.inputs,
    (∃ κ < 2, ∃ t < D.n, u = vx D κ (t + 1)) ∨ (∃ κ < 2, ∃ t < D.n, u = v7 D κ (t + 1) 4) ∨ u = 1 := by
  intro g hg u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> simp only [gad9, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hu
  · rcases hu with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | rfl
    exacts [Or.inl ⟨0, by omega, t, ht, rfl⟩, Or.inl ⟨1, by omega, t, ht, rfl⟩,
      Or.inr (Or.inl ⟨0, by omega, t, ht, rfl⟩), Or.inr (Or.inr rfl)]
  · rcases hu with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | rfl
    exacts [Or.inl ⟨0, by omega, t, ht, rfl⟩, Or.inl ⟨1, by omega, t, ht, rfl⟩,
      Or.inr (Or.inl ⟨1, by omega, t, ht, rfl⟩), Or.inr (Or.inr rfl)]

theorem in10 (D : NorCkt) : ∀ g ∈ [gad10 D], ∀ u ∈ g.inputs,
    (∃ κ < 2, ∃ t < D.n, u = vx D κ (t + 1)) ∨ u = vy D 0 1 ∨ u = vy D 1 1 ∨ u = 1 := by
  intro g hg u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg
  simp only [gad10, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | rfl | rfl | rfl
  exacts [Or.inl ⟨0, by omega, t, ht, rfl⟩, Or.inl ⟨1, by omega, t, ht, rfl⟩, Or.inr (Or.inl rfl),
    Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))]

theorem in12 (D : NorCkt) : ∀ g ∈ gad12 D, ∀ u ∈ g.inputs, ∃ κ < 2, ∃ t < D.N, u = vy D κ (2 * (t + 1) + 1) := by
  intro g hg u hu
  simp only [gad12, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map,
    List.mem_range] at hg
  rcases hg with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> simp [copyGad] at hu <;> subst hu
  exacts [⟨0, by omega, t, ht, rfl⟩, ⟨1, by omega, t, ht, rfl⟩]

theorem in13 (D : NorCkt) : ∀ g ∈ gad13 D, ∀ u ∈ g.inputs, ∃ κ < 2, ∃ t < D.N,
    u = vy D κ (2 * (t + 1) + 1) ∨ u = vy D κ (2 * (t + 1) - 1) ∨ u = vg D κ (t + 1) 1 ∨ u = vg D κ (t + 1) 2 := by
  intro g hg u hu
  simp only [gad13, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map,
    List.mem_range] at hg
  rcases hg with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  exacts [⟨0, by omega, t, ht, hu⟩, ⟨1, by omega, t, ht, hu⟩]

theorem in14 (D : NorCkt) : ∀ g ∈ gad14 D, ∀ u ∈ g.inputs, ∃ κ < 2, ∃ t < 2 * D.m,
    u = vy D κ (2 * (t + 1) - 1) ∨ u = vg D κ (t + 1) 1 ∨ u = vg D κ (t + 1) 2 := by
  intro g hg u hu
  simp only [gad14, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map,
    List.mem_range] at hg
  rcases hg with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;>
    split_ifs at hu <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  exacts [⟨0, by omega, t, ht, hu⟩, ⟨0, by omega, t, ht, hu⟩, ⟨1, by omega, t, ht, hu⟩, ⟨1, by omega, t, ht, hu⟩]

theorem in15 (D : NorCkt) : ∀ g ∈ gad15 D, ∀ u ∈ g.inputs, ∃ κ < 2, ∃ t < D.N,
    u = vg D κ (t + 1) 1 ∨ u = vg D κ (t + 1) 2 := by
  intro g hg u hu
  simp only [gad15, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map,
    List.mem_range] at hg
  rcases hg with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  exacts [⟨0, by omega, t, ht, hu⟩, ⟨1, by omega, t, ht, hu⟩]

end KGAux

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss KGAux

theorem solution (D : NorCkt) (hW : D.WF) :
    (∀ v, (dissNet D).lookW v ≤ lightG D) ∧
      (∀ κ < 2, ∀ k, 1 ≤ k → k ≤ D.n → (dissNet D).lookW (vx D κ k) < b8 D) ∧
      (∀ κ < 2, ∀ j, j ≤ 2 * D.N + 1 → (dissNet D).lookW (vy D κ j) < b9 D) ∧
      (∀ κ < 2, ∀ i, 1 ≤ i → i ≤ D.N →
        (dissNet D).lookW (vg D κ i 1) < b12 D ∧ (dissNet D).lookW (vg D κ i 2) < b12 D) ∧
      (∀ v, (dissNet D).lookW v ≠ 0 → v = 1 ∨ ∃ κ < 2,
        (∃ k, 1 ≤ k ∧ k ≤ D.n ∧ (v = vx D κ k ∨ v = v7 D κ k 4)) ∨
        (∃ j, j ≤ 2 * D.N + 1 ∧ v = vy D κ j) ∨
        (∃ i, 1 ≤ i ∧ i ≤ D.N ∧ (v = vg D κ i 1 ∨ v = vg D κ i 2))) := by
  have hW1 := hW.1
  have F8 := fun v => famLW_le v (b8 D) _ (sc8 D)
  have F9 := fun v => famLW_le v (b9 D) _ (sc9 D)
  have F10 := fun v => famLW_le v (b10 D) _ (sc10 D)
  have F12 := fun v => famLW_le v (b12 D) _ (sc12 D)
  have F13 := fun v => famLW_le v (b13 D) _ (sc13 D)
  have F14 := fun v => famLW_le v (b14 D) _ (sc14 D)
  have F15 := fun v => famLW_le v b15 _ (sc15 D)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [lookW_split, lightG]
    have := F8 v; have := F9 v; have := F10 v; have := F12 v; have := F13 v; have := F14 v; have := F15 v
    have := Nat.zero_le (b15 * gTot (gad15 D)); have := Nat.zero_le (b14 D * gTot (gad14 D))
    have := Nat.zero_le (b13 D * gTot (gad13 D)); have := Nat.zero_le (b12 D * gTot (gad12 D))
    have := Nat.zero_le (b10 D * gTot [gad10 D]); have := Nat.zero_le (b9 D * gTot [gad9 D 0, gad9 D 1])
    linarith
  · intro κ hκ k hk1 hk2
    rw [lookW_split, famLW_zero _ _ _ (fun g hg hv => by
      obtain ⟨κ', hκ', t, ht, he⟩ := in8 D g hg _ hv
      rcases two_cases κ hκ with rfl | rfl <;> rcases two_cases κ' hκ' with rfl | rfl <;>
        simp only [vx, v7, base, blkSize] at he <;> omega), b8]
    set v := vx D κ k
    have := F9 v; have := F10 v; have := F12 v; have := F13 v; have := F14 v; have := F15 v
    have := Nat.zero_le (b15 * gTot (gad15 D)); have := Nat.zero_le (b14 D * gTot (gad14 D))
    have := Nat.zero_le (b13 D * gTot (gad13 D)); have := Nat.zero_le (b12 D * gTot (gad12 D))
    have := Nat.zero_le (b10 D * gTot [gad10 D]); have := Nat.zero_le (b9 D * gTot [gad9 D 0, gad9 D 1])
    linarith
  · intro κ hκ j hj
    rw [lookW_split, famLW_zero _ _ (gad8 D) (fun g hg hv => by
      obtain ⟨κ', hκ', t, ht, he⟩ := in8 D g hg _ hv
      rcases two_cases κ hκ with rfl | rfl <;> rcases two_cases κ' hκ' with rfl | rfl <;>
        simp only [vy, v7, base, blkSize] at he <;> omega),
      famLW_zero _ _ [gad9 D 0, gad9 D 1] (fun g hg hv => by
      rcases in9 D g hg _ hv with ⟨κ', hκ', t, ht, he⟩ | ⟨κ', hκ', t, ht, he⟩ | he <;>
      rcases two_cases κ hκ with rfl | rfl <;> (try rcases two_cases κ' hκ' with rfl | rfl) <;>
        simp only [vx, vy, v7, base, blkSize] at he <;> omega), b9]
    set v := vy D κ j
    have := F10 v; have := F12 v; have := F13 v; have := F14 v; have := F15 v
    have := Nat.zero_le (b15 * gTot (gad15 D)); have := Nat.zero_le (b14 D * gTot (gad14 D))
    have := Nat.zero_le (b13 D * gTot (gad13 D)); have := Nat.zero_le (b12 D * gTot (gad12 D))
    have := Nat.zero_le (b10 D * gTot [gad10 D]); have := Nat.zero_le (b9 D * gTot [gad9 D 0, gad9 D 1])
    linarith
  · intro κ hκ i hi1 hi2
    have key : ∀ s, s = 1 ∨ s = 2 → (dissNet D).lookW (vg D κ i s) < b12 D := by
      intro s hs
      rw [lookW_split, famLW_zero _ _ (gad8 D) (fun g hg hv => by
        obtain ⟨κ', hκ', t, ht, he⟩ := in8 D g hg _ hv
        rcases two_cases κ hκ with rfl | rfl <;> rcases two_cases κ' hκ' with rfl | rfl <;>
          simp only [vg, v7, base, blkSize] at he <;> omega),
        famLW_zero _ _ [gad9 D 0, gad9 D 1] (fun g hg hv => by
        rcases in9 D g hg _ hv with ⟨κ', hκ', t, ht, he⟩ | ⟨κ', hκ', t, ht, he⟩ | he <;>
        rcases two_cases κ hκ with rfl | rfl <;> (try rcases two_cases κ' hκ' with rfl | rfl) <;>
          simp only [vx, vg, v7, base, blkSize] at he <;> omega),
        famLW_zero _ _ [gad10 D] (fun g hg hv => by
        rcases in10 D g hg _ hv with ⟨κ', hκ', t, ht, he⟩ | he | he | he <;>
        rcases two_cases κ hκ with rfl | rfl <;> (try rcases two_cases κ' hκ' with rfl | rfl) <;>
          simp only [vx, vg, vy, base, blkSize] at he <;> omega),
        famLW_zero _ _ (gad12 D) (fun g hg hv => by
        obtain ⟨κ', hκ', t, ht, he⟩ := in12 D g hg _ hv
        rcases two_cases κ hκ with rfl | rfl <;> rcases two_cases κ' hκ' with rfl | rfl <;>
          simp only [vg, vy, base, blkSize] at he <;> omega), b12]
      set v := vg D κ i s
      have := F13 v; have := F14 v; have := F15 v
      have := Nat.zero_le (b15 * gTot (gad15 D)); have := Nat.zero_le (b14 D * gTot (gad14 D))
      have := Nat.zero_le (b13 D * gTot (gad13 D))
      linarith
    exact ⟨key 1 (Or.inl rfl), key 2 (Or.inr rfl)⟩
  · intro v hv
    by_contra hcon
    apply hv
    rw [lookW_split,
      famLW_zero _ _ (gad8 D) (fun g hg hvi => hcon (by
        obtain ⟨κ, hκ, t, ht, rfl⟩ := in8 D g hg _ hvi
        exact Or.inr ⟨κ, hκ, Or.inl ⟨t + 1, by omega, by omega, Or.inr rfl⟩⟩)),
      famLW_zero _ _ [gad9 D 0, gad9 D 1] (fun g hg hvi => hcon (by
        rcases in9 D g hg _ hvi with ⟨κ, hκ, t, ht, rfl⟩ | ⟨κ, hκ, t, ht, rfl⟩ | rfl
        · exact Or.inr ⟨κ, hκ, Or.inl ⟨t + 1, by omega, by omega, Or.inl rfl⟩⟩
        · exact Or.inr ⟨κ, hκ, Or.inl ⟨t + 1, by omega, by omega, Or.inr rfl⟩⟩
        · exact Or.inl rfl)),
      famLW_zero _ _ [gad10 D] (fun g hg hvi => hcon (by
        rcases in10 D g hg _ hvi with ⟨κ, hκ, t, ht, rfl⟩ | rfl | rfl | rfl
        · exact Or.inr ⟨κ, hκ, Or.inl ⟨t + 1, by omega, by omega, Or.inl rfl⟩⟩
        · exact Or.inr ⟨0, by omega, Or.inr (Or.inl ⟨1, by omega, rfl⟩)⟩
        · exact Or.inr ⟨1, by omega, Or.inr (Or.inl ⟨1, by omega, rfl⟩)⟩
        · exact Or.inl rfl)),
      famLW_zero _ _ (gad12 D) (fun g hg hvi => hcon (by
        obtain ⟨κ, hκ, t, ht, rfl⟩ := in12 D g hg _ hvi
        exact Or.inr ⟨κ, hκ, Or.inr (Or.inl ⟨_, by omega, rfl⟩)⟩)),
      famLW_zero _ _ (gad13 D) (fun g hg hvi => hcon (by
        obtain ⟨κ, hκ, t, ht, h⟩ := in13 D g hg _ hvi
        rcases h with rfl | rfl | rfl | rfl
        · exact Or.inr ⟨κ, hκ, Or.inr (Or.inl ⟨_, by omega, rfl⟩)⟩
        · exact Or.inr ⟨κ, hκ, Or.inr (Or.inl ⟨_, by omega, rfl⟩)⟩
        · exact Or.inr ⟨κ, hκ, Or.inr (Or.inr ⟨t + 1, by omega, by omega, Or.inl rfl⟩)⟩
        · exact Or.inr ⟨κ, hκ, Or.inr (Or.inr ⟨t + 1, by omega, by omega, Or.inr rfl⟩)⟩)),
      famLW_zero _ _ (gad14 D) (fun g hg hvi => hcon (by
        obtain ⟨κ, hκ, t, ht, h⟩ := in14 D g hg _ hvi
        rcases h with rfl | rfl | rfl
        · exact Or.inr ⟨κ, hκ, Or.inr (Or.inl ⟨_, by omega, rfl⟩)⟩
        · exact Or.inr ⟨κ, hκ, Or.inr (Or.inr ⟨t + 1, by omega, by omega, Or.inl rfl⟩)⟩
        · exact Or.inr ⟨κ, hκ, Or.inr (Or.inr ⟨t + 1, by omega, by omega, Or.inr rfl⟩)⟩)),
      famLW_zero _ _ (gad15 D) (fun g hg hvi => hcon (by
        obtain ⟨κ, hκ, t, ht, h⟩ := in15 D g hg _ hvi
        rcases h with rfl | rfl
        · exact Or.inr ⟨κ, hκ, Or.inr (Or.inr ⟨t + 1, by omega, by omega, Or.inl rfl⟩)⟩
        · exact Or.inr ⟨κ, hκ, Or.inr (Or.inr ⟨t + 1, by omega, by omega, Or.inr rfl⟩)⟩))]
