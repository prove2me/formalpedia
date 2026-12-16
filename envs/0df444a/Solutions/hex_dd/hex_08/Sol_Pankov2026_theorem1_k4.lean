-- Prove2me | solution 1 for Pankov2026.theorem1_k4
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T23:11:37.582139+00:00
-- url     : https://prove2.me/submissions/b095530d-3d09-4b23-8299-0f2b39b199a6

import Mathlib
import Definitions.hex_52.hex_49.Def_Pankov2026_Defs
set_option autoImplicit false

set_option autoImplicit false

namespace Pankov2026

lemma mem_rowSpan_iff {r n : ℕ} (M : Fin r → Fin n → ZMod 2) (x : Fin n → ZMod 2) :
    x ∈ rowSpan M ↔ x ∈ Finset.univ.image (fun c : Fin r → ZMod 2 => ∑ i, c i • M i) := by
  rw [rowSpan, Submodule.mem_span_range_iff_exists_fun]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

theorem example_k3_sums :
    rowsS3 0 + rowsS3 1 = vecOfList 7 [0, 1, 4, 5] ∧
    rowsS3 0 + rowsS3 2 = vecOfList 7 [0, 3, 5, 6] ∧
    rowsS3 1 + rowsS3 2 = vecOfList 7 [1, 3, 4, 6] ∧
    rowsS3 0 + rowsS3 1 + rowsS3 2 = vecOfList 7 [0, 2, 4, 6] ∧
    rowsS3' 0 + rowsS3' 1 = vecOfList 7 [2, 4, 5, 6] ∧
    rowsS3' 0 + rowsS3' 2 = vecOfList 7 [0, 3, 4, 6] ∧
    rowsS3' 1 + rowsS3' 2 = vecOfList 7 [0, 2, 3, 5] ∧
    rowsS3' 0 + rowsS3' 1 + rowsS3' 2 = vecOfList 7 [1, 2, 3, 6] := by
  decide +kernel

theorem example_k3_codes :
    IsSimplexCode 3 (rowSpan rowsS3) ∧ IsSimplexCode 3 (rowSpan rowsS3') ∧
    rowSpan rowsS3 ⊓ rowSpan rowsS3' = ⊥ := by
  refine ⟨⟨by norm_num, rowsS3, ?_, rfl, ?_, ?_⟩, ⟨by norm_num, rowsS3', ?_, rfl, ?_, ?_⟩, ?_⟩
  · rw [Fintype.linearIndependent_iff]; decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [Fintype.linearIndependent_iff]; decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf, mem_rowSpan_iff, mem_rowSpan_iff] at hx
    have key : ∀ y ∈ Finset.univ.image (fun c : Fin 3 → ZMod 2 => ∑ i, c i • rowsS3 i),
        y ∈ Finset.univ.image (fun c : Fin 3 → ZMod 2 => ∑ i, c i • rowsS3' i) → y = 0 := by
      decide +kernel
    exact key x hx.1 hx.2

lemma blocks_eq {r n : ℕ} (M : Fin r → Fin n → ZMod 2) (B : Finset (Finset (Fin n)))
    (hB : ∀ b, b ∈ B ↔ ∃ x ∈ rowSpan M, x ≠ 0 ∧ supp x = b) :
    B = ((Finset.univ.image (fun c : Fin r → ZMod 2 => ∑ i, c i • M i)).erase 0).image supp := by
  ext b
  rw [hB b, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, h0, rfl⟩
    exact ⟨x, Finset.mem_erase.2 ⟨h0, (mem_rowSpan_iff M x).1 hx⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rw [Finset.mem_erase] at hx
    exact ⟨x, (mem_rowSpan_iff M x).2 hx.2, hx.1, rfl⟩

theorem fano_P (B : Finset (Finset (Fin 7)))
    (hB : ∀ b, b ∈ B ↔ ∃ x ∈ rowSpan rowsS3, x ≠ 0 ∧ supp x = b) (i j t : Fin 7) :
    IsDualLineTriple B i j t ↔
      ({i, j, t} : Finset (Fin 7)) ∈ ({{0, 1, 6}, {0, 2, 5}, {0, 3, 4}, {1, 2, 4}, {1, 3, 5},
        {2, 3, 6}, {4, 5, 6}} : Finset (Finset (Fin 7))) := by
  rw [blocks_eq rowsS3 B hB]
  unfold IsDualLineTriple
  revert i j t
  decide +kernel

theorem fano_P_prime (B : Finset (Finset (Fin 7)))
    (hB : ∀ b, b ∈ B ↔ ∃ x ∈ rowSpan rowsS3', x ≠ 0 ∧ supp x = b) (i j t : Fin 7) :
    IsDualLineTriple B i j t ↔
      ({i, j, t} : Finset (Fin 7)) ∈ ({{0, 1, 3}, {0, 2, 6}, {0, 4, 5}, {1, 2, 5}, {1, 4, 6},
        {2, 3, 4}, {3, 5, 6}} : Finset (Finset (Fin 7))) := by
  rw [blocks_eq rowsS3' B hB]
  unfold IsDualLineTriple
  revert i j t
  decide +kernel

theorem fano_no_common_line (B B' : Finset (Finset (Fin 7)))
    (hB : ∀ b, b ∈ B ↔ ∃ x ∈ rowSpan rowsS3, x ≠ 0 ∧ supp x = b)
    (hB' : ∀ b, b ∈ B' ↔ ∃ x ∈ rowSpan rowsS3', x ≠ 0 ∧ supp x = b) (i j t : Fin 7) :
    ¬ (IsDualLineTriple B i j t ∧ IsDualLineTriple B' i j t) := by
  rw [blocks_eq rowsS3 B hB, blocks_eq rowsS3' B' hB']
  unfold IsDualLineTriple
  revert i j t
  decide +kernel


/-- The finite set `(S \ Y) ∪ (X \ {0})` for k = 4. -/
abbrev U4 : Finset (Fin 15 → ZMod 2) :=
  (Finset.univ.image (fun c : Fin 4 → ZMod 2 => ∑ i, c i • rowsS i) \
    Finset.univ.image (fun c : Fin 3 → ZMod 2 => ∑ i, c i • rowsY4 i)) ∪
  (Finset.univ.image (fun c : Fin 3 → ZMod 2 => ∑ i, c i • rowsX4 i)).erase 0

lemma mem_U4 (x : Fin 15 → ZMod 2) :
    x ∈ ((rowSpan rowsS : Set (Fin 15 → ZMod 2)) \ rowSpan rowsY4) ∪
      ((rowSpan rowsX4 : Set (Fin 15 → ZMod 2)) \ {0}) ↔ x ∈ U4 := by
  simp only [Set.mem_union, Set.mem_sdiff, SetLike.mem_coe, mem_rowSpan_iff,
    Set.mem_singleton_iff, Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
  tauto

/-- The fifteen blocks of `𝒟` for k = 4, listed (computed from `U4`, see `U4_image`). -/
def fB : Fin 15 → Finset (Fin 15) :=
  ![{0, 1, 3, 5, 8, 9, 12, 14}, {0, 1, 3, 6, 8, 10, 11, 13}, {0, 1, 4, 5, 7, 10, 11, 14},
   {0, 1, 4, 6, 7, 9, 12, 13}, {0, 2, 3, 5, 7, 10, 12, 13}, {0, 2, 3, 6, 7, 9, 11, 14},
   {0, 2, 4, 5, 8, 9, 11, 13}, {0, 2, 4, 6, 8, 10, 12, 14}, {1, 2, 3, 4, 5, 6, 7, 8},
   {1, 2, 3, 4, 9, 10, 11, 12}, {1, 2, 5, 6, 9, 10, 13, 14}, {1, 2, 7, 8, 11, 12, 13, 14},
   {3, 4, 5, 6, 11, 12, 13, 14}, {3, 4, 7, 8, 9, 10, 13, 14}, {5, 6, 7, 8, 9, 10, 11, 12}]

abbrev B4 : Finset (Finset (Fin 15)) := Finset.univ.image fB

lemma fB_inj : Function.Injective fB := by
  unfold Function.Injective; decide +kernel

lemma U4_image : U4.image supp = B4 := by decide +kernel

lemma paper_iff (B : Finset (Finset (Fin 15))) : IsPaperDesignK4 B ↔ B = B4 := by
  rw [← U4_image]
  constructor
  · intro hB
    ext b
    rw [hB b, Finset.mem_image]
    simp only [mem_U4]
  · rintro rfl b
    rw [Finset.mem_image]
    simp only [mem_U4]


lemma li3 (M : Fin 3 → Fin 15 → ZMod 2) (h : ∀ g : Fin 3 → ZMod 2, ∑ i, g i • M i = 0 → ∀ i, g i = 0) :
    Module.finrank (ZMod 2) (rowSpan M) = 3 := by
  rw [rowSpan, finrank_span_eq_card (Fintype.linearIndependent_iff.2 h), Fintype.card_fin]

lemma li4 (M : Fin 4 → Fin 15 → ZMod 2) (h : ∀ g : Fin 4 → ZMod 2, ∑ i, g i • M i = 0 → ∀ i, g i = 0) :
    Module.finrank (ZMod 2) (rowSpan M) = 4 := by
  rw [rowSpan, finrank_span_eq_card (Fintype.linearIndependent_iff.2 h), Fintype.card_fin]

lemma simplex4 (M : Fin 4 → Fin 15 → ZMod 2)
    (h : ∀ g : Fin 4 → ZMod 2, ∑ i, g i • M i = 0 → ∀ i, g i = 0)
    (h1 : ∀ j, (fun i => M i j) ≠ 0) (h2 : Function.Injective (fun j => fun i => M i j)) :
    IsSimplexCode 4 (rowSpan M) :=
  ⟨by norm_num, M, Fintype.linearIndependent_iff.2 h, rfl, h1, h2⟩

lemma hyper (M : Fin 3 → Fin 15 → ZMod 2) (v : Fin 15 → ZMod 2)
    (h3 : ∀ g : Fin 3 → ZMod 2, ∑ i, g i • M i = 0 → ∀ i, g i = 0)
    (h4 : ∀ g : Fin 4 → ZMod 2, ∑ i, g i • (![M 0, M 1, M 2, v] : Fin 4 → Fin 15 → ZMod 2) i = 0 →
      ∀ i, g i = 0) :
    IsHyperplaneOf (rowSpan M) (rowSpan ![M 0, M 1, M 2, v]) := by
  refine ⟨?_, by rw [li3 M h3, li4 _ h4]⟩
  apply Submodule.span_mono
  rintro x ⟨i, rfl⟩
  refine ⟨Fin.castSucc i, ?_⟩
  fin_cases i <;> rfl

theorem prop1_k4 :
    IsSimplexCode 4 (rowSpan rowsS4) ∧ IsSimplexCode 4 (rowSpan rowsS4') ∧
    rowSpan rowsS4 ⊓ rowSpan rowsS4' = ⊥ := by
  refine ⟨simplex4 _ (by decide +kernel) (by decide +kernel) (by decide +kernel),
    simplex4 _ (by decide +kernel) (by decide +kernel) (by decide +kernel), ?_⟩
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [Submodule.mem_inf, rowSpan, rowSpan, Submodule.mem_span_range_iff_exists_fun,
    Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := hx
  have key : ∀ c d : Fin 4 → ZMod 2, ∑ i, c i • rowsS4 i = ∑ i, d i • rowsS4' i →
      ∑ i, c i • rowsS4 i = 0 := by
    decide +kernel
  exact key c d hd.symm

lemma indVec_supp {n : ℕ} (x : Fin n → ZMod 2) : indVec (supp x) = x := by
  funext i
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  unfold indVec supp
  rcases h01 (x i) with h | h <;> simp [h]

lemma design_B4 : IsSymmetricDesign Finset.univ B4 15 8 4 := by
  have hcard : ∀ i, (fB i).card = 8 := by decide +kernel
  have hpair : ∀ p q : Fin 15, p ≠ q →
      (Finset.univ.filter (fun i => p ∈ fB i ∧ q ∈ fB i)).card = 4 := by
    decide +kernel
  refine ⟨by norm_num, by norm_num, by norm_num, by simp, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ fB_inj]; simp
  · intro b hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨Finset.subset_univ _, hcard i⟩
  · intro p _ q _ hpq
    rw [Finset.filter_image, Finset.card_image_of_injective _ fB_inj]
    exact hpair p q hpq

theorem theorem1_k4_arch :
    IsSimplexCode 4 (rowSpan rowsS) ∧ IsSimplexCode 4 (rowSpan rowsS4) ∧
    rowSpan rowsS ≠ rowSpan rowsS4 ∧
    IsHyperplaneOf (rowSpan rowsY4) (rowSpan rowsS) ∧
    IsHyperplaneOf (rowSpan rowsX4) (rowSpan rowsS4) ∧
    rowSpan rowsS ⊓ rowSpan rowsX4 = ⊥ ∧
    Disjoint ((rowSpan rowsS : Set (Fin 15 → ZMod 2)) \ rowSpan rowsY4)
      ((rowSpan rowsX4 : Set (Fin 15 → ZMod 2)) \ {0}) ∧
    ∃ B : Finset (Finset (Fin 15)), IsPaperDesignK4 B ∧
      IsSymmetricDesign Finset.univ B 15 8 4 ∧
      ∀ x, x ∈ ((rowSpan rowsS : Set (Fin 15 → ZMod 2)) \ rowSpan rowsY4) ∪
          ((rowSpan rowsX4 : Set (Fin 15 → ZMod 2)) \ {0}) ↔ ∃ b ∈ B, indVec b = x := by
  refine ⟨simplex4 _ (by decide +kernel) (by decide +kernel) (by decide +kernel),
    simplex4 _ (by decide +kernel) (by decide +kernel) (by decide +kernel), ?_,
    hyper _ _ (by decide +kernel) (by decide +kernel),
    hyper _ _ (by decide +kernel) (by decide +kernel), ?_, ?_, B4, (paper_iff B4).2 rfl, ?_, ?_⟩
  · intro h
    have h1 : rowsY4 0 ∈ rowSpan rowsS := Submodule.subset_span ⟨0, rfl⟩
    rw [h, rowSpan, Submodule.mem_span_range_iff_exists_fun] at h1
    obtain ⟨c, hc⟩ := h1
    have key : ∀ c : Fin 4 → ZMod 2, ∑ i, c i • rowsS4 i ≠ rowsY4 0 := by decide +kernel
    exact key c hc
  · rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf, rowSpan, rowSpan, Submodule.mem_span_range_iff_exists_fun,
      Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨⟨c, rfl⟩, ⟨e, he⟩⟩ := hx
    have key : ∀ (c : Fin 4 → ZMod 2) (e : Fin 3 → ZMod 2),
        ∑ i, c i • rowsS i = ∑ i, e i • rowsX4 i → ∑ i, c i • rowsS i = 0 := by
      decide +kernel
    exact key c e he.symm
  · rw [Set.disjoint_left]
    rintro x ⟨hxS, hxY⟩ ⟨hxX, hx0⟩
    rw [SetLike.mem_coe, rowSpan, Submodule.mem_span_range_iff_exists_fun] at hxS hxX hxY
    obtain ⟨c, rfl⟩ := hxS
    obtain ⟨e, he⟩ := hxX
    have key : ∀ (c : Fin 4 → ZMod 2) (e : Fin 3 → ZMod 2),
        ∑ i, c i • rowsS i = ∑ i, e i • rowsX4 i →
        (∃ d : Fin 3 → ZMod 2, ∑ i, d i • rowsY4 i = ∑ i, c i • rowsS i) ∨
          ∑ i, c i • rowsS i = 0 := by
      decide +kernel
    rcases key c e he.symm with h | h
    · exact hxY h
    · exact hx0 h
  · exact design_B4
  · intro x
    rw [mem_U4, ← U4_image]
    have key : ∀ y ∈ U4, indVec (supp y) = y := fun y _ => indVec_supp y
    constructor
    · intro hx
      exact ⟨supp x, Finset.mem_image_of_mem _ hx, key x hx⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
      rw [key y hy]
      exact hy

/-- Index form of the dual blocks: `𝓑_p = {B_i | p ∈ B_i}`. -/
abbrev D4 (p : Fin 15) : Finset (Fin 15) := Finset.univ.filter (fun i => p ∈ fB i)

lemma dual_eq (p : Fin 15) : dualBlock B4 p = (D4 p).image fB := by
  unfold dualBlock
  rw [Finset.filter_image]

lemma dual_line_iff (p p' p'' : Fin 15) :
    IsLine (dualBlock B4 p) (dualBlock B4 p') (dualBlock B4 p'') ↔
      D4 p'' = symmDiff (D4 p) (D4 p') := by
  unfold IsLine
  rw [dual_eq, dual_eq, dual_eq, ← Finset.image_symmDiff _ _ fB_inj]
  exact (Finset.image_injective fB_inj).eq_iff

lemma dual_eq_iff (p q : Fin 15) : dualBlock B4 p = dualBlock B4 q ↔ D4 p = D4 q := by
  rw [dual_eq, dual_eq]
  exact (Finset.image_injective fB_inj).eq_iff

lemma dual_central_iff (p : Fin 15) :
    IsCentralBlock (Finset.univ.image (dualBlock B4)) (dualBlock B4 p) ↔
      ∀ p', D4 p' ≠ D4 p → ∃ q, D4 q = symmDiff (D4 p) (D4 p') := by
  unfold IsCentralBlock
  constructor
  · rintro ⟨-, h⟩ p' hp'
    obtain ⟨b'', hb'', he⟩ := h (dualBlock B4 p') (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (fun h => hp' ((dual_eq_iff p' p).1 h))
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hb''
    exact ⟨q, (dual_line_iff p p' q).1 he⟩
  · intro h
    refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    intro b' hb' hne
    obtain ⟨p', -, rfl⟩ := Finset.mem_image.1 hb'
    obtain ⟨q, hq⟩ := h p' (fun h' => hne ((dual_eq_iff p' p).2 h'))
    exact ⟨dualBlock B4 q, Finset.mem_image_of_mem _ (Finset.mem_univ _), (dual_line_iff p p' q).2 hq⟩

theorem k4_no_central_block (B : Finset (Finset (Fin 15))) (hB : IsPaperDesignK4 B)
    (b : Finset (Fin 15)) : ¬ IsCentralBlock B b := by
  rw [(paper_iff B).1 hB]
  rintro ⟨hb, h⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
  have key : ∀ i : Fin 15, ∃ j, fB j ≠ fB i ∧ ∀ l, fB l ≠ symmDiff (fB i) (fB j) := by
    decide +kernel
  obtain ⟨j, hj, hl⟩ := key i
  obtain ⟨b'', hb'', he⟩ := h (fB j) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hj
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hb''
  exact hl l he

theorem k4_prop2 (B : Finset (Finset (Fin 15))) (hB : IsPaperDesignK4 B) :
    (∀ b ∈ B, 0 ∈ b ↔ (indVec b ∈ rowSpan rowsS ∧ indVec b ∉ rowSpan rowsY4)) ∧
    IsCentralBlock (Finset.univ.image (dualBlock B)) (dualBlock B 0) := by
  rw [(paper_iff B).1 hB]
  refine ⟨?_, (dual_central_iff 0).2 (by decide +kernel)⟩
  intro b hb
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
  rw [rowSpan, rowSpan, Submodule.mem_span_range_iff_exists_fun,
    Submodule.mem_span_range_iff_exists_fun]
  revert i
  decide +kernel

theorem k4_dual_unique_central (B : Finset (Finset (Fin 15))) (hB : IsPaperDesignK4 B)
    (p : Fin 15) (hp : IsCentralBlock (Finset.univ.image (dualBlock B)) (dualBlock B p)) :
    p = 0 := by
  rw [(paper_iff B).1 hB] at hp
  rw [dual_central_iff] at hp
  revert p
  decide +kernel

theorem k4_dual_lines_through_B0 (B : Finset (Finset (Fin 15))) (hB : IsPaperDesignK4 B)
    (p p' p'' : Fin 15) (h : IsLine (dualBlock B p) (dualBlock B p') (dualBlock B p'')) :
    p = 0 ∨ p' = 0 ∨ p'' = 0 := by
  rw [(paper_iff B).1 hB, dual_line_iff] at h
  revert p p' p''
  decide +kernel

lemma card_symmDiff_add {α : Type*} [DecidableEq α] (I J : Finset α) :
    (symmDiff I J).card + 2 * (I ∩ J).card = I.card + J.card := by
  rw [symmDiff_eq_sup_sdiff_inf, Finset.sup_eq_union, Finset.inf_eq_inter,
    Finset.card_sdiff_of_subset Finset.inter_subset_union]
  have h1 := Finset.card_union_add_card_inter I J
  have h2 : (I ∩ J).card ≤ (I ∪ J).card := Finset.card_le_card Finset.inter_subset_union
  omega

theorem weight_distance (n m : ℕ) (I J : Finset (Fin n)) (hI : I.card = 2 * m)
    (hJ : J.card = 2 * m) : (symmDiff I J).card = 2 * m ↔ (I ∩ J).card = m := by
  have h := card_symmDiff_add I J
  omega

theorem lemma_line_sets {α : Type*} [DecidableEq α] (m : ℕ) (A B C : Finset α)
    (hA : A.card = 2 * m) (hB : B.card = 2 * m) (hC : C.card = 2 * m)
    (hAB : (A ∩ B).card = m) (hAC : (A ∩ C).card = m) (hBC : (B ∩ C).card = m) :
    C = symmDiff A B ↔ A ∩ B ∩ C = ∅ := by
  constructor
  · rintro rfl
    ext x
    simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.notMem_empty, iff_false]
    tauto
  · intro h
    have hx3 : ∀ x, x ∈ A → x ∈ B → x ∈ C → False := by
      intro x ha hb hc
      have hm : x ∈ A ∩ B ∩ C := by simp only [Finset.mem_inter]; exact ⟨⟨ha, hb⟩, hc⟩
      rw [h] at hm
      exact Finset.notMem_empty x hm
    have h2 : (A ∩ C) ∩ (B ∩ C) = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
      rintro ⟨⟨ha, hc⟩, hb, -⟩
      exact hx3 x ha hb hc
    have h1 := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
    rw [h2, Finset.card_empty] at h1
    have hsub : (A ∩ C) ∪ (B ∩ C) ⊆ C := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_inter] at hx
      tauto
    have heq : (A ∩ C) ∪ (B ∩ C) = C := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hsub2 : C ⊆ symmDiff A B := by
      intro x hx
      rw [← heq] at hx
      simp only [Finset.mem_union, Finset.mem_inter] at hx
      rw [Finset.mem_symmDiff]
      rcases hx with ⟨ha, hc⟩ | ⟨hb, hc⟩
      · exact Or.inl ⟨ha, fun hb => hx3 x ha hb hc⟩
      · exact Or.inr ⟨hb, fun ha => hx3 x ha hb hc⟩
    have hcard := card_symmDiff_add A B
    exact Finset.eq_of_subset_of_card_le hsub2 (by omega)

theorem rank_arith (k : ℕ) (hk : 4 ≤ k) :
    2 * k - 1 ≤ 2 ^ (k - 1) - 1 ∧ (2 * k - 1 = 2 ^ (k - 1) - 1 ↔ k = 4) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
  have e : 2 ^ (j + 4 - 1) = 8 * 2 ^ j := by
    rw [show j + 4 - 1 = j + 3 by omega, pow_add]
    norm_num
    ring
  have hj : j < 2 ^ j := Nat.lt_two_pow_self
  rw [e]
  refine ⟨by omega, ⟨fun h => by omega, fun h => ?_⟩⟩
  obtain rfl : j = 0 := by omega
  norm_num

/-- The seven rows spanning `S ⊕ X` for k = 4. -/
abbrev R7 : Fin (4 + 3) → (Fin 15 → ZMod 2) := Fin.append rowsS rowsX4

theorem k4_two_rank (B : Finset (Finset (Fin 15))) (hB : IsPaperDesignK4 B) :
    Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (indVec '' (B : Set (Finset (Fin 15))))) = 7 := by
  rw [(paper_iff B).1 hB]
  have hmem : ∀ i, indVec (fB i) ∈ indVec '' ((B4 : Finset (Finset (Fin 15))) : Set _) :=
    fun i => ⟨fB i, Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _)), rfl⟩
  have key1 : ∀ i : Fin 15, ∃ c : Fin (4 + 3) → ZMod 2, ∑ j, c j • R7 j = indVec (fB i) := by
    decide +kernel
  have key2 : ∀ j : Fin (4 + 3), (∃ i, indVec (fB i) = R7 j) ∨
      ∃ i i', indVec (fB i) + indVec (fB i') = R7 j := by
    decide +kernel
  have hspan : Submodule.span (ZMod 2) (indVec '' ((B4 : Finset (Finset (Fin 15))) : Set _)) =
      rowSpan R7 := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
      rw [SetLike.mem_coe, rowSpan, Submodule.mem_span_range_iff_exists_fun]
      exact key1 i
    · rw [rowSpan, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rcases key2 j with ⟨i, hi⟩ | ⟨i, i', hii⟩
      · rw [← hi]
        exact Submodule.subset_span (hmem i)
      · rw [← hii]
        exact add_mem (Submodule.subset_span (hmem i)) (Submodule.subset_span (hmem i'))
  rw [hspan, rowSpan,
    finrank_span_eq_card (Fintype.linearIndependent_iff.2 (by decide +kernel)), Fintype.card_fin]

end Pankov2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Pankov2026 in
theorem solution :
    IsSimplexCode 4 (rowSpan rowsS) ∧ IsSimplexCode 4 (rowSpan rowsS4) ∧
    rowSpan rowsS ≠ rowSpan rowsS4 ∧
    IsHyperplaneOf (rowSpan rowsY4) (rowSpan rowsS) ∧
    IsHyperplaneOf (rowSpan rowsX4) (rowSpan rowsS4) ∧
    rowSpan rowsS ⊓ rowSpan rowsX4 = ⊥ ∧
    Disjoint ((rowSpan rowsS : Set (Fin 15 → ZMod 2)) \ rowSpan rowsY4)
      ((rowSpan rowsX4 : Set (Fin 15 → ZMod 2)) \ {0}) ∧
    ∃ B : Finset (Finset (Fin 15)), IsPaperDesignK4 B ∧
      IsSymmetricDesign Finset.univ B 15 8 4 ∧
      ∀ x, x ∈ ((rowSpan rowsS : Set (Fin 15 → ZMod 2)) \ rowSpan rowsY4) ∪
          ((rowSpan rowsX4 : Set (Fin 15 → ZMod 2)) \ {0}) ↔ ∃ b ∈ B, indVec b = x := by
  apply Pankov2026.theorem1_k4_arch <;> assumption
