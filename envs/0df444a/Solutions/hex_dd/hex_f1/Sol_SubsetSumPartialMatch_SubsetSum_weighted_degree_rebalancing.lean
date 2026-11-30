-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.weighted_degree_rebalancing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:49:19.283054+00:00
-- url     : https://prove2.me/submissions/58618c2f-efb6-422b-a843-4a1ee1934f2f

import Theorems.hex_9e.hex_d4.Thm_SubsetSumPartialMatch_SubsetSum_degree_pair_recursion
import Definitions.hex_49.hex_12.Def_SubsetSumPartialMatch_SubsetSum_Circuit

open SubsetSumPartialMatch.SubsetSum

namespace CIRC35

noncomputable section

variable {I J Z : Type}

/-- A middle gate is useful if it has an incoming and an outgoing edge. -/
def Useful (C : LinCircuit I J) (e : C.Mid) : Prop := (∃ x, C.L x e ≠ 0) ∧ (∃ y, C.R e y ≠ 0)

open Classical in
/-- The colors carried by useful gates. -/
def uColors (C : ColoredCircuit I J Z) : Finset Z :=
  (Finset.univ.filter (Useful C.toLinCircuit)).image C.color

open Classical in
/-- The cleaned color class: the useful gates of color `ζ`. -/
def cpart (C : ColoredCircuit I J Z) (ζ : Z) : LinCircuit I J where
  Mid := {e : C.Mid // Useful C.toLinCircuit e ∧ C.color e = ζ}
  midFintype := inferInstance
  L := Matrix.of fun x e => C.L x e.1
  R := Matrix.of fun e y => C.R e.1 y

/-- The degree-pair list of the cleaned color classes. -/
def dlist [Fintype I] [Fintype J] (C : ColoredCircuit I J Z) : List (ℝ × ℝ) :=
  (uColors C).toList.map fun ζ => (((cpart C ζ).degL : ℝ), ((cpart C ζ).degR : ℝ))

lemma sum_decomp (C : ColoredCircuit I J Z) (x : I) (y : J) :
    ∑ e, C.L x e * C.R e y = ∑ ζ ∈ uColors C, ∑ e : (cpart C ζ).Mid,
      (cpart C ζ).L x e * (cpart C ζ).R e y := by
  classical
  have h1 : ∑ e, C.L x e * C.R e y =
      ∑ e ∈ Finset.univ.filter (Useful C.toLinCircuit), C.L x e * C.R e y := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs with h
    · rfl
    · unfold Useful at h
      push Not at h
      by_cases hx : C.L x e = 0
      · simp [hx]
      · simp [h ⟨x, hx⟩ y]
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (t := uColors C) (g := C.color)
    (fun e he => Finset.mem_image_of_mem _ he)]
  apply Finset.sum_congr rfl
  intro ζ _
  rw [Finset.filter_filter]
  exact Finset.sum_subtype (p := fun e => Useful C.toLinCircuit e ∧ C.color e = ζ)
    (F := (cpart C ζ).midFintype) _ (fun e => by simp) (fun e => C.L x e * C.R e y)

/-- The inclusion of a cleaned class into the color class. -/
def toPart {C : ColoredCircuit I J Z} {ζ : Z} (e : (cpart C ζ).Mid) : (C.part ζ).Mid := ⟨e.1, e.2.2⟩

lemma cpart_degLAt_le (C : ColoredCircuit I J Z) (ζ : Z) (x : I) :
    (cpart C ζ).degLAt x ≤ (C.part ζ).degLAt x := by
  unfold LinCircuit.degLAt
  apply Finset.card_le_card_of_injOn
    (toPart (C := C) (ζ := ζ))
  · intro e he
    have he' := (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, he'⟩)
  · intro e _ f _ h
    have := congrArg Subtype.val h
    exact Subtype.ext this

lemma cpart_degRAt_le (C : ColoredCircuit I J Z) (ζ : Z) (y : J) :
    (cpart C ζ).degRAt y ≤ (C.part ζ).degRAt y := by
  unfold LinCircuit.degRAt
  apply Finset.card_le_card_of_injOn
    (toPart (C := C) (ζ := ζ))
  · intro e he
    have he' := (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, he'⟩)
  · intro e _ f _ h
    have := congrArg Subtype.val h
    exact Subtype.ext this

lemma cpart_degL_le [Fintype I] (C : ColoredCircuit I J Z) (ζ : Z) :
    (cpart C ζ).degL ≤ (C.part ζ).degL :=
  Finset.sup_le fun x _ => (cpart_degLAt_le C ζ x).trans (Finset.le_sup (Finset.mem_univ x))

lemma cpart_degR_le [Fintype J] (C : ColoredCircuit I J Z) (ζ : Z) :
    (cpart C ζ).degR ≤ (C.part ζ).degR :=
  Finset.sup_le fun x _ => (cpart_degRAt_le C ζ x).trans (Finset.le_sup (Finset.mem_univ x))

lemma part_degRAt_le (C : ColoredCircuit I J Z) (ζ : Z) (y : J) :
    (C.part ζ).degRAt y ≤ C.toLinCircuit.degRAt y := by
  unfold LinCircuit.degRAt
  apply Finset.card_le_card_of_injOn (fun e : (C.part ζ).Mid => (e.1 : C.Mid))
  · intro e he
    rw [Finset.mem_coe, Finset.mem_filter] at he ⊢
    exact ⟨Finset.mem_univ _, he.2⟩
  · intro e _ f _ h; exact Subtype.ext h

lemma part_degLAt_le (C : ColoredCircuit I J Z) (ζ : Z) (x : I) :
    (C.part ζ).degLAt x ≤ C.toLinCircuit.degLAt x := by
  unfold LinCircuit.degLAt
  apply Finset.card_le_card_of_injOn (fun e : (C.part ζ).Mid => (e.1 : C.Mid))
  · intro e he
    rw [Finset.mem_coe, Finset.mem_filter] at he ⊢
    exact ⟨Finset.mem_univ _, he.2⟩
  · intro e _ f _ h; exact Subtype.ext h

lemma cpart_degL_ge [Fintype I] (C : ColoredCircuit I J Z) (ζ : Z) (hζ : ζ ∈ uColors C) :
    1 ≤ (cpart C ζ).degL := by
  classical
  simp only [uColors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hζ
  obtain ⟨e, ⟨⟨x, hx⟩, hy⟩, rfl⟩ := hζ
  refine le_trans ?_ (Finset.le_sup (f := (cpart C (C.color e)).degLAt) (Finset.mem_univ x))
  unfold LinCircuit.degLAt
  apply Finset.card_pos.2
  exact ⟨⟨e, ⟨⟨x, hx⟩, hy⟩, rfl⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩

lemma cpart_degR_ge [Fintype J] (C : ColoredCircuit I J Z) (ζ : Z) (hζ : ζ ∈ uColors C) :
    1 ≤ (cpart C ζ).degR := by
  classical
  simp only [uColors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hζ
  obtain ⟨e, ⟨hx, ⟨y, hy⟩⟩, rfl⟩ := hζ
  refine le_trans ?_ (Finset.le_sup (f := (cpart C (C.color e)).degRAt) (Finset.mem_univ y))
  unfold LinCircuit.degRAt
  apply Finset.card_pos.2
  exact ⟨⟨e, ⟨hx, ⟨y, hy⟩⟩, rfl⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩⟩

lemma uColors_nonempty (C : ColoredCircuit I J Z) (M : Matrix I J ℤ) (hM : M ≠ 0)
    (hC : C.toLinCircuit.Computes M) : ∃ e, Useful C.toLinCircuit e := by
  classical
  obtain ⟨x, y, hxy⟩ : ∃ x y, M x y ≠ 0 := by
    by_contra h; push Not at h; exact hM (Matrix.ext h)
  rw [← hC] at hxy
  simp only [Matrix.mul_apply] at hxy
  obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
  exact ⟨e, ⟨x, left_ne_zero_of_mul he⟩, ⟨y, right_ne_zero_of_mul he⟩⟩

lemma dlist_isDP [Fintype I] [Fintype J] (C : ColoredCircuit I J Z) (M : Matrix I J ℤ)
    (hM : M ≠ 0) (hC : C.toLinCircuit.Computes M) : IsDegreePairList (dlist C) := by
  classical
  refine ⟨?_, ?_⟩
  · unfold dlist
    obtain ⟨e, he⟩ := uColors_nonempty C M hM hC
    have : C.color e ∈ uColors C :=
      Finset.mem_image_of_mem _ (by simpa using he)
    intro h
    rw [List.map_eq_nil_iff, Finset.toList_eq_nil] at h
    rw [h] at this; simp at this
  · intro p hp
    unfold dlist at hp
    rw [List.mem_map] at hp
    obtain ⟨ζ, hζ, rfl⟩ := hp
    rw [Finset.mem_toList] at hζ
    exact ⟨by dsimp only; exact_mod_cast cpart_degL_ge C ζ hζ,
      by dsimp only; exact_mod_cast cpart_degR_ge C ζ hζ⟩

lemma uColors_single (C : ColoredCircuit I J Z) (M : Matrix I J ℤ) (hM : M ≠ 0)
    (hC : C.toLinCircuit.Computes M) (hs : C.SingleColored) : ∃ ζ0, uColors C = {ζ0} := by
  classical
  obtain ⟨e, he⟩ := uColors_nonempty C M hM hC
  refine ⟨C.color e, ?_⟩
  apply Finset.eq_singleton_iff_unique_mem.2
  refine ⟨Finset.mem_image_of_mem _ (by simpa using he), ?_⟩
  intro ζ hζ
  simp only [uColors, Finset.mem_image] at hζ
  obtain ⟨f, -, rfl⟩ := hζ
  exact hs f e

lemma dlist_trivL [Fintype I] [Fintype J] (C : ColoredCircuit I J Z) (M : Matrix I J ℤ)
    (hM : M ≠ 0) (hC : C.toLinCircuit.Computes M) (hs : C.SingleColored)
    (hR : C.toLinCircuit.degR = 1) : IsTrivialLeft (dlist C) := by
  classical
  obtain ⟨ζ0, h0⟩ := uColors_single C M hM hC hs
  have hm : ζ0 ∈ uColors C := by rw [h0]; simp
  refine ⟨(cpart C ζ0).degL, by exact_mod_cast cpart_degL_ge C ζ0 hm, ?_⟩
  unfold dlist
  rw [h0, Finset.toList_singleton]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
  have h1 := cpart_degR_ge C ζ0 hm
  have h2 : (cpart C ζ0).degR ≤ 1 := by
    rw [← hR]
    exact (cpart_degR_le C ζ0).trans (Finset.sup_le fun y _ =>
      (part_degRAt_le C ζ0 y).trans (Finset.le_sup (f := C.toLinCircuit.degRAt) (Finset.mem_univ y)))
  have : (cpart C ζ0).degR = 1 := le_antisymm h2 h1
  rw [this]; simp

lemma dlist_trivR [Fintype I] [Fintype J] (C : ColoredCircuit I J Z) (M : Matrix I J ℤ)
    (hM : M ≠ 0) (hC : C.toLinCircuit.Computes M) (hs : C.SingleColored)
    (hL : C.toLinCircuit.degL = 1) : IsTrivialRight (dlist C) := by
  classical
  obtain ⟨ζ0, h0⟩ := uColors_single C M hM hC hs
  have hm : ζ0 ∈ uColors C := by rw [h0]; simp
  refine ⟨(cpart C ζ0).degR, by exact_mod_cast cpart_degR_ge C ζ0 hm, ?_⟩
  unfold dlist
  rw [h0, Finset.toList_singleton]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true]
  have h1 := cpart_degL_ge C ζ0 hm
  have h2 : (cpart C ζ0).degL ≤ 1 := by
    rw [← hL]
    exact (cpart_degL_le C ζ0).trans (Finset.sup_le fun x _ =>
      (part_degLAt_le C ζ0 x).trans (Finset.le_sup (f := C.toLinCircuit.degLAt) (Finset.mem_univ x)))
  have : (cpart C ζ0).degL = 1 := le_antisymm h2 h1
  rw [this]; simp

lemma listVolume_dlist [Fintype I] [Fintype J] (C : ColoredCircuit I J Z) (t : ℝ) :
    listVolume (dlist C) t =
      ∑ ζ ∈ uColors C, ((cpart C ζ).degL : ℝ) ^ t * ((cpart C ζ).degR : ℝ) ^ (1 - t) := by
  unfold listVolume dlist
  rw [List.map_map]
  exact Finset.sum_map_toList _ _

lemma listVolume_le [Fintype I] [Fintype J] (C : ColoredCircuit I J Z) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : listVolume (dlist C) t ≤ C.volume t := by
  classical
  rw [listVolume_dlist]
  unfold ColoredCircuit.volume
  have hsub : uColors C ⊆ C.colors := by
    intro ζ hζ
    simp only [uColors, Finset.mem_image] at hζ
    obtain ⟨e, -, rfl⟩ := hζ
    exact Finset.mem_image_of_mem _ (Finset.mem_univ e)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  apply Finset.sum_le_sum
  intro ζ _
  obtain ⟨h0, h1⟩ := ht
  exact mul_le_mul (Real.rpow_le_rpow (by positivity) (by exact_mod_cast cpart_degL_le C ζ) h0)
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast cpart_degR_le C ζ) (by linarith))
    (by positivity) (by positivity)

lemma listVolume_nonneg (W : List (ℝ × ℝ)) (hW : IsDegreePairList W) (t : ℝ) :
    0 ≤ listVolume W t := by
  unfold listVolume
  apply List.sum_nonneg
  intro z hz
  rw [List.mem_map] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  have := hW.2 p hp
  exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)

/-- The tensor power at `d + 1` splits off the first factor. -/
lemma tensorPow_succ (M : Matrix I J ℤ) (d : ℕ) (x : Fin (d + 1) → I) (y : Fin (d + 1) → J) :
    tensorPow M (d + 1) x y = M (x 0) (y 0) * tensorPow M d (Fin.tail x) (Fin.tail y) := by
  unfold tensorPow
  rw [Fin.prod_univ_succ]
  rfl

/-- The circuit `∑_ζ C_ζ ⊗ E_ζ` of the rebalancing recursion. -/
def step (C : ColoredCircuit I J Z) {d : ℕ}
    (E : uColors C → LinCircuit (Fin d → I) (Fin d → J)) :
    LinCircuit (Fin (d + 1) → I) (Fin (d + 1) → J) where
  Mid := Σ ζ : uColors C, (cpart C ζ.1).Mid × (E ζ).Mid
  midFintype := inferInstance
  L := Matrix.of fun x s => (cpart C s.1.1).L (x 0) s.2.1 * (E s.1).L (Fin.tail x) s.2.2
  R := Matrix.of fun s y => (cpart C s.1.1).R s.2.1 (y 0) * (E s.1).R s.2.2 (Fin.tail y)

lemma step_computes (C : ColoredCircuit I J Z) (M : Matrix I J ℤ)
    (hC : C.toLinCircuit.Computes M) {d : ℕ}
    (E : uColors C → LinCircuit (Fin d → I) (Fin d → J))
    (hE : ∀ ζ, (E ζ).Computes (tensorPow M d)) :
    (step C E).Computes (tensorPow M (d + 1)) := by
  unfold LinCircuit.Computes at *
  ext x y
  rw [tensorPow_succ, Matrix.mul_apply]
  have hM0 : M (x 0) (y 0) = ∑ e, C.L (x 0) e * C.R e (y 0) := by rw [← hC]; rfl
  rw [hM0]
  have hsig : ∑ s : (step C E).Mid, (step C E).L x s * (step C E).R s y =
      ∑ ζ : uColors C, ∑ p : (cpart C ζ.1).Mid × (E ζ).Mid,
        (cpart C ζ.1).L (x 0) p.1 * (E ζ).L (Fin.tail x) p.2 *
          ((cpart C ζ.1).R p.1 (y 0) * (E ζ).R p.2 (Fin.tail y)) :=
    Fintype.sum_sigma (fun s : (Σ ζ : uColors C, (cpart C ζ.1).Mid × (E ζ).Mid) =>
      (cpart C s.1.1).L (x 0) s.2.1 * (E s.1).L (Fin.tail x) s.2.2 *
          ((cpart C s.1.1).R s.2.1 (y 0) * (E s.1).R s.2.2 (Fin.tail y)))
  rw [hsig]
  have : ∀ ζ : uColors C, ∑ p : (cpart C ζ.1).Mid × (E ζ).Mid,
      (cpart C ζ.1).L (x 0) p.1 * (E ζ).L (Fin.tail x) p.2 *
        ((cpart C ζ.1).R p.1 (y 0) * (E ζ).R p.2 (Fin.tail y)) =
      (∑ e, (cpart C ζ.1).L (x 0) e * (cpart C ζ.1).R e (y 0)) *
        tensorPow M d (Fin.tail x) (Fin.tail y) := by
    intro ζ
    rw [← hE ζ, Matrix.mul_apply, Finset.sum_mul_sum, ← Finset.univ_product_univ,
      Finset.sum_product]
    apply Finset.sum_congr rfl; intro e _
    apply Finset.sum_congr rfl; intro f _
    ring
  simp only [this]
  rw [sum_decomp C (x 0) (y 0), Finset.sum_mul]
  exact Finset.sum_coe_sort (uColors C)
    (fun ζ => (∑ e : (cpart C ζ).Mid, (cpart C ζ).L (x 0) e * (cpart C ζ).R e (y 0)) *
      tensorPow M d (Fin.tail x) (Fin.tail y))

lemma step_degL [Fintype I] [Fintype J] (C : ColoredCircuit I J Z) {d : ℕ}
    (E : uColors C → LinCircuit (Fin d → I) (Fin d → J)) :
    (step C E).degL ≤ ∑ ζ : uColors C, (cpart C ζ.1).degL * (E ζ).degL := by
  unfold LinCircuit.degL
  apply Finset.sup_le
  intro x _
  unfold LinCircuit.degLAt
  calc (Finset.univ.filter fun s => (step C E).L x s ≠ 0).card
      ≤ ((Finset.univ : Finset (uColors C)).sigma fun ζ =>
          (Finset.univ.filter fun e => (cpart C ζ.1).L (x 0) e ≠ 0) ×ˢ
          (Finset.univ.filter fun f => (E ζ).L (Fin.tail x) f ≠ 0)).card := by
        apply Finset.card_le_card
        intro s hs
        rw [Finset.mem_filter] at hs
        have hs2 : (cpart C s.1.1).L (x 0) s.2.1 * (E s.1).L (Fin.tail x) s.2.2 ≠ 0 := hs.2
        exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_product.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, left_ne_zero_of_mul hs2⟩,
           Finset.mem_filter.2 ⟨Finset.mem_univ _, right_ne_zero_of_mul hs2⟩⟩⟩
    _ = ∑ ζ : uColors C, (cpart C ζ.1).degLAt (x 0) * (E ζ).degLAt (Fin.tail x) := by
        rw [Finset.card_sigma]
        apply Finset.sum_congr rfl; intro ζ _
        rw [Finset.card_product]; rfl
    _ ≤ _ := by
        apply Finset.sum_le_sum; intro ζ _
        exact Nat.mul_le_mul (Finset.le_sup (f := (cpart C ζ.1).degLAt) (Finset.mem_univ _))
          (Finset.le_sup (f := (E ζ).degLAt) (Finset.mem_univ _))

lemma step_degR [Fintype I] [Fintype J] (C : ColoredCircuit I J Z) {d : ℕ}
    (E : uColors C → LinCircuit (Fin d → I) (Fin d → J)) :
    (step C E).degR ≤ ∑ ζ : uColors C, (cpart C ζ.1).degR * (E ζ).degR := by
  unfold LinCircuit.degR
  apply Finset.sup_le
  intro y _
  unfold LinCircuit.degRAt
  calc (Finset.univ.filter fun s => (step C E).R s y ≠ 0).card
      ≤ ((Finset.univ : Finset (uColors C)).sigma fun ζ =>
          (Finset.univ.filter fun e => (cpart C ζ.1).R e (y 0) ≠ 0) ×ˢ
          (Finset.univ.filter fun f => (E ζ).R f (Fin.tail y) ≠ 0)).card := by
        apply Finset.card_le_card
        intro s hs
        rw [Finset.mem_filter] at hs
        have hs2 : (cpart C s.1.1).R s.2.1 (y 0) * (E s.1).R s.2.2 (Fin.tail y) ≠ 0 := hs.2
        exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_product.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, left_ne_zero_of_mul hs2⟩,
           Finset.mem_filter.2 ⟨Finset.mem_univ _, right_ne_zero_of_mul hs2⟩⟩⟩
    _ = ∑ ζ : uColors C, (cpart C ζ.1).degRAt (y 0) * (E ζ).degRAt (Fin.tail y) := by
        rw [Finset.card_sigma]
        apply Finset.sum_congr rfl; intro ζ _
        rw [Finset.card_product]; rfl
    _ ≤ _ := by
        apply Finset.sum_le_sum; intro ζ _
        exact Nat.mul_le_mul (Finset.le_sup (f := (cpart C ζ.1).degRAt) (Finset.mem_univ _))
          (Finset.le_sup (f := (E ζ).degRAt) (Finset.mem_univ _))

/-- The base circuit for `M^{⊗0}`: one middle gate. -/
def base : LinCircuit (Fin 0 → I) (Fin 0 → J) where
  Mid := Unit
  midFintype := inferInstance
  L := Matrix.of fun _ _ => 1
  R := Matrix.of fun _ _ => 1

/-- The construction: weighted degree at most `F_d(λ)`. -/
theorem construct [Fintype I] [Fintype J] {m : ℕ} (C : Fin m → ColoredCircuit I J Z)
    (M : Matrix I J ℤ) (hC : ∀ i, (C i).toLinCircuit.Computes M) (hm : Nonempty (Fin m)) :
    ∀ (d : ℕ) (lam : ℝ), 0 < lam →
      ∃ E : LinCircuit (Fin d → I) (Fin d → J), E.Computes (tensorPow M d) ∧
        (E.degL : ℝ) + lam * E.degR ≤ recF (fun i => dlist (C i)) d lam := by
  intro d
  induction d with
  | zero =>
    intro lam hlam
    refine ⟨base, ?_, ?_⟩
    · unfold LinCircuit.Computes
      ext x y
      show ∑ _u : Unit, (1 : ℤ) * 1 = ∏ i : Fin 0, M (x i) (y i)
      simp
    · have h1 : (base : LinCircuit (Fin 0 → I) (Fin 0 → J)).degL ≤ 1 := by
        unfold LinCircuit.degL
        exact Finset.sup_le fun x _ => (Finset.card_le_univ _).trans
          (le_of_eq (Fintype.card_eq_one_iff.2 ⟨(), fun _ => rfl⟩))
      have h2 : (base : LinCircuit (Fin 0 → I) (Fin 0 → J)).degR ≤ 1 := by
        unfold LinCircuit.degR
        exact Finset.sup_le fun x _ => (Finset.card_le_univ _).trans
          (le_of_eq (Fintype.card_eq_one_iff.2 ⟨(), fun _ => rfl⟩))
      simp only [recF]
      have h1' : ((base : LinCircuit (Fin 0 → I) (Fin 0 → J)).degL : ℝ) ≤ 1 := by exact_mod_cast h1
      have h2' : ((base : LinCircuit (Fin 0 → I) (Fin 0 → J)).degR : ℝ) ≤ 1 := by exact_mod_cast h2
      nlinarith
  | succ d ih =>
    intro lam hlam
    set W : Fin m → List (ℝ × ℝ) := fun i => dlist (C i)
    obtain ⟨i0, hi0⟩ := exists_eq_ciInf_of_finite
      (f := fun i => ((W i).map fun p => p.1 * recF W d (lam * p.2 / p.1)).sum)
    set C0 := C i0
    choose E hE using ih
    have hpos : ∀ ζ ∈ uColors C0, 0 < lam * ((cpart C0 ζ).degR : ℝ) / (cpart C0 ζ).degL := by
      intro ζ hζ
      have h1 : (1 : ℝ) ≤ (cpart C0 ζ).degL := by exact_mod_cast cpart_degL_ge C0 ζ hζ
      have h2 : (1 : ℝ) ≤ (cpart C0 ζ).degR := by exact_mod_cast cpart_degR_ge C0 ζ hζ
      positivity
    let Eζ : uColors C0 → LinCircuit (Fin d → I) (Fin d → J) := fun ζ =>
      E (lam * ((cpart C0 ζ.1).degR : ℝ) / (cpart C0 ζ.1).degL) (hpos ζ.1 ζ.2)
    refine ⟨step C0 Eζ, step_computes C0 M (hC i0) Eζ (fun ζ => (hE _ _).1), ?_⟩
    have hL := step_degL C0 Eζ
    have hR := step_degR C0 Eζ
    have hL' : ((step C0 Eζ).degL : ℝ) ≤
        ∑ ζ : uColors C0, ((cpart C0 ζ.1).degL : ℝ) * (Eζ ζ).degL := by exact_mod_cast hL
    have hR' : ((step C0 Eζ).degR : ℝ) ≤
        ∑ ζ : uColors C0, ((cpart C0 ζ.1).degR : ℝ) * (Eζ ζ).degR := by exact_mod_cast hR
    have hterm : ∀ ζ : uColors C0,
        ((cpart C0 ζ.1).degL : ℝ) * (Eζ ζ).degL + lam * (((cpart C0 ζ.1).degR : ℝ) * (Eζ ζ).degR) ≤
        ((cpart C0 ζ.1).degL : ℝ) *
          recF W d (lam * ((cpart C0 ζ.1).degR : ℝ) / (cpart C0 ζ.1).degL) := by
      intro ζ
      have ha : (0 : ℝ) < (cpart C0 ζ.1).degL := by
        have := cpart_degL_ge C0 ζ.1 ζ.2; exact_mod_cast this
      have h := (hE (lam * ((cpart C0 ζ.1).degR : ℝ) / (cpart C0 ζ.1).degL) (hpos ζ.1 ζ.2)).2
      have e1 : ((cpart C0 ζ.1).degL : ℝ) * ((Eζ ζ).degL +
          lam * ((cpart C0 ζ.1).degR : ℝ) / (cpart C0 ζ.1).degL * (Eζ ζ).degR) =
          ((cpart C0 ζ.1).degL : ℝ) * (Eζ ζ).degL + lam * (((cpart C0 ζ.1).degR : ℝ) * (Eζ ζ).degR) := by
        field_simp
      rw [← e1]
      exact mul_le_mul_of_nonneg_left h ha.le
    calc ((step C0 Eζ).degL : ℝ) + lam * (step C0 Eζ).degR
        ≤ ∑ ζ : uColors C0, ((cpart C0 ζ.1).degL : ℝ) * (Eζ ζ).degL +
            lam * ∑ ζ : uColors C0, ((cpart C0 ζ.1).degR : ℝ) * (Eζ ζ).degR := by
          gcongr
      _ = ∑ ζ : uColors C0, (((cpart C0 ζ.1).degL : ℝ) * (Eζ ζ).degL +
            lam * (((cpart C0 ζ.1).degR : ℝ) * (Eζ ζ).degR)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ ∑ ζ : uColors C0, ((cpart C0 ζ.1).degL : ℝ) *
            recF W d (lam * ((cpart C0 ζ.1).degR : ℝ) / (cpart C0 ζ.1).degL) :=
          Finset.sum_le_sum fun ζ _ => hterm ζ
      _ = ∑ ζ ∈ uColors C0, ((cpart C0 ζ).degL : ℝ) *
            recF W d (lam * ((cpart C0 ζ).degR : ℝ) / (cpart C0 ζ).degL) :=
          Finset.sum_coe_sort (uColors C0) (fun ζ => ((cpart C0 ζ).degL : ℝ) *
            recF W d (lam * ((cpart C0 ζ).degR : ℝ) / (cpart C0 ζ).degL))
      _ = ((W i0).map fun p => p.1 * recF W d (lam * p.2 / p.1)).sum := by
          simp only [W, dlist, List.map_map]
          exact (Finset.sum_map_toList _ _).symm
      _ = recF W (d + 1) lam := by rw [hi0]; rfl

end

end CIRC35

open CIRC35 in
theorem solution {I J Z : Type} [Fintype I] [Fintype J] {m : ℕ}
    (C : Fin m → ColoredCircuit I J Z) (M : Matrix I J ℤ) (hM : M ≠ 0)
    (hC : ∀ i, (C i).toLinCircuit.Computes M)
    (hR : ∃ i, (C i).SingleColored ∧ (C i).toLinCircuit.degR = 1)
    (hL : ∃ i, (C i).SingleColored ∧ (C i).toLinCircuit.degL = 1) :
    ∃ g : ℕ → ℝ, Asymptotics.IsLittleO Filter.atTop g (fun d : ℕ => (d : ℝ)) ∧
      ∀ (d : ℕ) (lam : ℝ), 0 < lam →
        ∃ E : LinCircuit (Fin d → I) (Fin d → J), E.Computes (tensorPow M d) ∧
          ∃ t ∈ Set.Icc (0 : ℝ) 1,
            (E.degL : ℝ) + lam * (E.degR : ℝ) ≤
              (2 : ℝ) ^ g d * (⨅ i, (C i).volume t) ^ d * lam ^ (1 - t) := by
  classical
  obtain ⟨iR, hsR, hdR⟩ := hR
  obtain ⟨iL, hsL, hdL⟩ := hL
  have hm : Nonempty (Fin m) := ⟨iR⟩
  set W : Fin m → List (ℝ × ℝ) := fun i => dlist (C i) with hWdef
  have hW : ∀ i, IsDegreePairList (W i) := fun i => dlist_isDP (C i) M hM (hC i)
  obtain ⟨g, hg, hrec⟩ := degree_pair_recursion W hW
    ⟨iR, dlist_trivL (C iR) M hM (hC iR) hsR hdR⟩ ⟨iL, dlist_trivR (C iL) M hM (hC iL) hsL hdL⟩
  refine ⟨g, hg, fun d lam hlam => ?_⟩
  obtain ⟨E, hE, hEb⟩ := construct C M hC hm d lam hlam
  obtain ⟨t, ht, hb⟩ := hrec d lam hlam
  refine ⟨E, hE, t, ht, hEb.trans (hb.trans ?_)⟩
  have h0 : 0 ≤ ⨅ i, listVolume (W i) t := le_ciInf fun i => listVolume_nonneg _ (hW i) t
  have h1 : (⨅ i, listVolume (W i) t) ≤ ⨅ i, (C i).volume t :=
    ciInf_mono (Set.finite_range _).bddBelow fun i => listVolume_le (C i) t ht
  gcongr
