-- Prove2me | solution 1 for CatalyticNC2.l1_level_bit
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T10:32:21.377268+00:00
-- url     : https://prove2.me/submissions/ac19d20e-22ed-4a5f-b575-0ef699e53eef
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion
import Definitions.hex_ca.hex_02.Def_CatalyticNC2_Algorithm
import Definitions.hex_b5.hex_5d.Def_CatalyticNC2_Trace
import Definitions.hex_55.hex_a5.Def_CatalyticNC2_Layout
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_d9.hex_f3.Def_CatalyticNC2_PrimSpec
import Definitions.hex_4c.hex_a4.Def_CatalyticNC2_OrderC
import Definitions.hex_c3.hex_68.Def_CatalyticNC2_OrderAlg
import Definitions.hex_08.hex_eb.Def_CatalyticNC2_StepNum
import Theorems.hex_66.hex_46.Thm_CatalyticNC2_pivotOp_unfold
import Theorems.hex_c8.hex_19.Thm_CatalyticNC2_sumOver_eq_sum_fun
import Theorems.hex_df.hex_78.Thm_CatalyticNC2_wordMatrix_entry
import Theorems.hex_30.hex_7a.Thm_CatalyticNC2_stateNum_facts
import Theorems.hex_09.hex_15.Thm_CatalyticNC2_ordC_balanced
import Theorems.hex_cc.hex_81.Thm_CatalyticNC2_endCuts_eq_filter
import Theorems.hex_3c.hex_27.Thm_CatalyticNC2_memOf_livesOn
import Theorems.hex_f2.hex_e9.Thm_CatalyticNC2_layout_size_le
import Theorems.hex_7f.hex_ff.Thm_CatalyticNC2_l1_matrix_bit
import Theorems.hex_5e.hex_4b.Thm_CatalyticNC2_l1_cut_scan

open CatalyticNC2 CatalyticMatching.General CatalyticMatching.Impl

namespace CatalyticNC2.SolLevelBit

open Finset

/-! ### Cut states selected by a number -/

section code

variable {b : ℕ}

/-- The cut states that agree with `τ` on `J` and with `σ` elsewhere. -/
def extS {w W : ℕ} (J : Finset (Fin (w + 1))) (σ : CutStates w W) (τ : ↥J → Fin W) :
    CutStates w W := fun c => if h : c ∈ J then τ ⟨c, h⟩ else σ c

/-- The code of the states of `t` at the cuts of `J`. -/
noncomputable def tcode (b : ℕ) (J : Finset (Fin (2 ^ (b + 1) - 1 + 1)))
    (t : CutStates (2 ^ (b + 1) - 1) (2 ^ b)) : ℕ :=
  Nat.ofDigits (2 ^ b) ((J.sort (· ≤ ·)).map fun c => stateNum b (t c))

theorem tcode_lt (hb : 1 ≤ b) (J : Finset (Fin (2 ^ (b + 1) - 1 + 1)))
    (t : CutStates (2 ^ (b + 1) - 1) (2 ^ b)) : tcode b J t < (2 ^ b) ^ J.card := by
  have h := Nat.ofDigits_lt_base_pow_length (b := 2 ^ b)
    (l := (J.sort (· ≤ ·)).map fun c => stateNum b (t c)) (Nat.one_lt_two_pow (by omega)) (by
      intro x hx
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
      exact (stateNum_facts b).1 _)
  simpa [tcode] using h

theorem tcode_inj (hb : 1 ≤ b) (J : Finset (Fin (2 ^ (b + 1) - 1 + 1)))
    (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b)) (τ τ' : ↥J → Fin (2 ^ b))
    (h : tcode b J (extS J σ τ) = tcode b J (extS J σ τ')) : τ = τ' := by
  have hl := Nat.ofDigits_inj_of_len_eq (Nat.one_lt_two_pow (by omega)) (by simp) (by
      intro x hx; obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx; exact (stateNum_facts b).1 _) (by
      intro x hx; obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx; exact (stateNum_facts b).1 _) h
  funext ⟨c, hc⟩
  have h1 := List.map_inj_left.1 hl c ((Finset.mem_sort _).2 hc)
  have h2 := (stateNum_facts b).2.1 h1
  simpa [extS, hc] using h2

theorem tcode_surj (hb : 1 ≤ b) (J : Finset (Fin (2 ^ (b + 1) - 1 + 1)))
    (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b)) (m : ℕ) (hm : m < (2 ^ b) ^ J.card) :
    ∃ τ : ↥J → Fin (2 ^ b), tcode b J (extS J σ τ) = m := by
  let f : (↥J → Fin (2 ^ b)) → Fin ((2 ^ b) ^ J.card) :=
    fun τ => ⟨tcode b J (extS J σ τ), tcode_lt hb J _⟩
  have hinj : Function.Injective f := fun τ τ' h =>
    tcode_inj hb J σ τ τ' (by simpa [f] using congrArg Fin.val h)
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by simp⟩
  obtain ⟨τ, hτ⟩ := hbij.2 ⟨m, hm⟩
  exact ⟨τ, by simpa [f] using congrArg Fin.val hτ⟩

/-- The cut states that agree with `σ` outside `J` and have code `m` on `J`. -/
noncomputable def decS (b : ℕ) (J : Finset (Fin (2 ^ (b + 1) - 1 + 1)))
    (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b)) (m : ℕ) : CutStates (2 ^ (b + 1) - 1) (2 ^ b) :=
  open Classical in
  if h : ∃ τ : ↥J → Fin (2 ^ b), tcode b J (extS J σ τ) = m then extS J σ h.choose else σ

theorem decS_spec (hb : 1 ≤ b) (J : Finset (Fin (2 ^ (b + 1) - 1 + 1)))
    (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b)) (m : ℕ) (hm : m < (2 ^ b) ^ J.card) :
    (∀ c, c ∉ J → decS b J σ m c = σ c) ∧ tcode b J (decS b J σ m) = m := by
  have h := tcode_surj hb J σ m hm
  unfold decS
  rw [dif_pos h]
  exact ⟨fun c hc => by simp [extS, hc], h.choose_spec⟩

theorem sum_decS (hb : 1 ≤ b) (J : Finset (Fin (2 ^ (b + 1) - 1 + 1)))
    (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b)) (F : CutStates (2 ^ (b + 1) - 1) (2 ^ b) → ZMod 2) :
    ∑ τ : ↥J → Fin (2 ^ b), F (fun c => if h : c ∈ J then τ ⟨c, h⟩ else σ c) =
      ∑ m ∈ range ((2 ^ b) ^ J.card), F (decS b J σ m) := by
  refine Finset.sum_bij (fun τ _ => tcode b J (extS J σ τ))
    (fun τ _ => mem_range.2 (tcode_lt hb J _)) (fun τ _ τ' _ h => tcode_inj hb J σ τ τ' h)
    (fun m hm => ?_) (fun τ _ => ?_)
  · obtain ⟨τ, hτ⟩ := tcode_surj hb J σ m (mem_range.1 hm)
    exact ⟨τ, mem_univ _, hτ⟩
  · have h : ∃ τ', tcode b J (extS J σ τ') = tcode b J (extS J σ τ) := ⟨τ, rfl⟩
    have e : decS b J σ (tcode b J (extS J σ τ)) = extS J σ τ := by
      unfold decS
      rw [dif_pos h, tcode_inj hb J σ _ _ h.choose_spec]
    rw [e]
    rfl

end code

/-! ### End cuts -/

section cuts

variable {w : ℕ}

theorem mem_endCuts (X : Finset (Fin w)) (c : ℕ) :
    c ∈ endCuts X ↔ c < w + 1 ∧ ((∃ y ∈ X, y.val + 1 = c) ↔ ¬ ∃ x ∈ X, x.val = c) := by
  rw [endCuts_eq_filter]
  simp only [List.mem_filter, List.mem_range, mem_image, bne_iff_ne, ne_eq, decide_eq_decide]
  by_cases h1 : (∃ a ∈ X, a.val + 1 = c) <;> by_cases h2 : (∃ a ∈ X, a.val = c) <;> simp [h1, h2]

theorem endCuts_nodup (X : Finset (Fin w)) : (endCuts X).Nodup := by
  rw [endCuts_eq_filter]
  exact List.nodup_range.filter _

theorem endCuts_length_le (X : Finset (Fin w)) (h : IsUnionOfIntervals 64 (X.map Fin.valEmbedding)) :
    (endCuts X).length ≤ 128 := by
  obtain ⟨I, hI⟩ := h
  have key : ∀ z : ℕ, (∃ x ∈ X, x.val = z) ↔ ∃ j, (I j).1 ≤ z ∧ z < (I j).2 := by
    intro z
    have := Finset.ext_iff.1 hI z
    simpa using this
  have hsub : (endCuts X).toFinset ⊆
      (univ.image fun j => (I j).1) ∪ (univ.image fun j => (I j).2) := by
    intro c hc
    rw [List.mem_toFinset, mem_endCuts] at hc
    obtain ⟨-, hc⟩ := hc
    simp only [mem_union, mem_image, mem_univ, true_and]
    by_cases hx : ∃ x ∈ X, x.val = c
    · have hny : ¬ ∃ y ∈ X, y.val + 1 = c := fun hy => (hc.1 hy) hx
      obtain ⟨j, hj1, hj2⟩ := (key c).1 hx
      left
      refine ⟨j, ?_⟩
      by_contra hne
      have : ∃ x ∈ X, x.val = c - 1 := (key (c - 1)).2 ⟨j, by omega, by omega⟩
      obtain ⟨y, hy, hyc⟩ := this
      exact hny ⟨y, hy, by omega⟩
    · have hy : ∃ y ∈ X, y.val + 1 = c := by
        by_contra hy
        exact hx (not_not.1 (fun h => hy (hc.2 h)))
      obtain ⟨y, hy, rfl⟩ := hy
      obtain ⟨j, hj1, hj2⟩ := (key y.val).1 ⟨y, hy, rfl⟩
      right
      refine ⟨j, ?_⟩
      by_contra hne
      exact hx ((key (y.val + 1)).2 ⟨j, by omega, by omega⟩)
  calc (endCuts X).length = (endCuts X).toFinset.card :=
        (List.toFinset_card_of_nodup (endCuts_nodup X)).symm
    _ ≤ ((univ.image fun j => (I j).1) ∪ (univ.image fun j => (I j).2)).card :=
        Finset.card_le_card hsub
    _ ≤ (univ.image fun j : Fin 64 => (I j).1).card + (univ.image fun j : Fin 64 => (I j).2).card :=
        Finset.card_union_le _ _
    _ ≤ 64 + 64 := Nat.add_le_add (by simpa using Finset.card_image_le (s := (univ : Finset (Fin 64))) (f := fun j => (I j).1))
        (by simpa using Finset.card_image_le (s := (univ : Finset (Fin 64))) (f := fun j => (I j).2))

theorem boundary_card (X : Finset (Fin w)) (hlen : (endCuts X).length ≤ 128) :
    (boundaryCuts X).card ≤ 128 := by
  have hsub : (boundaryCuts X).image Fin.val ⊆ (endCuts X).toFinset := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hc
    rw [List.mem_toFinset, mem_endCuts]
    refine ⟨d.isLt, ?_⟩
    simp only [boundaryCuts, leftCuts, rightCuts, mem_union, mem_sdiff, mem_image, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ] at hd
    by_cases h1 : (∃ a ∈ X, a.val + 1 = d.val) <;> by_cases h2 : (∃ a ∈ X, a.val = d.val) <;>
      simp_all
  calc (boundaryCuts X).card = ((boundaryCuts X).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (endCuts X).toFinset.card := Finset.card_le_card hsub
    _ ≤ (endCuts X).length := List.toFinset_card_le _
    _ ≤ 128 := hlen

theorem junction_sub (B B' : Finset (Fin w)) (x : Fin w) (hd : Disjoint B B') :
    junctionCuts B {x} ∪ junctionCuts (B ∪ {x}) B' ⊆ {x.castSucc, x.succ} ∪ boundaryCuts B' := by
  intro c hc
  simp only [junctionCuts, leftCuts, rightCuts, boundaryCuts, mem_union, mem_inter, mem_image,
    mem_singleton, mem_sdiff, mem_insert, exists_eq_left] at hc ⊢
  rcases hc with (⟨-, h⟩ | ⟨h, -⟩) | ⟨⟨y, hy, rfl⟩, ⟨z, hz, hzc⟩⟩ | ⟨⟨z, hz, rfl⟩, ⟨y, hy, hyc⟩⟩
  · exact Or.inl (Or.inl h.symm)
  · exact Or.inl (Or.inr h.symm)
  · rcases hy with hy | rfl
    · right; left
      refine ⟨⟨z, hz, hzc⟩, ?_⟩
      rintro ⟨z', hz', e⟩
      have : z' = y := Fin.succ_injective _ e
      subst this
      exact Finset.disjoint_left.1 hd hy hz'
    · exact Or.inl (Or.inr rfl)
  · rcases hy with hy | rfl
    · right; right
      refine ⟨⟨z, hz, rfl⟩, ?_⟩
      rintro ⟨z', hz', e⟩
      have : z' = y := Fin.castSucc_injective _ (e.trans hyc.symm)
      subst this
      exact Finset.disjoint_left.1 hd hy hz'
    · exact Or.inl (Or.inl hyc.symm)

theorem arcs_disjoint (σ : ℕ → Fin w) (k q : ℕ) (hinj : Set.InjOn σ (range (2 * k + 1))) :
    Disjoint (childArc σ (2 * k + 1) k q) (childArc σ (2 * k + 1) k (q + k)) := by
  rw [Finset.disjoint_left]
  intro y h1 h2
  simp only [childArc, mem_image, mem_range] at h1 h2
  obtain ⟨i, hi, rfl⟩ := h1
  obtain ⟨i', hi', e⟩ := h2
  have e2 := hinj (Finset.mem_coe.2 (mem_range.2 (Nat.mod_lt _ (by omega))))
    (Finset.mem_coe.2 (mem_range.2 (Nat.mod_lt _ (by omega)))) e
  have h0 := Nat.sub_mod_eq_zero_of_mod_eq e2
  have e3 : q + k + 1 + i' - (q + 1 + i) = k + i' - i := by omega
  rw [e3, Nat.mod_eq_of_lt (by omega)] at h0
  omega

theorem junction_card (B B' : Finset (Fin w)) (x : Fin w) (hd : Disjoint B B')
    (h : IsUnionOfIntervals 64 (B'.map Fin.valEmbedding)) :
    (junctionCuts B {x} ∪ junctionCuts (B ∪ {x}) B').card ≤ 130 := by
  calc _ ≤ (({x.castSucc, x.succ} : Finset (Fin (w + 1))) ∪ boundaryCuts B').card :=
        Finset.card_le_card (junction_sub B B' x hd)
    _ ≤ ({x.castSucc, x.succ} : Finset (Fin (w + 1))).card + (boundaryCuts B').card :=
        Finset.card_union_le _ _
    _ ≤ 2 + 128 := Nat.add_le_add Finset.card_le_two
        (boundary_card B' (endCuts_length_le B' h))

end cuts

/-! ### The level operator -/

section level

open Classical in
theorem wm_entry (C : Circuit) (x : List Bool) (b g : ℕ) (hb : 1 ≤ b)
    (h : Fin C.length → ZMod 2) (i : Fin (2 ^ (b + 1) - 1)) (q q' : Fin (2 ^ b)) :
    wordMatrix C x b g h i q q' =
      if (if i.val < 2 ^ b then
            stepNum (slabOp C x b g) i.val (vecBit h (slabGate C b g i.val)) (stateNum b q) =
              stateNum b q'
          else stateNum b q = stateNum b q') then 1 else 0 := by
  rw [wordMatrix_entry C x b g hb]
  by_cases hi : i.val < 2 ^ b
  · simp only [hi, if_true]
  · simp only [hi, if_false]
    by_cases hq : q = q'
    · simp [hq]
    · have : stateNum b q ≠ stateNum b q' := fun e => hq ((stateNum_facts b).2.1 e)
      simp [hq, this]

theorem sumOver_empty {w W : ℕ} (s : CutStates w W) (F : Table w W) : sumOver ∅ s F = F s := by
  unfold sumOver
  have : ∀ t : CutStates w W, (∀ c, c ∉ (∅ : Finset (Fin (w + 1))) → t c = s c) ↔ t = s :=
    fun t => by simp [funext_iff]
  simp only [this]
  simp

theorem endCuts_singleton {w : ℕ} (i : Fin w) : endCuts ({i} : Finset (Fin w)) = [i.val, i.val + 1] := by
  simp [endCuts, Finset.filter_singleton]

theorem level_one (C : Circuit) (x : List Bool) (b g : ℕ)
    (Y : Finset (Fin (2 ^ (b + 1) - 1)) → Table (2 ^ (b + 1) - 1) (2 ^ b))
    (v : Fin C.length → ZMod 2) (X : Finset (Fin (2 ^ (b + 1) - 1))) (hX : InLevel 1 X)
    (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b)) :
    ∃ i : Fin (2 ^ (b + 1) - 1), endCuts X = [i.val, i.val + 1] ∧
      levelOp (wordMatrix C x b g) (ordAlg b) 1 Y v X σ =
        wordMatrix C x b g v i (σ i.castSucc) (σ i.succ) := by
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (by simpa using hX.1)
  refine ⟨i, endCuts_singleton i, ?_⟩
  unfold levelOp
  rw [if_pos hX, if_pos rfl]
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ).ne
  have : interiorCuts ({i} : Finset (Fin (2 ^ (b + 1) - 1))) = ∅ := by
    simp [interiorCuts, leftCuts, rightCuts, hne]
  unfold trueTable
  rw [this, sumOver_empty]
  simp

/-- The child arc `B_q` of `X` at level `j + 2`. -/
def arcB (b : ℕ) (X : Finset (Fin (2 ^ (b + 1) - 1))) (j q : ℕ) : Finset (Fin (2 ^ (b + 1) - 1)) :=
  childArc (ordAlg b X) X.card (2 ^ (j + 1) - 1) q

/-- The junction cuts of the pivot `q`. -/
def Jq (b : ℕ) (X : Finset (Fin (2 ^ (b + 1) - 1))) (j q : ℕ) :
    Finset (Fin (2 ^ (b + 1) - 1 + 1)) :=
  junctionCuts (arcB b X j q) {ordAlg b X q} ∪
    junctionCuts (arcB b X j q ∪ {ordAlg b X q}) (arcB b X j (q + (2 ^ (j + 1) - 1)))

/-- The cut states for the pivot `q` and the code `m`. -/
noncomputable def tq (b : ℕ) (X : Finset (Fin (2 ^ (b + 1) - 1))) (j : ℕ)
    (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b)) (q m : ℕ) : CutStates (2 ^ (b + 1) - 1) (2 ^ b) :=
  decS b (Jq b X j q) σ m

theorem level_card (b j : ℕ) (X : Finset (Fin (2 ^ (b + 1) - 1))) (hX : InLevel (j + 2) X) :
    X.card = 2 * (2 ^ (j + 1) - 1) + 1 := by
  have h1 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
  have h2 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by rw [pow_succ]; ring
  rw [hX.1]; omega

theorem level_bij (b j : ℕ) (X : Finset (Fin (2 ^ (b + 1) - 1))) (hX : InLevel (j + 2) X) :
    Set.BijOn (ordAlg b X) (range X.card) X ∧ ∀ q, InLevel (j + 1) (arcB b X j q) :=
  ordC_balanced _ _ j X hX

theorem Jq_card (b j : ℕ) (X : Finset (Fin (2 ^ (b + 1) - 1))) (hX : InLevel (j + 2) X) (q : ℕ) :
    (Jq b X j q).card ≤ 130 := by
  obtain ⟨hbij, harc⟩ := level_bij b j X hX
  have hc := level_card b j X hX
  refine junction_card _ _ _ ?_ (harc _).2
  unfold arcB
  rw [hc] at hbij ⊢
  exact arcs_disjoint _ _ _ hbij.injOn

theorem bank_eval (G b L : ℕ) (cat : List Bool) (sl j g : ℕ) (hg : g < G)
    (B : Finset (Fin (2 ^ (b + 1) - 1))) (t : CutStates (2 ^ (b + 1) - 1) (2 ^ b))
    (h1 : 1 ≤ sl) (h2 : sl ≤ L) (h3 : 1 ≤ j) (h4 : j ≤ b) (hB : InLevel j B) :
    ((memOf (Layout.mk G b L) cat).bank sl j).2 ⟨g, hg⟩ B t =
      if cat.getD ((Layout.mk G b L).bankAddr sl j g B t) false = true then 1 else 0 := by
  simp [memOf, h1, h2, h3, h4, hB]

/-- The contribution of the pivot `q` and the code `m`. -/
def BitP (I : Instance) (b L : ℕ) (cat : List Bool) (sl j g : ℕ)
    (h : Fin I.gates.length → ZMod 2) (X : Finset (Fin (2 ^ (b + 1) - 1)))
    (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b)) (q m : ℕ) : Prop :=
  cat.getD ((Layout.mk I.gates.length b L).bankAddr sl (j + 1) g (arcB b X j q)
      (tq b X j σ q m)) false = true ∧
  cat.getD ((Layout.mk I.gates.length b L).bankAddr sl (j + 1) g
      (arcB b X j (q + (2 ^ (j + 1) - 1))) (tq b X j σ q m)) false = true ∧
  (if (ordAlg b X q).val < 2 ^ b then
      stepNum (slabOp I.gates I.input b g) (ordAlg b X q).val
        (vecBit h (slabGate I.gates b g (ordAlg b X q).val))
        (stateNum b (tq b X j σ q m (ordAlg b X q).castSucc)) =
          stateNum b (tq b X j σ q m (ordAlg b X q).succ)
    else stateNum b (tq b X j σ q m (ordAlg b X q).castSucc) =
      stateNum b (tq b X j σ q m (ordAlg b X q).succ))

open Classical in
theorem level_two (I : Instance) (b L : ℕ) (hb : 1 ≤ b) (cat : List Bool) (sl j g : ℕ)
    (hg : g < I.gates.length) (h : Fin I.gates.length → ZMod 2)
    (hsl1 : 1 ≤ sl) (hsl2 : sl ≤ L) (hj : j + 2 ≤ b + 1)
    (X : Finset (Fin (2 ^ (b + 1) - 1))) (hX : InLevel (j + 2) X)
    (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b)) :
    levelOp (wordMatrix I.gates I.input b g) (ordAlg b) (j + 2)
        (((memOf (Layout.mk I.gates.length b L) cat).bank sl (j + 2 - 1)).2 ⟨g, hg⟩) h X σ =
      ∑ q ∈ range X.card, ∑ m ∈ range ((2 ^ b) ^ (Jq b X j q).card),
        if BitP I b L cat sl j g h X σ q m then 1 else 0 := by
  obtain ⟨hbij, harc⟩ := level_bij b j X hX
  have hc := level_card b j X hX
  unfold levelOp
  rw [if_pos hX, if_neg (by omega), show j + 2 - 1 = j + 1 from rfl]
  have hpu := pivotOp_unfold (fun i => wordMatrix I.gates I.input b g h i) X (2 ^ (j + 1) - 1)
    (ordAlg b X) (by rw [← hc]; exact hbij)
    (((memOf (Layout.mk I.gates.length b L) cat).bank sl (j + 1)).2 ⟨g, hg⟩)
    (fun B => memOf_livesOn (Layout.mk I.gates.length b L) cat sl (j + 1) ⟨g, hg⟩ B) σ
  rw [← hc] at hpu
  rw [hpu]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [sumOver_eq_sum_fun]
  refine (sum_decS hb (Jq b X j q) σ (fun t =>
    ((memOf (Layout.mk I.gates.length b L) cat).bank sl (j + 1)).2 ⟨g, hg⟩ (arcB b X j q) t *
      wordMatrix I.gates I.input b g h (ordAlg b X q) (t (ordAlg b X q).castSucc)
        (t (ordAlg b X q).succ) *
      ((memOf (Layout.mk I.gates.length b L) cat).bank sl (j + 1)).2 ⟨g, hg⟩
        (arcB b X j (q + (2 ^ (j + 1) - 1))) t)).trans ?_
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have e1 := bank_eval I.gates.length b L cat sl (j + 1) g hg (arcB b X j q) (tq b X j σ q m)
    hsl1 hsl2 (by omega) (by omega) (harc q)
  have e2 := bank_eval I.gates.length b L cat sl (j + 1) g hg
    (arcB b X j (q + (2 ^ (j + 1) - 1))) (tq b X j σ q m) hsl1 hsl2 (by omega) (by omega) (harc _)
  have e3 := wm_entry I.gates I.input b g hb h (ordAlg b X q)
    (tq b X j σ q m (ordAlg b X q).castSucc) (tq b X j σ q m (ordAlg b X q).succ)
  show ((memOf (Layout.mk I.gates.length b L) cat).bank sl (j + 1)).2 ⟨g, hg⟩ (arcB b X j q)
        (tq b X j σ q m) *
      wordMatrix I.gates I.input b g h (ordAlg b X q) (tq b X j σ q m (ordAlg b X q).castSucc)
        (tq b X j σ q m (ordAlg b X q).succ) *
      ((memOf (Layout.mk I.gates.length b L) cat).bank sl (j + 1)).2 ⟨g, hg⟩
        (arcB b X j (q + (2 ^ (j + 1) - 1))) (tq b X j σ q m) = _
  rw [e1, e2, e3]
  unfold BitP
  split_ifs <;> simp_all

/-! ### Addresses -/

theorem endCuts_lt {w : ℕ} (X : Finset (Fin w)) (c : ℕ) (hc : c ∈ endCuts X) : c < w + 1 :=
  ((mem_endCuts X c).1 hc).1

theorem setCode_lt (b j : ℕ) (B : Finset (Fin (2 ^ (b + 1) - 1))) (hB : InLevel j B) :
    Nat.ofDigits (2 ^ (b + 1)) (endCuts B) < (2 ^ (b + 1)) ^ 128 := by
  have h1 : 1 < 2 ^ (b + 1) := Nat.one_lt_two_pow (by omega)
  have h := Nat.ofDigits_lt_base_pow_length (b := 2 ^ (b + 1)) (l := endCuts B) h1 (by
    intro c hc
    have := endCuts_lt B c hc
    omega)
  exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (endCuts_length_le B hB.2))

theorem stateCode_lt (b j : ℕ) (hb : 1 ≤ b) (B : Finset (Fin (2 ^ (b + 1) - 1))) (hB : InLevel j B)
    (f : ℕ → Fin (2 ^ b)) :
    Nat.ofDigits (2 ^ b) ((endCuts B).map fun c => stateNum b (f c)) < (2 ^ b) ^ 128 := by
  have h1 : 1 < 2 ^ b := Nat.one_lt_two_pow (by omega)
  have h := Nat.ofDigits_lt_base_pow_length (b := 2 ^ b)
    (l := (endCuts B).map fun c => stateNum b (f c)) h1 (by
    intro x hx
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    exact (stateNum_facts b).1 _)
  rw [List.length_map] at h
  exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (endCuts_length_le B hB.2))

theorem bankAddr_eq (G b L s j g : ℕ) (B : Finset (Fin (2 ^ (b + 1) - 1)))
    (t : CutStates (2 ^ (b + 1) - 1) (2 ^ b)) :
    (Layout.mk G b L).bankAddr s j g B t =
      ((L + 1) * G + (((s - 1) * b + (j - 1)) * G + g) * 2 ^ (256 * b + 128)) +
        Nat.ofDigits (2 ^ (b + 1)) (endCuts B) * 2 ^ (128 * b) +
        Nat.ofDigits (2 ^ b) ((endCuts B).map fun c =>
          stateNum b (t ⟨min c (2 ^ (b + 1) - 1), by omega⟩)) := by
  have e1 : (2 ^ (b + 1)) ^ 128 * (2 ^ b) ^ 128 = 2 ^ (256 * b + 128) := by
    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  have e2 : (2 ^ b) ^ 128 = 2 ^ (128 * b) := by rw [← pow_mul]; congr 1; ring
  simp only [Layout.bankAddr, Layout.block, Layout.E, Layout.W]
  rw [e1, e2]

theorem bankAddr_lt (G b L s j g : ℕ) (B : Finset (Fin (2 ^ (b + 1) - 1)))
    (t : CutStates (2 ^ (b + 1) - 1) (2 ^ b)) (h1 : 1 ≤ s) (h2 : s ≤ L) (h3 : 1 ≤ j) (h4 : j ≤ b)
    (hg : g < G) (hB : InLevel j B) :
    (Layout.mk G b L).bankAddr s j g B t < (Layout.mk G b L).size := by
  have hcX := setCode_lt b j B hB
  have hcS := stateCode_lt b j (by omega) B hB (fun c => t ⟨min c (2 ^ (b + 1) - 1), by omega⟩)
  simp only [Layout.bankAddr, Layout.size, Layout.block, Layout.E, Layout.W]
  generalize Nat.ofDigits (2 ^ (b + 1)) (endCuts B) = cX at *
  generalize Nat.ofDigits (2 ^ b) _ = cS at *
  generalize (2 ^ (b + 1)) ^ 128 = E at *
  generalize (2 ^ b) ^ 128 = W at *
  have hA : ((s - 1) * b + (j - 1)) * G + g + 1 ≤ L * b * G := by
    have e1 : (s - 1) * b + (j - 1) + 1 ≤ L * b := by
      have e0 : (s - 1) * b + b = s * b := by
        obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      have : s * b ≤ L * b := Nat.mul_le_mul_right _ h2
      omega
    calc ((s - 1) * b + (j - 1)) * G + g + 1 ≤ ((s - 1) * b + (j - 1)) * G + G := by omega
      _ = ((s - 1) * b + (j - 1) + 1) * G := by ring
      _ ≤ L * b * G := Nat.mul_le_mul_right _ e1
  have hrest : cX * W + cS < E * W := by
    calc cX * W + cS < cX * W + W := by omega
      _ = (cX + 1) * W := by ring
      _ ≤ E * W := Nat.mul_le_mul_right _ hcX
  calc (L + 1) * G + (((s - 1) * b + (j - 1)) * G + g) * (E * W) + cX * W + cS
      < (L + 1) * G + (((s - 1) * b + (j - 1)) * G + g) * (E * W) + E * W := by omega
    _ = (L + 1) * G + (((s - 1) * b + (j - 1)) * G + g + 1) * (E * W) := by ring
    _ ≤ (L + 1) * G + L * b * G * (E * W) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hA) _

end level

end CatalyticNC2.SolLevelBit

namespace CatalyticNC2.SolLevelBit

/-! ### Generic tools for register programs -/

section tools

variable {x : List Bool} {w : ℕ}

theorem rg_eq_iff (i j : ℕ) : rg i = rg j ↔ i % 512 = j % 512 := by
  simp [rg, Fin.ext_iff]

theorem rg_val' (k : ℕ) : (rg k).val = k % 512 := rfl

/-- Loop-free programs. -/
def SL : Prog NR → Prop
  | .skip => True
  | .op _ => True
  | .seq p q => SL p ∧ SL q
  | .ite _ p q => SL p ∧ SL q
  | .loop _ _ => False

/-- The final state of a loop-free program. -/
def ev (x : List Bool) (w : ℕ) : Prog NR → St NR → St NR
  | .skip, s => s
  | .op o, s => o.sem x w s
  | .seq p q, s => ev x w q (ev x w p s)
  | .ite c p q, s => if c.eval x s = true then ev x w p s else ev x w q s
  | .loop _ _, s => s

/-- A bound for the running time of a loop-free program. -/
def sz : Prog NR → ℕ
  | .skip => 0
  | .op _ => 1
  | .seq p q => sz p + sz q
  | .ite _ p q => sz p + sz q + 1
  | .loop _ _ => 0

theorem SL.exec : ∀ (P : Prog NR) (s : St NR), SL P →
    ∃ t, t ≤ sz P ∧ Exec x w P s (ev x w P s) t := by
  intro P
  induction P with
  | skip => intro s _; exact ⟨0, le_rfl, .skip s⟩
  | op o => intro s _; exact ⟨1, le_rfl, .op o s⟩
  | seq p q ihp ihq =>
    intro s h
    obtain ⟨t₁, h₁, e₁⟩ := ihp s h.1
    obtain ⟨t₂, h₂, e₂⟩ := ihq (ev x w p s) h.2
    exact ⟨t₁ + t₂, by simp only [sz]; omega, .seq e₁ e₂⟩
  | ite c p q ihp ihq =>
    intro s h
    by_cases hc : c.eval x s = true
    · obtain ⟨t₁, h₁, e₁⟩ := ihp s h.1
      refine ⟨t₁ + 1, by simp only [sz]; omega, ?_⟩
      have : ev x w (.ite c p q) s = ev x w p s := by simp [ev, hc]
      rw [this]; exact .iteT hc e₁
    · obtain ⟨t₂, h₂, e₂⟩ := ihq s h.2
      refine ⟨t₂ + 1, by simp only [sz]; omega, ?_⟩
      have : ev x w (.ite c p q) s = ev x w q s := by simp [ev, hc]
      rw [this]; exact .iteF (by simpa using hc) e₂
  | loop c p _ => intro s h; exact h.elim

theorem SL.term {P : Prog NR} (h : SL P) (s : St NR) {Q : St NR → Prop} {B : ℕ}
    (hQ : Q (ev x w P s)) (hB : sz P ≤ B) : Terminates x w P s Q B := by
  obtain ⟨t, ht, e⟩ := SL.exec (x := x) (w := w) P s h
  exact ⟨_, t, e, hQ, ht.trans hB⟩

theorem ev_regOK {P : Prog NR} (h : SL P) (s : St NR) (hs : RegOK w s) :
    RegOK w (ev x w P s) := by
  obtain ⟨t, _, e⟩ := SL.exec (x := x) (w := w) P s h
  exact e.regOK hs

/-- Register operations that write only into registers satisfying `S`. -/
def RegOp (S : Reg → Prop) : Op NR → Prop
  | .inc r => S r
  | .dec r => S r
  | .clr r => S r
  | .mov r _ => S r
  | .add r _ => S r
  | .sub r _ => S r
  | .shl r => S r
  | .shr r => S r
  | _ => False

/-- Programs made of register operations writing only into `S`. -/
def Pure (S : Reg → Prop) : Prog NR → Prop
  | .skip => True
  | .op o => RegOp S o
  | .seq p q => Pure S p ∧ Pure S q
  | .ite _ p q => Pure S p ∧ Pure S q
  | .loop _ p => Pure S p

/-- Only registers in `S` change; tapes, heads and output are untouched. -/
def PFrame (S : Reg → Prop) (s s' : St NR) : Prop :=
  (∀ q, ¬ S q → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ s'.out = s.out ∧
    s'.ih = s.ih ∧ s'.ch = s.ch

theorem PFrame.refl (S : Reg → Prop) (s : St NR) : PFrame S s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem PFrame.trans {S : Reg → Prop} {s₁ s₂ s₃ : St NR} (h₁ : PFrame S s₁ s₂)
    (h₂ : PFrame S s₂ s₃) : PFrame S s₁ s₃ :=
  ⟨fun q hq => (h₂.1 q hq).trans (h₁.1 q hq), h₂.2.1.trans h₁.2.1,
    h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.1.trans h₁.2.2.2.1, h₂.2.2.2.2.trans h₁.2.2.2.2⟩

theorem PFrame.op {S : Reg → Prop} (o : Op NR) (ho : RegOp S o) (s : St NR) :
    PFrame S s (o.sem x w s) := by
  cases o <;> simp only [RegOp] at ho
  all_goals first
    | exact ho.elim
    | exact ⟨fun q hq => setReg_reg_ne _ _ (fun e => hq (e ▸ ho)), rfl, rfl, rfl, rfl⟩

theorem exec_pframe {S : Reg → Prop} {P : Prog NR} {s s' : St NR} {t : ℕ}
    (he : Exec x w P s s' t) (hP : Pure S P) : PFrame S s s' := by
  induction he with
  | skip => exact PFrame.refl _ _
  | op o s => exact PFrame.op o hP s
  | seq _ _ ih₁ ih₂ => exact (ih₁ hP.1).trans (ih₂ hP.2)
  | iteT _ _ ih => exact ih hP.1
  | iteF _ _ ih => exact ih hP.2
  | loopF _ => exact PFrame.refl _ _
  | loopT _ _ _ ih₁ ih₂ => exact (ih₁ hP).trans (ih₂ hP)

theorem ev_pframe {S : Reg → Prop} {P : Prog NR} (h : SL P) (hP : Pure S P) (s : St NR) :
    PFrame S s (ev x w P s) := by
  obtain ⟨t, _, e⟩ := SL.exec (x := x) (w := w) P s h
  exact exec_pframe e hP

theorem term_pure {S : Reg → Prop} {P : Prog NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (hP : Pure S P) (h : Terminates x w P s Q B) :
    Terminates x w P s (fun s' => Q s' ∧ PFrame S s s') B := by
  obtain ⟨s', t, he, hq, ht⟩ := h
  exact ⟨s', t, he, ⟨hq, exec_pframe he hP⟩, ht⟩

theorem term_pg {S : Reg → Prop} {P : Prog NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (hP : Pure S P) (h : Terminates x w P s Q B) (hs : RegOK w s) :
    Terminates x w P s (fun s' => Q s' ∧ PFrame S s s' ∧ RegOK w s') B := by
  obtain ⟨s', t, he, hq, ht⟩ := h
  exact ⟨s', t, he, ⟨hq, exec_pframe he hP, he.regOK hs⟩, ht⟩

theorem exec_ch_le {P : Prog NR} {s s' : St NR} {t : ℕ} (he : Exec x w P s s' t) :
    s'.ch ≤ s.ch + t := by
  induction he with
  | skip => exact Nat.le_add_right _ _
  | op o s =>
    cases o <;> simp only [Op.sem, setReg] <;> (try split_ifs) <;> omega
  | seq _ _ ih₁ ih₂ => omega
  | iteT _ _ ih => omega
  | iteF _ _ ih => omega
  | loopF _ => omega
  | loopT _ _ _ ih₁ ih₂ => omega

/-- Facts that hold for every execution. -/
theorem term_gen {P : Prog NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (h : Terminates x w P s Q B) :
    Terminates x w P s (fun s' => Q s' ∧ (RegOK w s → RegOK w s') ∧ s'.ch ≤ s.ch + B ∧
      s'.cat.length = s.cat.length) B := by
  obtain ⟨s', t, he, hq, ht⟩ := h
  exact ⟨s', t, he, ⟨hq, he.regOK, (exec_ch_le he).trans (by omega), he.catLen⟩, ht⟩

theorem home_term (s : St NR) {Q : St NR → Prop} {B : ℕ} (h : Q { s with ch := 0 })
    (hB : 2 * s.ch + 1 ≤ B) : Terminates x w catHome s Q B :=
  ⟨_, _, exec_catHome s.ch s rfl, h, hB⟩

/-- `dst := a * b`, clobbering `cnt`. -/
def mulP (a b dst cnt : Reg) : Prog NR :=
  .seq (.op (.mov cnt a)) (.seq (.op (.clr dst))
    (.loop (.neg (.zero cnt)) (.seq (.op (.add dst b)) (.op (.dec cnt)))))

theorem mulP_spec (a b dst cnt : Reg) (h1 : dst ≠ cnt) (h2 : b ≠ dst) (h3 : b ≠ cnt)
    (s : St NR) (hv : s.reg a * s.reg b < 2 ^ w) :
    Terminates x w (mulP a b dst cnt) s (fun s' => s'.reg dst = s.reg a * s.reg b)
      (3 * s.reg a + 5) := by
  generalize hA : s.reg a = A at hv ⊢
  generalize hB : s.reg b = B at hv ⊢
  have hloop := Terminates.loop (x := x) (w := w) (c := .neg (.zero cnt))
    (p := .seq (.op (.add dst b)) (.op (.dec cnt)))
    (fun s' => s'.reg cnt ≤ A ∧ s'.reg dst = (A - s'.reg cnt) * B ∧ s'.reg b = B)
    (fun s' => s'.reg cnt) 2
    (by
      rintro s' ⟨hc1, hd, hb⟩ hc
      simp only [Cond.eval, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc
      have hstep : (A - s'.reg cnt) * B + B = (A - (s'.reg cnt - 1)) * B := by
        have : A - (s'.reg cnt - 1) = (A - s'.reg cnt) + 1 := by omega
        rw [this]; ring
      have hle : (A - (s'.reg cnt - 1)) * B ≤ A * B := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      have hmod : ((A - s'.reg cnt) * B + B) % 2 ^ w = (A - (s'.reg cnt - 1)) * B := by
        rw [hstep]; exact Nat.mod_eq_of_lt (lt_of_le_of_lt hle hv)
      refine ⟨_, 2, .seq (.op _ _) (.op _ _), ⟨⟨?_, ?_, ?_⟩, ?_⟩, le_rfl⟩
      · simp [Op.sem, setReg, Function.update_apply, h1, h1.symm]; omega
      · simp [Op.sem, setReg, Function.update_apply, h1, h1.symm, h2, hd, hb, hmod]
      · simp [Op.sem, setReg, Function.update_apply, h2, h3, hb]
      · simp [Op.sem, setReg, Function.update_apply, h1, h1.symm]; omega)
  obtain ⟨s', t, he, ⟨⟨hc1, hd, hb⟩, hc⟩, ht⟩ := hloop
    (Op.sem x w (.clr dst) (Op.sem x w (.mov cnt a) s))
    ⟨by simp [Op.sem, setReg, Function.update_apply, h1.symm, hA],
     by simp [Op.sem, setReg, Function.update_apply, h1.symm, hA],
     by simp [Op.sem, setReg, Function.update_apply, h2, h3, hB]⟩
  simp only [Cond.eval, Bool.not_eq_false', beq_iff_eq] at hc
  refine ⟨s', _, .seq (.op _ _) (.seq (.op _ _) he), ?_, ?_⟩
  · show s'.reg dst = A * B
    rw [hd, hc]; simp
  · have h0 : (Op.sem x w (.clr dst) (Op.sem x w (.mov cnt a) s)).reg cnt = A := by
      simp [Op.sem, setReg, Function.update_apply, h1.symm, hA]
    rw [h0] at ht
    omega

/-! ### Syntactic write sets -/

/-- Every register written by the program lies in `S`, and the program never writes the
catalytic tape or the output. -/
def pInS (S : Reg → Prop) : Prog NR → Prop
  | .skip => True
  | .op o => o.inS S
  | .seq p q => pInS S p ∧ pInS S q
  | .ite _ p q => pInS S p ∧ pInS S q
  | .loop _ p => pInS S p

theorem frame_of_inS {S : Reg → Prop} {P : Prog NR} {s s' : St NR} {t : ℕ}
    (he : Exec x w P s s' t) (hP : pInS S P) : Frame S s s' := by
  induction he with
  | skip s => exact Frame.refl' S s
  | op o s => exact Frame.sem (Frame.refl' S s) o hP
  | seq _ _ ih₁ ih₂ => exact Frame.trans' (ih₁ hP.1) (ih₂ hP.2)
  | iteT _ _ ih => exact ih hP.1
  | iteF _ _ ih => exact ih hP.2
  | loopF _ => exact Frame.refl' S _
  | loopT _ _ _ ih₁ ih₂ => exact Frame.trans' (ih₁ hP) (ih₂ hP)

/-- The program never moves the catalytic head. -/
def opNoCat : Op NR → Prop
  | .catL => False
  | .catR => False
  | _ => True

def pNoCat : Prog NR → Prop
  | .skip => True
  | .op o => opNoCat o
  | .seq p q => pNoCat p ∧ pNoCat q
  | .ite _ p q => pNoCat p ∧ pNoCat q
  | .loop _ p => pNoCat p

theorem ch_of_noCat {P : Prog NR} {s s' : St NR} {t : ℕ}
    (he : Exec x w P s s' t) (hP : pNoCat P) : s'.ch = s.ch := by
  induction he with
  | skip s => rfl
  | op o s =>
    cases o <;> first | rfl | exact (hP : False).elim
  | seq _ _ ih₁ ih₂ => exact (ih₂ hP.2).trans (ih₁ hP.1)
  | iteT _ _ ih => exact ih hP.1
  | iteF _ _ ih => exact ih hP.2
  | loopF _ => rfl
  | loopT _ _ _ ih₁ ih₂ => exact (ih₂ hP).trans (ih₁ hP)

/-! ### Cursor layer -/

/-- The input head at position `p` sits on the first symbol of the suffix `rest` of `x`. -/
def Cur (x : List Bool) (p : ℕ) (rest : List Bool) : Prop :=
  ∃ u : List Bool, x = u ++ rest ∧ p = u.length + 1

theorem cur_cast {p : ℕ} {r r' : List Bool} (h : Cur x p r) (e : r = r') : Cur x p r' := e ▸ h

theorem cur_sym {s : St NR} {a : Bool} {rest : List Bool} (h : Cur x s.ih (a :: rest)) :
    inSymAt x s = some a := by
  obtain ⟨u, rfl, hp⟩ := h
  simp [inSymAt, hp]

theorem cur_eval {s : St NR} {a : Bool} {rest : List Bool} (h : Cur x s.ih (a :: rest)) :
    (Cond.inSym (some true) : Cond NR).eval x s = a := by
  show (inSymAt x s == some true) = a
  rw [cur_sym h]
  cases a <;> rfl

theorem cur_inR {s : St NR} {a : Bool} {rest : List Bool} (h : Cur x s.ih (a :: rest)) :
    Cur x (Op.sem x w .inR s).ih rest := by
  obtain ⟨u, rfl, hp⟩ := h
  refine ⟨u ++ [a], by simp, ?_⟩
  have hle : s.ih ≤ (u ++ a :: rest).length := by rw [hp]; simp
  show (if s.ih ≤ (u ++ a :: rest).length then s.ih + 1 else s.ih) = (u ++ [a]).length + 1
  rw [if_pos hle, hp]; simp

theorem cur_skip {p : ℕ} {l rest : List Bool} (h : Cur x p (l ++ rest)) :
    Cur x (p + l.length) rest := by
  obtain ⟨u, rfl, hp⟩ := h
  refine ⟨u ++ l, by simp, ?_⟩
  rw [hp, List.length_append]; omega

theorem cur_bound {p : ℕ} {l rest : List Bool} (h : Cur x p (l ++ rest)) :
    p + l.length ≤ x.length + 1 := by
  obtain ⟨u, rfl, hp⟩ := h
  rw [hp, List.length_append, List.length_append]; omega

/-! ### Macros -/

theorem step_spec {s : St NR} {a : Bool} {rest : List Bool} (h : Cur x s.ih (a :: rest)) :
    Terminates x w (.op .inR) s (fun s' => Cur x s'.ih rest) 1 :=
  Terminates.op' (cur_inR h)

/-- Advance over a run of ones, stopping on the terminating zero. -/
def skipOnes : Prog NR := .loop (.inSym (some true)) (.op .inR)

theorem skipOnes_spec {rest : List Bool} : ∀ (k : ℕ) (s : St NR),
    Cur x s.ih (List.replicate k true ++ false :: rest) →
    Terminates x w skipOnes s (fun s' => Cur x s'.ih (false :: rest)) (2 * k + 1) := by
  intro k
  induction k with
  | zero =>
    intro s h
    have h' : Cur x s.ih (false :: rest) := by simpa using h
    exact ⟨s, 1, .loopF (cur_eval h'), h', by omega⟩
  | succ k ih =>
    intro s h
    have h' : Cur x s.ih (true :: (List.replicate k true ++ false :: rest)) := by
      simpa [List.replicate_succ] using h
    obtain ⟨s2, t2, he2, h2, ht2⟩ := ih _ (cur_inR (w := w) h')
    exact ⟨s2, 1 + t2 + 1, .loopT (cur_eval h') (.op _ _) he2, h2, by omega⟩

/-- Count a run of ones into `r`, stopping on the terminating zero. -/
def countOnes (r : Reg) : Prog NR :=
  .loop (.inSym (some true)) (.seq (.op (.inc r)) (.op .inR))

theorem countOnes_spec (r : Reg) {rest : List Bool} : ∀ (k : ℕ) (s : St NR),
    Cur x s.ih (List.replicate k true ++ false :: rest) → s.reg r + k < 2 ^ w →
    Terminates x w (countOnes r) s
      (fun s' => Cur x s'.ih (false :: rest) ∧ s'.reg r = s.reg r + k) (3 * k + 1) := by
  intro k
  induction k with
  | zero =>
    intro s h _
    have h' : Cur x s.ih (false :: rest) := by simpa using h
    exact ⟨s, 1, .loopF (cur_eval h'), ⟨h', rfl⟩, by omega⟩
  | succ k ih =>
    intro s h hv
    have h' : Cur x s.ih (true :: (List.replicate k true ++ false :: rest)) := by
      simpa [List.replicate_succ] using h
    have hmod : (s.reg r + 1) % 2 ^ w = s.reg r + 1 := Nat.mod_eq_of_lt (by omega)
    have hr : (Op.sem x w .inR (Op.sem x w (.inc r) s)).reg r = s.reg r + 1 := by
      show (setReg s r ((s.reg r + 1) % 2 ^ w)).reg r = s.reg r + 1
      rw [setReg_reg_self, hmod]
    have hc1 : Cur x (Op.sem x w .inR (Op.sem x w (.inc r) s)).ih
        (List.replicate k true ++ false :: rest) :=
      cur_inR (s := Op.sem x w (.inc r) s) h'
    obtain ⟨s2, t2, he2, ⟨h2, h2r⟩, ht2⟩ := ih _ hc1 (by rw [hr]; omega)
    exact ⟨s2, (1 + 1) + t2 + 1, .loopT (cur_eval h') (.seq (.op _ _) (.op _ _)) he2,
      ⟨h2, by rw [h2r, hr]; omega⟩, by omega⟩

/-! ### Sets of registers given by their numbers -/

/-- The registers whose number is in the list. -/
def VS (l : List ℕ) (q : Reg) : Prop := q.val ∈ l

theorem vs_lt (l : List ℕ) (q : Reg) (n : ℕ) (h : q.val < n) (hl : ∀ y ∈ l, n ≤ y) : ¬ VS l q :=
  fun hq => absurd (hl _ hq) (by omega)

/-! ### Shifts by the value of a register -/

/-- `r := r * 2 ^ a`, clobbering `c`. -/
def shlBy (r a c : Reg) : Prog NR :=
  .seq (.op (.mov c a)) (.loop (.neg (.zero c)) (.seq (.op (.shl r)) (.op (.dec c))))

theorem shlBy_spec (r a c : Reg) (h1 : r ≠ c) (s : St NR) (hv : s.reg r * 2 ^ s.reg a < 2 ^ w) :
    Terminates x w (shlBy r a c) s (fun s' => s'.reg r = s.reg r * 2 ^ s.reg a)
      (3 * s.reg a + 4) := by
  generalize hR : s.reg r = R at hv ⊢
  generalize hA : s.reg a = A at hv ⊢
  have hloop := Terminates.loop (x := x) (w := w) (c := .neg (.zero c))
    (p := .seq (.op (.shl r)) (.op (.dec c)))
    (fun s' => s'.reg r * 2 ^ s'.reg c = R * 2 ^ A)
    (fun s' => s'.reg c) 2
    (by
      intro s' hinv hc
      simp only [Cond.eval, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc
      obtain ⟨k, hk⟩ : ∃ k, s'.reg c = k + 1 := ⟨s'.reg c - 1, by omega⟩
      have hpow : s'.reg r * 2 ^ (k + 1) = 2 * s'.reg r * 2 ^ k := by rw [pow_succ]; ring
      have hle : 2 * s'.reg r ≤ 2 * s'.reg r * 2 ^ k := Nat.le_mul_of_pos_right _ (by positivity)
      rw [hk, hpow] at hinv
      have hmod : (2 * s'.reg r) % 2 ^ w = 2 * s'.reg r := Nat.mod_eq_of_lt (by omega)
      refine ⟨_, 2, .seq (.op _ _) (.op _ _), ⟨?_, ?_⟩, le_rfl⟩
      · simp [Op.sem, setReg, Function.update_apply, h1, h1.symm, hmod, hk]
        exact hinv
      · simp [Op.sem, setReg, Function.update_apply, h1, h1.symm]; omega)
  obtain ⟨s', t, he, ⟨hinv, hc⟩, ht⟩ := hloop (Op.sem x w (.mov c a) s)
    (by simp [Op.sem, setReg, Function.update_apply, h1, hR, hA])
  simp only [Cond.eval, Bool.not_eq_false', beq_iff_eq] at hc
  refine ⟨s', _, .seq (.op _ _) he, ?_, ?_⟩
  · show s'.reg r = R * 2 ^ A
    rw [← hinv, hc]; simp
  · have h0 : (Op.sem x w (.mov c a) s).reg c = A := by simp [Op.sem, setReg, hA]
    rw [h0] at ht; omega

/-- `r := r / 2 ^ a`, clobbering `c`. -/
def shrBy (r a c : Reg) : Prog NR :=
  .seq (.op (.mov c a)) (.loop (.neg (.zero c)) (.seq (.op (.shr r)) (.op (.dec c))))

theorem shrBy_spec (r a c : Reg) (h1 : r ≠ c) (s : St NR) :
    Terminates x w (shrBy r a c) s (fun s' => s'.reg r = s.reg r / 2 ^ s.reg a)
      (3 * s.reg a + 4) := by
  generalize hR : s.reg r = R
  generalize hA : s.reg a = A
  have hloop := Terminates.loop (x := x) (w := w) (c := .neg (.zero c))
    (p := .seq (.op (.shr r)) (.op (.dec c)))
    (fun s' => s'.reg c ≤ A ∧ s'.reg r = R / 2 ^ (A - s'.reg c))
    (fun s' => s'.reg c) 2
    (by
      rintro s' ⟨hcA, hinv⟩ hc
      simp only [Cond.eval, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc
      have e : A - (s'.reg c - 1) = (A - s'.reg c) + 1 := by omega
      refine ⟨_, 2, .seq (.op _ _) (.op _ _), ⟨⟨?_, ?_⟩, ?_⟩, le_rfl⟩
      · simp [Op.sem, setReg, Function.update_apply, h1, h1.symm]; omega
      · simp [Op.sem, setReg, Function.update_apply, h1, h1.symm]
        rw [e, hinv, Nat.div_div_eq_div_mul, pow_succ]
      · simp [Op.sem, setReg, Function.update_apply, h1, h1.symm]; omega)
  obtain ⟨s', t, he, ⟨⟨hcA, hinv⟩, hc⟩, ht⟩ := hloop (Op.sem x w (.mov c a) s)
    (by simp [Op.sem, setReg, Function.update_apply, h1, hR, hA])
  simp only [Cond.eval, Bool.not_eq_false', beq_iff_eq] at hc
  refine ⟨s', _, .seq (.op _ _) he, ?_, ?_⟩
  · show s'.reg r = R / 2 ^ A
    rw [hinv, hc]; simp
  · have h0 : (Op.sem x w (.mov c a) s).reg c = A := by simp [Op.sem, setReg, hA]
    rw [h0] at ht; omega

/-! ### Reading a cell of the catalytic tape -/

/-- `dst := 1` if the scanned cell holds `true`, else `dst := 0`. -/
def readTail (dst : Reg) : Prog NR :=
  .ite (.catSym (some true)) (.seq (.op (.clr dst)) (.op (.inc dst))) (.op (.clr dst))

/-- Read the tape cell at the address held in `a` into `dst` (as 0 or 1), clobbering `t`. -/
def readP (a t dst : Reg) : Prog NR :=
  .seq catHome (.seq (.op (.mov t a)) (.seq (catFwd t) (readTail dst)))

theorem readP_spec (a t dst : Reg) (hd : dst ≠ t) (s : St NR) (ad : ℕ) (ha : s.reg a = ad)
    (hlt : ad < s.cat.length) (h1 : 1 < 2 ^ w) :
    Terminates x w (readP a t dst) s
      (fun s' => s'.reg dst = (if s.cat.getD ad false then 1 else 0) ∧
        (∀ q, q ≠ dst → q ≠ t → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ s'.out = s.out ∧
        s'.ih = s.ih ∧ s'.ch = ad ∧ (RegOK w s → RegOK w s'))
      (2 * s.ch + 3 * ad + 8) := by
  have e1 := exec_catHome (x := x) (w := w) s.ch s rfl
  have e2 : Exec x w (.op (.mov t a)) { s with ch := 0 }
      (Op.sem x w (.mov t a) { s with ch := 0 }) 1 := .op _ _
  generalize hs1 : Op.sem x w (.mov t a) { s with ch := 0 } = s1 at e2
  have b1 : s1.reg t = ad := by rw [← hs1]; simp [Op.sem, setReg, ha]
  have b2 : s1.ch = 0 := by rw [← hs1]; rfl
  have b3 : s1.cat = s.cat := by rw [← hs1]; rfl
  have b4 : s1.out = s.out := by rw [← hs1]; rfl
  have b5 : s1.ih = s.ih := by rw [← hs1]; rfl
  have b6 : ∀ q, q ≠ t → s1.reg q = s.reg q := by
    intro q hq; rw [← hs1]; simp [Op.sem, setReg, hq]
  have e3 := exec_catFwd (x := x) (w := w) t ad s1 b1 (by rw [b2, b3]; omega)
  generalize hs2 : ({ setReg s1 t 0 with ch := s1.ch + ad } : St NR) = s2 at e3
  have c1 : s2.ch = ad := by rw [← hs2]; simp [b2]
  have c3 : s2.cat = s.cat := by rw [← hs2]; exact b3
  have c4 : s2.out = s.out := by rw [← hs2]; exact b4
  have c5 : s2.ih = s.ih := by rw [← hs2]; exact b5
  have c6 : ∀ q, q ≠ t → s2.reg q = s.reg q := by
    intro q hq; rw [← hs2]; simp [setReg, hq, b6 q hq]
  obtain ⟨t4, ht4, e4⟩ := SL.exec (x := x) (w := w) (readTail dst) s2 (by simp [SL, readTail])
  have hsz : sz (readTail dst) = 4 := by simp [sz, readTail]
  have hall := Exec.seq e1 (.seq e2 (.seq e3 e4))
  have hcond : Cond.eval x (.catSym (some true)) s2 = s.cat.getD ad false := by
    simp [Cond.eval, c1, c3, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  refine ⟨_, _, hall, ⟨?_, ?_, ?_, ?_, ?_, ?_, fun h => hall.regOK h⟩, by omega⟩
  · simp only [readTail, ev, hcond]
    cases s.cat.getD ad false <;>
      simp [Op.sem, setReg, Nat.mod_eq_of_lt h1]
  · intro q hq1 hq2
    simp only [readTail, ev]
    split_ifs <;> simp [Op.sem, setReg, hq1, c6 q hq2]
  · simp only [readTail, ev]
    split_ifs <;> simp [Op.sem, setReg, c3]
  · simp only [readTail, ev]
    split_ifs <;> simp [Op.sem, setReg, c4]
  · simp only [readTail, ev]
    split_ifs <;> simp [Op.sem, setReg, c5]
  · simp only [readTail, ev]
    split_ifs <;> simp [Op.sem, setReg, c1]

end tools

/-! ### The standing conditions -/

section core

variable {pre : List Bool} {I : Instance} {b L w : ℕ}

theorem cs_weaken {c : ℕ} {s : St NR} (h : CoreState pre I b L w c s) :
    CoreState pre I b L w 0 s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, by simp⟩

theorem cs_strengthen {c : ℕ} {s : St NR} (h : CoreState pre I b L w 0 s)
    (hc : c * (logBudget (pre ++ I.encode).length + b + L * Nat.log 2 (b + 2)) ≤ w) :
    CoreState pre I b L w c s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hc⟩

theorem cs_step {c : ℕ} {s s' : St NR} (h : CoreState pre I b L w c s) (ok : RegOK w s')
    (hr : ∀ k < 4, s'.reg (rg k) = s.reg (rg k)) (hih : s'.ih ≤ (pre ++ I.encode).length + 1)
    (hch : s'.ch ≤ (Layout.mk I.gates.length b L).size)
    (hcat : s'.cat = s.cat) : CoreState pre I b L w c s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨ok, ?_, ?_, ?_, ?_, hih, hch, ?_, h9⟩
  · rw [hr 0 (by norm_num), h2]
  · rw [hr 1 (by norm_num), h3]
  · rw [hr 2 (by norm_num), h4]
  · rw [hr 3 (by norm_num), h5]
  · rw [hcat]; exact h8

theorem cs_pf {c : ℕ} {S : Reg → Prop} {s s' : St NR} (h : CoreState pre I b L w c s)
    (hf : PFrame S s s') (ok : RegOK w s') (hS : ∀ k < 4, ¬ S (rg k)) :
    CoreState pre I b L w c s' :=
  cs_step h ok (fun k hk => hf.1 _ (hS k hk)) (by rw [hf.2.2.2.1]; exact h.2.2.2.2.2.1)
    (by rw [hf.2.2.2.2]; exact h.2.2.2.2.2.2.1) hf.2.1

end core

/-! ### Reading the number of gates from the input -/

abbrev rG : Reg := rg 110
abbrev rH : Reg := rg 111

section gates

variable {x : List Bool} {w : ℕ}

theorem encode_shape (I : Instance) :
    I.encode = List.replicate I.depthBound true ++ false ::
      (List.replicate I.gates.length true ++ false ::
        (I.gates.flatMap Gate.encode ++ (List.replicate I.input.length true ++ false ::
          (I.input ++ (List.replicate I.output true ++ false :: []))))) := by
  simp [Instance.encode, unary]

theorem encode_len (I : Instance) :
    I.encode.length = I.depthBound + I.gates.length + (I.gates.flatMap Gate.encode).length +
      2 * I.input.length + I.output + 4 := by
  rw [encode_shape]
  simp only [List.length_append, List.length_cons, List.length_replicate, List.length_nil]
  omega

/-- Move the head onto the first symbol of the encoding. -/
def progGA : Prog NR :=
  .seq inHome (.seq (.op (.mov rH (rg 3))) (.seq (inFwd rH) (.op .inR)))

theorem partGA_spec (pre enc : List Bool) (s : St NR) (h3 : s.reg (rg 3) = pre.length) :
    Terminates (pre ++ enc) w progGA s (fun s' => Cur (pre ++ enc) s'.ih enc)
      ((2 * s.ih + 1) + (1 + ((3 * pre.length + 1) + 1))) := by
  have e1 := exec_inHome (x := pre ++ enc) (w := w) s.ih s rfl
  have hs2 : (Op.sem (pre ++ enc) w (.mov rH (rg 3)) { s with ih := 0 }).reg rH
      = pre.length := by
    show (setReg { s with ih := 0 } rH (s.reg (rg 3))).reg rH = pre.length
    rw [setReg_reg_self, h3]
  have hb : (Op.sem (pre ++ enc) w (.mov rH (rg 3)) { s with ih := 0 }).ih + pre.length
      ≤ (pre ++ enc).length + 1 := by
    show 0 + pre.length ≤ (pre ++ enc).length + 1
    rw [List.length_append]; omega
  have e3 := exec_inFwd (x := pre ++ enc) (w := w) rH pre.length _ hs2 hb
  refine ⟨_, _, .seq e1 (.seq (.op _ _) (.seq e3 (.op _ _))), ⟨pre, rfl, ?_⟩, le_rfl⟩
  show (if 0 + pre.length ≤ (pre ++ enc).length then 0 + pre.length + 1 else 0 + pre.length)
    = pre.length + 1
  rw [if_pos (by rw [List.length_append]; omega)]; omega

/-- Skip the depth bound and count the number of gates into `rG`. -/
def progGB : Prog NR :=
  .seq skipOnes (.seq (.op .inR) (.seq (.op (.clr rG)) (countOnes rG)))

theorem partGB_spec (D G : ℕ) (rest : List Bool) (s : St NR)
    (h : Cur x s.ih (List.replicate D true ++ false :: (List.replicate G true ++ false :: rest)))
    (hG : G < 2 ^ w) :
    Terminates x w progGB s (fun s' => s'.reg rG = G)
      ((2 * D + 1) + (1 + (1 + (3 * G + 1)))) := by
  obtain ⟨s1, t1, he1, h1, ht1⟩ := skipOnes_spec (w := w) D s h
  have h2 : Cur x (Op.sem x w (.clr rG) (Op.sem x w .inR s1)).ih
      (List.replicate G true ++ false :: rest) := cur_inR (w := w) h1
  have hr : (Op.sem x w (.clr rG) (Op.sem x w .inR s1)).reg rG = 0 :=
    setReg_reg_self _ _ _
  obtain ⟨s4, t4, he4, ⟨h4, h4r⟩, ht4⟩ :=
    countOnes_spec (w := w) rG G _ h2 (by rw [hr]; omega)
  refine ⟨_, _, .seq he1 (.seq (.op _ _) (.seq (.op _ _) he4)), ?_, by omega⟩
  show s4.reg rG = G
  rw [h4r, hr]; omega

def progG : Prog NR := .seq progGA progGB

theorem progG_inS : pInS (fun q => q = rG ∨ q = rH) progG := by
  simp [progG, progGA, progGB, inHome, skipOnes, countOnes, inFwd, pInS, Op.inS]

theorem progG_noCat : pNoCat progG := by
  simp [progG, progGA, progGB, inHome, skipOnes, countOnes, inFwd, pNoCat, opNoCat]

theorem readG_spec (pre : List Bool) (I : Instance) (b L : ℕ) (s : St NR)
    (hcs : CoreState pre I b L w 0 s) (hW : (pre ++ I.encode).length + 2 < 2 ^ w) :
    Terminates (pre ++ I.encode) w progG s
      (fun s' => s'.reg rG = I.gates.length ∧
        (∀ q, q ≠ rG → q ≠ rH → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ s'.out = s.out ∧
        CoreState pre I b L w 0 s')
      (5 * (pre ++ I.encode).length + 12) := by
  obtain ⟨hok, h0, h1, h2, h3, hih, hch, hlay, hw⟩ := hcs
  have hlen := encode_len I
  have hn : (pre ++ I.encode).length = pre.length + (I.depthBound + I.gates.length +
      (I.gates.flatMap Gate.encode).length + 2 * I.input.length + I.output + 4) := by
    rw [List.length_append, hlen]
  obtain ⟨sA, tA, heA, hA, htA⟩ := partGA_spec (w := w) pre I.encode s h3
  obtain ⟨sB, tB, heB, hB, htB⟩ :=
    partGB_spec (w := w) I.depthBound I.gates.length _ sA (cur_cast hA (encode_shape I))
      (by omega)
  have he : Exec (pre ++ I.encode) w progG s sB (tA + tB) := .seq heA heB
  have hf := frame_of_inS he progG_inS
  have hheads := he.heads hih (hch.trans hlay)
  have hch' := ch_of_noCat he progG_noCat
  refine ⟨sB, _, he, ⟨hB, fun q hq1 hq2 => hf.1 q (by tauto), hf.2.1, hf.2.2, ?_⟩, by omega⟩
  refine ⟨he.regOK hok, ?_, ?_, ?_, ?_, hheads.1, ?_, ?_, hw⟩
  · rw [hf.1 (rg 0) (by decide), h0]
  · rw [hf.1 (rg 1) (by decide), h1]
  · rw [hf.1 (rg 2) (by decide), h2]
  · rw [hf.1 (rg 3) (by decide), h3]
  · rw [hch']; exact hch
  · rw [hf.2.1]; exact hlay

end gates

end CatalyticNC2.SolLevelBit

namespace CatalyticNC2.SolLevelBit

/-! ### Registers -/

abbrev rAcc : Reg := rg 112
abbrev rN : Reg := rg 113
abbrev rWJ : Reg := rg 114
abbrev rBase : Reg := rg 115
abbrev rAd : Reg := rg 116
abbrev rT : Reg := rg 117
abbrev rB1 : Reg := rg 118
abbrev rB2 : Reg := rg 119
abbrev rS1 : Reg := rg 120
abbrev rS2 : Reg := rg 121
abbrev rT2 : Reg := rg 122

/-! ### Frames on the registers below 160 -/

instance (l : List ℕ) (q : Reg) : Decidable (VS l q) := inferInstanceAs (Decidable (q.val ∈ l))

/-- The registers below 160 whose number is not in `l` are unchanged. -/
def FR (l : List ℕ) (s s' : St NR) : Prop :=
  ∀ r : Reg, r.val < 160 → ¬ VS l r → s'.reg r = s.reg r

theorem FR.trans {l₁ l₂ : List ℕ} {s s₁ s₂ : St NR} (h₁ : FR l₁ s s₁) (h₂ : FR l₂ s₁ s₂) :
    FR (l₁ ++ l₂) s s₂ := fun r hr hn => by
  rw [h₂ r hr (fun h => hn (List.mem_append_right _ h)),
    h₁ r hr (fun h => hn (List.mem_append_left _ h))]

theorem FR.mono {l l' : List ℕ} {s s' : St NR} (h : FR l s s') (hl : ∀ y ∈ l, y ∈ l') :
    FR l' s s' := fun r hr hn => h r hr (fun h' => hn (hl _ h'))

theorem FR.of_pf {l : List ℕ} {s s' : St NR} (h : PFrame (VS l) s s') : FR l s s' :=
  fun r _ hn => h.1 r hn

theorem FR.get {l : List ℕ} {s s' : St NR} (h : FR l s s') (k : ℕ) (hk : k < 160) (hl : k ∉ l) :
    s'.reg (rg k) = s.reg (rg k) :=
  h _ (by rw [rg_val']; omega) (by
    unfold VS; rw [rg_val', Nat.mod_eq_of_lt (by omega)]; exact hl)

theorem FR.low {l : List ℕ} {s s' : St NR} (h : FR l s s') (hl : ∀ y ∈ l, 96 ≤ y) :
    ∀ r : Reg, r.val < 96 → s'.reg r = s.reg r :=
  fun r hr => h r (by omega) (vs_lt l r 96 hr hl)

theorem FR.setReg {l : List ℕ} {s s' : St NR} (h : FR l s s') (k : ℕ) (hk : k ∈ l) (hk' : k < 512)
    (v : ℕ) : FR l s (setReg s' (rg k) v) := fun r hr hn => by
  rw [setReg_reg_ne _ _ (fun e => hn (by
    unfold VS; rw [e, rg_val', Nat.mod_eq_of_lt hk']; exact hk))]
  exact h r hr hn

theorem vs_low (l : List ℕ) (hl : ∀ y ∈ l, 4 ≤ y) : ∀ k < 4, ¬ VS l (rg k) :=
  fun k hk => vs_lt l _ 4 (by rw [rg_val']; exact lt_of_le_of_lt (Nat.mod_le _ _) hk) hl

theorem rg_ne_low (k j : ℕ) (hk : k < 4) (hj : 4 ≤ j) (hj' : j < 512) : rg k ≠ rg j := by
  intro e
  rw [rg_eq_iff] at e
  omega

section contracts

variable (pre : List Bool) (I : Instance) (b L w : ℕ)

/-- The contract of the matrix bit, for fixed parameters. -/
def MatOK (Pm : Prog NR) (cm Tm : ℕ) : Prop :=
  ∀ (sl g i u v : ℕ) (mode : Bool), 1 ≤ sl → sl ≤ L → g < I.gates.length →
    i < 2 ^ (b + 1) - 1 → u < 2 ^ b → v < 2 ^ b →
    ∀ s : St NR, CoreState pre I b L w cm s →
      s.reg (rg 4) = sl → s.reg (rg 64) = g → s.reg (rg 67) = (if mode then 1 else 0) →
      s.reg (rg 96) = i → s.reg (rg 97) = u → s.reg (rg 98) = v →
      Terminates (pre ++ I.encode) w Pm s
        (fun s' =>
          s'.reg (rg 99) =
            (if (if i < 2 ^ b then
                  stepNum (slabOp I.gates I.input b g) i
                    (vecBit
                      (if mode then ((memOf (Layout.mk I.gates.length b L) s.cat).buf sl).1
                        else 0)
                      (slabGate I.gates b g i)) u = v
                else u = v) then 1 else 0) ∧
          (∀ q : Reg, q.val < 160 → q.val ≠ 99 → s'.reg q = s.reg q) ∧
          s'.cat = s.cat ∧ s'.out = s.out ∧ CoreState pre I b L w cm s') Tm

/-- The contract of the cut scan, for fixed parameters. -/
def ScanOK (Pc : Prog NR) (cc Tc : ℕ) : Prop :=
  ∀ (j q : ℕ) (X : Finset (Fin (2 ^ (b + 1) - 1))) (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b)),
    InLevel (j + 2) X → q < X.card →
    ∀ s : St NR, CoreState pre I b L w cc s →
      s.reg (rg 5) = j + 2 →
      s.reg (rg 65) = Nat.ofDigits (2 ^ (b + 1)) (endCuts X) →
      s.reg (rg 66) = Nat.ofDigits (2 ^ b) ((endCuts X).map fun c =>
        stateNum b (σ ⟨min c (2 ^ (b + 1) - 1), by omega⟩)) →
      s.reg (rg 100) = q →
      Terminates (pre ++ I.encode) w Pc s
        (fun s' =>
          s'.reg (rg 102) = (ordAlg b X q).val ∧
          s'.reg (rg 105) = Nat.ofDigits (2 ^ (b + 1)) (endCuts (arcB b X j q)) ∧
          s'.reg (rg 107) =
            Nat.ofDigits (2 ^ (b + 1)) (endCuts (arcB b X j (q + (2 ^ (j + 1) - 1)))) ∧
          s'.reg (rg 109) = (Jq b X j q).card ∧
          (∀ t : CutStates (2 ^ (b + 1) - 1) (2 ^ b),
            (∀ c, c ∉ Jq b X j q → t c = σ c) →
            s.reg (rg 101) = tcode b (Jq b X j q) t →
            s'.reg (rg 103) = stateNum b (t (ordAlg b X q).castSucc) ∧
            s'.reg (rg 104) = stateNum b (t (ordAlg b X q).succ) ∧
            s'.reg (rg 106) = Nat.ofDigits (2 ^ b) ((endCuts (arcB b X j q)).map fun c =>
              stateNum b (t ⟨min c (2 ^ (b + 1) - 1), by omega⟩)) ∧
            s'.reg (rg 108) =
              Nat.ofDigits (2 ^ b) ((endCuts (arcB b X j (q + (2 ^ (j + 1) - 1)))).map fun c =>
                stateNum b (t ⟨min c (2 ^ (b + 1) - 1), by omega⟩))) ∧
          (∀ r : Reg, r.val < 160 → (r.val < 102 ∨ 109 < r.val) → s'.reg r = s.reg r) ∧
          s'.cat = s.cat ∧ s'.out = s.out ∧ CoreState pre I b L w cc s') Tc

end contracts

theorem matOK_of {Pm : Prog NR} {cm km : ℕ}
    (h : ∀ (pre : List Bool) (I : Instance), I.Valid →
        ∀ (b L w : ℕ), 1 ≤ b →
          ∀ (sl g i u v : ℕ) (mode : Bool), 1 ≤ sl → sl ≤ L → g < I.gates.length →
            i < 2 ^ (b + 1) - 1 → u < 2 ^ b → v < 2 ^ b →
            ∀ s : CatalyticMatching.Impl.St CatalyticMatching.Impl.NR,
              CoreState pre I b L w cm s →
              s.reg (CatalyticMatching.Impl.rg 4) = sl →
              s.reg (CatalyticMatching.Impl.rg 64) = g →
              s.reg (CatalyticMatching.Impl.rg 67) = (if mode then 1 else 0) →
              s.reg (CatalyticMatching.Impl.rg 96) = i →
              s.reg (CatalyticMatching.Impl.rg 97) = u →
              s.reg (CatalyticMatching.Impl.rg 98) = v →
              CatalyticMatching.Impl.Terminates (pre ++ I.encode) w Pm s
                (fun s' =>
                  s'.reg (CatalyticMatching.Impl.rg 99) =
                    (if (if i < 2 ^ b then
                          stepNum (slabOp I.gates I.input b g) i
                            (vecBit
                              (if mode then
                                ((memOf (Layout.mk I.gates.length b L) s.cat).buf sl).1
                              else 0)
                              (slabGate I.gates b g i)) u = v
                        else u = v) then 1 else 0) ∧
                  (∀ q : CatalyticMatching.Impl.Reg, q.val < 160 → q.val ≠ 99 →
                    s'.reg q = s.reg q) ∧
                  s'.cat = s.cat ∧ s'.out = s.out ∧ CoreState pre I b L w cm s')
                (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ km))
    (pre : List Bool) (I : Instance) (hI : I.Valid) (b L w : ℕ) (hb : 1 ≤ b) :
    MatOK pre I b L w Pm cm (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ km) :=
  fun sl g i u v mode h1 h2 h3 h4 h5 h6 s hs e1 e2 e3 e4 e5 e6 =>
    h pre I hI b L w hb sl g i u v mode h1 h2 h3 h4 h5 h6 s hs e1 e2 e3 e4 e5 e6

theorem scanOK_ex : ∃ (Pc : Prog NR) (cc kc : ℕ), ∀ (pre : List Bool) (I : Instance), I.Valid →
    ∀ (b L w : ℕ), 1 ≤ b →
      ScanOK pre I b L w Pc cc (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ kc) := by
  obtain ⟨Pc, cc, kc, hPc⟩ := l1_cut_scan
  exact ⟨Pc, cc, kc, fun pre I hI b L w hb j q X σ hX hq s hs e5 e65 e66 e100 =>
    hPc pre I hI b L w hb j q X σ hX hq s hs e5 e65 e66 e100⟩

theorem matOK_ex : ∃ (Pm : Prog NR) (cm km : ℕ), ∀ (pre : List Bool) (I : Instance), I.Valid →
    ∀ (b L w : ℕ), 1 ≤ b →
      MatOK pre I b L w Pm cm (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ km) := by
  obtain ⟨Pm, cm, km, hPm⟩ := l1_matrix_bit
  exact ⟨Pm, cm, km, fun pre I hI b L w hb => matOK_of hPm pre I hI b L w hb⟩

/-- The inputs of the level bit are in place. -/
def Inp (b sl j g : ℕ) (mode : Bool) (X : Finset (Fin (2 ^ (b + 1) - 1)))
    (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b)) (s : St NR) : Prop :=
  s.reg (rg 4) = sl ∧ s.reg (rg 5) = j ∧ s.reg (rg 64) = g ∧
  s.reg (rg 65) = Nat.ofDigits (2 ^ (b + 1)) (endCuts X) ∧
  s.reg (rg 66) = Nat.ofDigits (2 ^ b) ((endCuts X).map fun c =>
    stateNum b (σ ⟨min c (2 ^ (b + 1) - 1), by omega⟩)) ∧
  s.reg (rg 67) = (if mode then 1 else 0)

theorem Inp.of_low {b sl j g : ℕ} {mode : Bool} {X : Finset (Fin (2 ^ (b + 1) - 1))}
    {σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b)} {s s' : St NR} (h : Inp b sl j g mode X σ s)
    (hlow : ∀ r : Reg, r.val < 96 → s'.reg r = s.reg r) : Inp b sl j g mode X σ s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlow _ (by decide), h1]
  · rw [hlow _ (by decide), h2]
  · rw [hlow _ (by decide), h3]
  · rw [hlow _ (by decide), h4]
  · rw [hlow _ (by decide), h5]
  · rw [hlow _ (by decide), h6]

theorem cs_setReg {pre : List Bool} {I : Instance} {b L w c : ℕ} {s : St NR}
    (h : CoreState pre I b L w c s) (r : Reg) (v : ℕ)
    (hr : 4 ≤ r.val) (hv : v < 2 ^ w) : CoreState pre I b L w c (setReg s r v) :=
  cs_step h (h.1.setReg hv)
    (fun k hk => setReg_reg_ne _ _ (by
      intro e
      have := congrArg Fin.val e
      rw [rg_val'] at this
      omega)) h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 rfl

theorem ofDigits_pair (B a c : ℕ) : Nat.ofDigits B [a, c] = a + B * c := by
  simp [Nat.ofDigits]

section frags

variable {x : List Bool} {w : ℕ}

theorem seq_sl {P Q : Prog NR} (hP : SL P) {s : St NR} {F : St NR → Prop} {B₂ : ℕ}
    (h : Terminates x w Q (ev x w P s) F B₂) : Terminates x w (.seq P Q) s F (sz P + B₂) :=
  Terminates.seq (SL.term hP s (Q := fun s1 => s1 = ev x w P s) rfl le_rfl)
    (fun s1 hs1 => by subst hs1; exact h)

/-! ### Level 1 -/

def case1A : Prog NR :=
  .seq (.op (.mov (rg 96) (rg 65))) (.seq (.op (.mov rS2 (rg 1))) (.seq (.op (.inc rS2))
    (.op (.mov (rg 98) (rg 66)))))

def case1B : Prog NR := .seq (.op (.dec (rg 96))) (.op (.mov rT2 (rg 98)))

def case1C : Prog NR := .seq (.op (.mov (rg 97) (rg 66))) (.op (.sub (rg 97) rT2))

/-- Extract the position and the two state numbers from the codes. -/
def case1Pre : Prog NR :=
  .seq case1A (.seq (shrBy (rg 96) rS2 rT) (.seq (shrBy (rg 98) (rg 1) rT) (.seq case1B
    (.seq (shlBy rT2 (rg 1) rT) case1C))))

theorem case1Pre_spec (b i u u' : ℕ) (s : St NR) (hok : RegOK w s) (hb : s.reg (rg 1) = b)
    (h65 : s.reg (rg 65) = i + 2 ^ (b + 1) * (i + 1)) (hi : i < 2 ^ (b + 1))
    (h66 : s.reg (rg 66) = u + 2 ^ b * u') (hu : u < 2 ^ b) (hbw : b + 1 < 2 ^ w) :
    Terminates x w case1Pre s
      (fun s' => (s'.reg (rg 96) = i ∧ s'.reg (rg 97) = u ∧ s'.reg (rg 98) = u') ∧
        PFrame (VS [96, 97, 98, 117, 121, 122]) s s' ∧ RegOK w s') (9 * b + 23) := by
  refine term_pg (by
    simp [Pure, RegOp, case1Pre, case1A, case1B, case1C, shrBy, shlBy, VS, rg_val']) ?_ hok
  have hu'w : u' * 2 ^ b < 2 ^ w := by
    have := hok (rg 66); rw [h66] at this; rw [mul_comm]; omega
  have hSLA : SL case1A := by simp [SL, case1A]
  refine Terminates.mono (B := sz case1A + ((3 * (b + 1) + 4) + ((3 * b + 4) + (sz case1B +
    ((3 * b + 4) + sz case1C))))) (seq_sl hSLA ?_) (fun _ h => h)
    (by simp [sz, case1A, case1B, case1C]; omega)
  have a1 : (ev x w case1A s).reg (rg 96) = i + 2 ^ (b + 1) * (i + 1) := by
    simp [case1A, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, h65]
  have a2 : (ev x w case1A s).reg rS2 = b + 1 := by
    simp [case1A, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, hb, Nat.mod_eq_of_lt hbw]
  have a3 : (ev x w case1A s).reg (rg 98) = u + 2 ^ b * u' := by
    simp [case1A, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, h66]
  have a4 : (ev x w case1A s).reg (rg 1) = b := by
    simp [case1A, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, hb]
  have a5 : (ev x w case1A s).reg (rg 66) = u + 2 ^ b * u' := by
    simp [case1A, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, h66]
  generalize ev x w case1A s = s1 at *
  have m1 := term_pure (S := VS [96, 117]) (by simp [Pure, RegOp, shrBy, VS, rg_val'])
    (shrBy_spec (x := x) (w := w) (rg 96) rS2 rT (by decide) s1)
  refine Terminates.seq (m1.mono (fun _ h => h) (by rw [a2])) (fun s2 hs2 => ?_)
  obtain ⟨h2, f2⟩ := hs2
  have b1 : s2.reg (rg 96) = i + 1 := by
    rw [h2, a1, a2, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hi, Nat.zero_add]
  have b3 : s2.reg (rg 98) = u + 2 ^ b * u' := by rw [f2.1 _ (by decide), a3]
  have b4 : s2.reg (rg 1) = b := by rw [f2.1 _ (by decide), a4]
  have b5 : s2.reg (rg 66) = u + 2 ^ b * u' := by rw [f2.1 _ (by decide), a5]
  have m2 := term_pure (S := VS [98, 117]) (by simp [Pure, RegOp, shrBy, VS, rg_val'])
    (shrBy_spec (x := x) (w := w) (rg 98) (rg 1) rT (by decide) s2)
  refine Terminates.seq (m2.mono (fun _ h => h) (by rw [b4])) (fun s3 hs3 => ?_)
  obtain ⟨h3, f3⟩ := hs3
  have c1 : s3.reg (rg 96) = i + 1 := by rw [f3.1 _ (by decide), b1]
  have c3 : s3.reg (rg 98) = u' := by
    rw [h3, b3, b4, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hu, Nat.zero_add]
  have c4 : s3.reg (rg 1) = b := by rw [f3.1 _ (by decide), b4]
  have c5 : s3.reg (rg 66) = u + 2 ^ b * u' := by rw [f3.1 _ (by decide), b5]
  have hSLB : SL case1B := by simp [SL, case1B]
  refine seq_sl hSLB ?_
  have d1 : (ev x w case1B s3).reg (rg 96) = i := by
    simp [case1B, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, c1]
  have d2 : (ev x w case1B s3).reg rT2 = u' := by
    simp [case1B, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, c3]
  have d3 : (ev x w case1B s3).reg (rg 98) = u' := by
    simp [case1B, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, c3]
  have d4 : (ev x w case1B s3).reg (rg 1) = b := by
    simp [case1B, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, c4]
  have d5 : (ev x w case1B s3).reg (rg 66) = u + 2 ^ b * u' := by
    simp [case1B, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, c5]
  generalize ev x w case1B s3 = s4 at *
  have m4 := term_pure (S := VS [122, 117]) (by simp [Pure, RegOp, shlBy, VS, rg_val'])
    (shlBy_spec (x := x) (w := w) rT2 (rg 1) rT (by decide) s4 (by rw [d2, d4]; exact hu'w))
  refine Terminates.seq (m4.mono (fun _ h => h) (by rw [d4])) (fun s5 hs5 => ?_)
  obtain ⟨h5, f5⟩ := hs5
  rw [d2, d4] at h5
  have e1 : s5.reg (rg 96) = i := by rw [f5.1 _ (by decide), d1]
  have e3 : s5.reg (rg 98) = u' := by rw [f5.1 _ (by decide), d3]
  have e5 : s5.reg (rg 66) = u + 2 ^ b * u' := by rw [f5.1 _ (by decide), d5]
  refine SL.term (by simp [SL, case1C]) s5 ?_ le_rfl
  refine ⟨?_, ?_, ?_⟩
  · simp [case1C, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, e1]
  · simp [case1C, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, e5, h5]
    rw [mul_comm]; omega
  · simp [case1C, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, e3]

/-- The level bit at level 1. -/
def case1 (Pm : Prog NR) : Prog NR := .seq case1Pre (.seq Pm (.op (.mov (rg 68) (rg 99))))

end frags

theorem case1_spec {pre : List Bool} {I : Instance} {b L w : ℕ} {Pm : Prog NR} {cm Tm : ℕ}
    (hb : 1 ≤ b) (hPm : MatOK pre I b L w Pm cm Tm)
    (hcm : cm * (logBudget (pre ++ I.encode).length + b + L * Nat.log 2 (b + 2)) ≤ w)
    (hbw : b + 1 < 2 ^ w)
    (sl g : ℕ) (mode : Bool) (X : Finset (Fin (2 ^ (b + 1) - 1)))
    (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b))
    (Y : Finset (Fin (2 ^ (b + 1) - 1)) → Table (2 ^ (b + 1) - 1) (2 ^ b))
    (hg : g < I.gates.length) (hsl1 : 1 ≤ sl) (hsl2 : sl ≤ L) (hX : InLevel 1 X)
    (s : St NR) (hcs : CoreState pre I b L w 0 s) (hin : Inp b sl 1 g mode X σ s) :
    Terminates (pre ++ I.encode) w (case1 Pm) s
      (fun s' =>
        s'.reg (rg 68) = (if levelOp (wordMatrix I.gates I.input b g) (ordAlg b) 1 Y
            (if mode then ((memOf (Layout.mk I.gates.length b L) s.cat).buf sl).1 else 0) X σ = 1
          then 1 else 0) ∧
        (∀ r : Reg, r.val < 96 → r.val ≠ 68 → s'.reg r = s.reg r) ∧
        s'.cat = s.cat ∧ s'.out = s.out ∧ CoreState pre I b L w 0 s')
      ((9 * b + 23) + (Tm + 1)) := by
  obtain ⟨h4, -, h64, h65, h66, h67⟩ := hin
  obtain ⟨i, hend, hlev⟩ := level_one I.gates I.input b g Y
    (if mode then ((memOf (Layout.mk I.gates.length b L) s.cat).buf sl).1 else 0) X hX σ
  rw [hend] at h65 h66
  have hi := i.isLt
  have e1 : (⟨min i.val (2 ^ (b + 1) - 1), by omega⟩ : Fin (2 ^ (b + 1) - 1 + 1)) = i.castSucc :=
    Fin.ext (by simp <;> omega)
  have e2 : (⟨min (i.val + 1) (2 ^ (b + 1) - 1), by omega⟩ : Fin (2 ^ (b + 1) - 1 + 1)) =
      i.succ := Fin.ext (by simp <;> omega)
  have h65' : s.reg (rg 65) = i.val + 2 ^ (b + 1) * (i.val + 1) := by rw [h65, ofDigits_pair]
  have h66' : s.reg (rg 66) =
      stateNum b (σ i.castSucc) + 2 ^ b * stateNum b (σ i.succ) := by
    rw [h66]
    simp only [List.map_cons, List.map_nil]
    rw [ofDigits_pair, e1, e2]
  refine Terminates.seq (case1Pre_spec b i.val _ _ s hcs.1 hcs.2.2.1 h65' (by omega) h66'
    ((stateNum_facts b).1 _) hbw) (fun s1 hs1 => ?_)
  obtain ⟨⟨h96, h97, h98⟩, f1, ok1⟩ := hs1
  have cs1 := cs_pf hcs f1 ok1 (vs_low _ (by decide))
  have F1 := FR.of_pf f1
  refine Terminates.seq (hPm sl g i.val _ _ mode hsl1 hsl2 hg hi ((stateNum_facts b).1 _)
    ((stateNum_facts b).1 _) s1 (cs_strengthen cs1 hcm)
    (by rw [F1.get 4 (by norm_num) (by decide), h4])
    (by rw [F1.get 64 (by norm_num) (by decide), h64])
    (by rw [F1.get 67 (by norm_num) (by decide), h67]) h96 h97 h98)
    (fun s2 hs2 => Terminates.op' ?_)
  obtain ⟨h99, fr2, cat2, out2, cs2'⟩ := hs2
  have cs2 := cs_weaken cs2'
  refine ⟨?_, ?_, cat2.trans f1.2.1, out2.trans f1.2.2.1,
    cs_setReg cs2 (rg 68) _ (by decide) (cs2.1 _)⟩
  · show (setReg s2 (rg 68) (s2.reg (rg 99))).reg (rg 68) = _
    rw [setReg_reg_self, h99, f1.2.1, hlev, wm_entry _ _ _ _ hb]
    split_ifs <;> simp_all
  · intro r hr hne
    show (setReg s2 (rg 68) (s2.reg (rg 99))).reg r = s.reg r
    rw [setReg_reg_ne _ _ (fun e => hne (by rw [e]; rfl)), fr2 r (by omega) (by omega),
      f1.1 r (vs_lt _ r 96 hr (by decide))]

end CatalyticNC2.SolLevelBit

namespace CatalyticNC2.SolLevelBit

/-! ### Addresses of the mask cells -/

/-- The address of the first cell of the block of masks. -/
def baseOf (G b L sl j g : ℕ) : ℕ :=
  (L + 1) * G + (((sl - 1) * b + j) * G + g) * 2 ^ (256 * b + 128)

theorem bankAddr_base (G b L sl j g : ℕ) (B : Finset (Fin (2 ^ (b + 1) - 1)))
    (t : CutStates (2 ^ (b + 1) - 1) (2 ^ b)) :
    (Layout.mk G b L).bankAddr sl (j + 1) g B t =
      baseOf G b L sl j g + Nat.ofDigits (2 ^ (b + 1)) (endCuts B) * 2 ^ (128 * b) +
        Nat.ofDigits (2 ^ b) ((endCuts B).map fun c =>
          stateNum b (t ⟨min c (2 ^ (b + 1) - 1), by omega⟩)) := by
  rw [bankAddr_eq]; rfl

theorem size_eq (G b L : ℕ) :
    (Layout.mk G b L).size = (L + 1) * G + L * b * G * 2 ^ (256 * b + 128) := by
  have e1 : (2 ^ (b + 1)) ^ 128 * (2 ^ b) ^ 128 = 2 ^ (256 * b + 128) := by
    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  simp only [Layout.size, Layout.block, Layout.E, Layout.W]
  rw [e1]

theorem base_facts (G b L sl j g : ℕ) (hsl1 : 1 ≤ sl) (hsl2 : sl ≤ L) (hj : j + 1 ≤ b)
    (hg : g < G) :
    b * (sl - 1) + j + 2 ≤ (Layout.mk G b L).size ∧
    G * (b * (sl - 1) + j) + g ≤ (Layout.mk G b L).size ∧
    (G * (b * (sl - 1) + j) + g) * 2 ^ (256 * b + 128) ≤ (Layout.mk G b L).size ∧
    G * (L + 1) + (G * (b * (sl - 1) + j) + g) * 2 ^ (256 * b + 128) = baseOf G b L sl j g ∧
    baseOf G b L sl j g < (Layout.mk G b L).size ∧
    L + 1 ≤ (Layout.mk G b L).size ∧ G * (L + 1) ≤ (Layout.mk G b L).size := by
  simp only [baseOf]
  rw [size_eq]
  have hP : 4 ≤ 2 ^ (256 * b + 128) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  generalize 2 ^ (256 * b + 128) = P at *
  obtain ⟨A, hAdef⟩ : ∃ A, A = G * (b * (sl - 1) + j) + g := ⟨_, rfl⟩
  have hbase : ((sl - 1) * b + j) * G + g = A := by rw [hAdef]; ring
  rw [hbase, ← hAdef]
  have hA : A + 1 ≤ L * b * G := by
    have e1 : b * (sl - 1) + j + 1 ≤ L * b := by
      have e0 : b * (sl - 1) + b = sl * b := by
        obtain ⟨s', rfl⟩ : ∃ s', sl = s' + 1 := ⟨sl - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      have : sl * b ≤ L * b := Nat.mul_le_mul_right _ hsl2
      omega
    calc A + 1 ≤ G * (b * (sl - 1) + j) + G := by omega
      _ = (b * (sl - 1) + j + 1) * G := by ring
      _ ≤ L * b * G := Nat.mul_le_mul_right _ e1
  have hAP : (A + 1) * P ≤ L * b * G * P := Nat.mul_le_mul_right _ hA
  have hAP2 : (A + 1) * P = A * P + P := by ring
  have hA4 : A ≤ A * P := Nat.le_mul_of_pos_right _ (by omega)
  have hG1 : 1 ≤ G := by omega
  have hX : b * (sl - 1) + j ≤ G * (b * (sl - 1) + j) := Nat.le_mul_of_pos_left _ hG1
  have hL : L + 1 ≤ (L + 1) * G := Nat.le_mul_of_pos_right _ hG1
  have hc : G * (L + 1) = (L + 1) * G := Nat.mul_comm _ _
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

section frags2

variable {x : List Bool} {w : ℕ}

/-- `rAd := rBase + c * 2 ^ (128 b) + d`. -/
def addrP (c d : Reg) : Prog NR :=
  .seq (.op (.mov rAd c)) (.seq (shlBy rAd rS1 rT) (.seq (.op (.add rAd rBase))
    (.op (.add rAd d))))

theorem addrP_spec (c d : Reg) (hd : ¬ VS [116, 117] d) (b base cX cS : ℕ) (s : St NR)
    (hok : RegOK w s) (hS1 : s.reg rS1 = 128 * b) (hbase : s.reg rBase = base)
    (hc : s.reg c = cX) (hdv : s.reg d = cS) (hv : base + cX * 2 ^ (128 * b) + cS < 2 ^ w) :
    Terminates x w (addrP c d) s
      (fun s' => s'.reg rAd = base + cX * 2 ^ (128 * b) + cS ∧
        PFrame (VS [116, 117]) s s' ∧ RegOK w s')
      (3 * (128 * b) + 7) := by
  refine term_pg (by simp [Pure, RegOp, addrP, shlBy, VS, rg_val']) ?_ hok
  have hd1 : d ≠ rAd := fun e => hd (by rw [e]; decide)
  refine Terminates.mono (B := 1 + ((3 * (128 * b) + 4) + 2))
    (Terminates.seq (Terminates.op' (o := .mov rAd c)
      (Q := fun s1 => s1 = Op.sem x w (.mov rAd c) s) rfl) (fun s1 hs1 => ?_))
    (fun _ h => h) (by omega)
  subst hs1
  have a1 : (Op.sem x w (.mov rAd c) s).reg rAd = cX := by simp [Op.sem, setReg, hc]
  have a2 : (Op.sem x w (.mov rAd c) s).reg rS1 = 128 * b := by
    simp [Op.sem, setReg, Function.update_apply, rg_eq_iff, hS1]
  have a3 : (Op.sem x w (.mov rAd c) s).reg rBase = base := by
    simp [Op.sem, setReg, Function.update_apply, rg_eq_iff, hbase]
  have a4 : (Op.sem x w (.mov rAd c) s).reg d = cS := by
    simp [Op.sem, setReg, Function.update_apply, hd1, hdv]
  generalize Op.sem x w (.mov rAd c) s = s1 at *
  have m := term_pure (S := VS [116, 117]) (by simp [Pure, RegOp, shlBy, VS, rg_val'])
    (shlBy_spec (x := x) (w := w) rAd rS1 rT (by decide) s1 (by rw [a1, a2]; omega))
  refine Terminates.seq (m.mono (fun _ h => h) (by rw [a2])) (fun s2 hs2 => ?_)
  obtain ⟨h2, f2⟩ := hs2
  rw [a1, a2] at h2
  have b1 : s2.reg rBase = base := by rw [f2.1 _ (by decide), a3]
  have b2 : s2.reg d = cS := by rw [f2.1 _ hd, a4]
  refine SL.term (by simp [SL]) s2 ?_ (by simp [sz])
  have e1 : (cX * 2 ^ (128 * b) + base) % 2 ^ w = cX * 2 ^ (128 * b) + base :=
    Nat.mod_eq_of_lt (by omega)
  have e2 : (cX * 2 ^ (128 * b) + base + cS) % 2 ^ w = cX * 2 ^ (128 * b) + base + cS :=
    Nat.mod_eq_of_lt (by omega)
  simp [ev, Op.sem, setReg, Function.update_apply, hd1, h2, b1, b2, e1, e2]
  omega

def movArgs : Prog NR :=
  .seq (.op (.mov (rg 96) (rg 102))) (.seq (.op (.mov (rg 97) (rg 103)))
    (.op (.mov (rg 98) (rg 104))))

/-- Flip `rAcc` if the three bits are all set. -/
def tally : Prog NR :=
  .ite (.zero rB1) .skip (.ite (.zero rB2) .skip (.ite (.zero (rg 99)) .skip
    (.ite (.zero rAcc) (.op (.inc rAcc)) (.op (.clr rAcc)))))

theorem tally_SL : SL tally := by simp [SL, tally]

theorem tally_sz : sz tally ≤ 6 := by simp [sz, tally]

theorem tally_pure : Pure (VS [112]) tally := by simp [Pure, RegOp, tally, VS, rg_val']

theorem tally_acc (s : St NR) (h1 : 1 < 2 ^ w) :
    (ev x w tally s).reg rAcc =
      if (s.reg rB1 ≠ 0 ∧ s.reg rB2 ≠ 0 ∧ s.reg (rg 99) ≠ 0) then
        (if s.reg rAcc = 0 then 1 else 0) else s.reg rAcc := by
  by_cases c1 : s.reg rB1 = 0 <;> by_cases c2 : s.reg rB2 = 0 <;>
    by_cases c3 : s.reg (rg 99) = 0 <;> by_cases c4 : s.reg rAcc = 0 <;>
    simp [tally, ev, Cond.eval, Op.sem, setReg, c1, c2, c3, c4, Nat.mod_eq_of_lt h1]

theorem ite_ne_zero_iff (P : Prop) [Decidable P] : (if P then 1 else 0 : ℕ) ≠ 0 ↔ P := by
  split_ifs <;> simp [*]

theorem flip_cast (a : ℕ) (ha : a < 2) :
    (if a = 0 then 1 else 0 : ℕ) < 2 ∧
      (((if a = 0 then 1 else 0 : ℕ) : ℕ) : ZMod 2) = (a : ZMod 2) + 1 := by
  interval_cases a <;> exact ⟨by norm_num, by decide⟩

end frags2

section case2

variable {pre : List Bool} {I : Instance} {b L w : ℕ}

/-! ### One term of the double sum -/

/-- Scan the cuts, read the two mask bits and set up the arguments of the matrix bit. -/
def gather (Pc : Prog NR) : Prog NR :=
  .seq Pc (.seq (addrP (rg 105) (rg 106)) (.seq (readP rAd rT rB1)
    (.seq (addrP (rg 107) (rg 108)) (.seq (readP rAd rT rB2) movArgs))))

def gatherW : List ℕ := [96, 97, 98, 102, 103, 104, 105, 106, 107, 108, 109, 116, 117, 118, 119]

def gatherCost (b S Tc : ℕ) : ℕ :=
  Tc + ((3 * (128 * b) + 7) + ((5 * S + 8) + ((3 * (128 * b) + 7) + ((5 * S + 8) + 3))))

theorem gather_spec {Pc : Prog NR} {cc Tc : ℕ} (hb : 1 ≤ b)
    (hPc : ScanOK pre I b L w Pc cc Tc)
    (hcc : cc * (logBudget (pre ++ I.encode).length + b + L * Nat.log 2 (b + 2)) ≤ w)
    (hSw : (Layout.mk I.gates.length b L).size < 2 ^ w)
    (sl j g : ℕ) (mode : Bool) (X : Finset (Fin (2 ^ (b + 1) - 1)))
    (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b))
    (hg : g < I.gates.length) (hsl1 : 1 ≤ sl) (hsl2 : sl ≤ L) (hj : j + 2 ≤ b + 1)
    (hX : InLevel (j + 2) X)
    (q m : ℕ) (hq : q < X.card) (hm : m < (2 ^ b) ^ (Jq b X j q).card)
    (s : St NR) (hcs : CoreState pre I b L w 0 s) (hin : Inp b sl (j + 2) g mode X σ s)
    (hS1 : s.reg rS1 = 128 * b) (hbase : s.reg rBase = baseOf I.gates.length b L sl j g)
    (h100 : s.reg (rg 100) = q) (h101 : s.reg (rg 101) = m) :
    Terminates (pre ++ I.encode) w (gather Pc) s
      (fun s' =>
        s'.reg rB1 = (if s.cat.getD ((Layout.mk I.gates.length b L).bankAddr sl (j + 1) g
          (arcB b X j q) (tq b X j σ q m)) false then 1 else 0) ∧
        s'.reg rB2 = (if s.cat.getD ((Layout.mk I.gates.length b L).bankAddr sl (j + 1) g
          (arcB b X j (q + (2 ^ (j + 1) - 1))) (tq b X j σ q m)) false then 1 else 0) ∧
        s'.reg (rg 96) = (ordAlg b X q).val ∧
        s'.reg (rg 97) = stateNum b (tq b X j σ q m (ordAlg b X q).castSucc) ∧
        s'.reg (rg 98) = stateNum b (tq b X j σ q m (ordAlg b X q).succ) ∧
        FR gatherW s s' ∧ s'.cat = s.cat ∧ s'.out = s.out ∧ CoreState pre I b L w 0 s')
      (gatherCost b (Layout.mk I.gates.length b L).size Tc) := by
  obtain ⟨-, harc⟩ := level_bij b j X hX
  obtain ⟨hdec1, hdec2⟩ := decS_spec hb (Jq b X j q) σ m hm
  have hA1 := bankAddr_lt I.gates.length b L sl (j + 1) g (arcB b X j q) (tq b X j σ q m)
    hsl1 hsl2 (by omega) (by omega) hg (harc q)
  have hA2 := bankAddr_lt I.gates.length b L sl (j + 1) g (arcB b X j (q + (2 ^ (j + 1) - 1)))
    (tq b X j σ q m) hsl1 hsl2 (by omega) (by omega) hg (harc _)
  have hE1 := bankAddr_base I.gates.length b L sl j g (arcB b X j q) (tq b X j σ q m)
  have hE2 := bankAddr_base I.gates.length b L sl j g (arcB b X j (q + (2 ^ (j + 1) - 1)))
    (tq b X j σ q m)
  have hlay := hcs.2.2.2.2.2.2.2.1
  have h1w : 1 < 2 ^ w := by omega
  obtain ⟨h4, h5, h64, h65, h66, h67⟩ := hin
  unfold gather gatherCost
  -- scan
  refine Terminates.seq (hPc j q X σ hX hq s (cs_strengthen hcs hcc) h5 h65 h66 h100)
    (fun s1 hs1 => ?_)
  obtain ⟨c102, c105, c107, -, ct, fr1, cat1, out1, cs1'⟩ := hs1
  obtain ⟨c103, c104, c106, c108⟩ := ct (tq b X j σ q m) hdec1 (by rw [h101]; exact hdec2.symm)
  have cs1 := cs_weaken cs1'
  have F1 : FR [102, 103, 104, 105, 106, 107, 108, 109] s s1 :=
    fun r hr hn => fr1 r hr (by simp [VS] at hn; omega)
  -- first address
  refine Terminates.seq (addrP_spec (rg 105) (rg 106) (by decide) b
    (baseOf I.gates.length b L sl j g) _ _ s1 cs1.1
    (by rw [F1.get 120 (by norm_num) (by decide), hS1])
    (by rw [F1.get 115 (by norm_num) (by decide), hbase]) c105 c106
    (by rw [← hE1]; omega)) (fun s2 hs2 => ?_)
  obtain ⟨ad2, f2, ok2⟩ := hs2
  rw [← hE1] at ad2
  have cs2 := cs_pf cs1 f2 ok2 (vs_low _ (by decide))
  -- first reading
  refine Terminates.seq ((readP_spec rAd rT rB1 (by decide) s2 _ ad2
    (by rw [f2.2.1, cat1]; omega) h1w).mono (fun _ h => h)
    (by have := cs2.2.2.2.2.2.2.1; omega :
      _ ≤ 5 * (Layout.mk I.gates.length b L).size + 8)) (fun s3 hs3 => ?_)
  obtain ⟨hb1, fr3, cat3, out3, ih3, ch3, ok3⟩ := hs3
  have cs3 : CoreState pre I b L w 0 s3 :=
    cs_step cs2 (ok3 ok2)
      (fun k hk => fr3 _ (rg_ne_low k 118 hk (by norm_num) (by norm_num))
        (rg_ne_low k 117 hk (by norm_num) (by norm_num)))
      (by rw [ih3]; exact cs2.2.2.2.2.2.1) (by rw [ch3]; omega) cat3
  have F3 : FR [118, 117] s2 s3 :=
    fun r _ hn => fr3 r (fun e => hn (by rw [e]; decide)) (fun e => hn (by rw [e]; decide))
  have G3 : FR ([116, 117] ++ [118, 117]) s1 s3 := (FR.of_pf f2).trans F3
  -- second address
  refine Terminates.seq (addrP_spec (rg 107) (rg 108) (by decide) b
    (baseOf I.gates.length b L sl j g) _ _ s3 cs3.1
    (by rw [G3.get 120 (by norm_num) (by decide), F1.get 120 (by norm_num) (by decide), hS1])
    (by rw [G3.get 115 (by norm_num) (by decide), F1.get 115 (by norm_num) (by decide), hbase])
    (by rw [G3.get 107 (by norm_num) (by decide), c107])
    (by rw [G3.get 108 (by norm_num) (by decide), c108])
    (by rw [← hE2]; omega)) (fun s4 hs4 => ?_)
  obtain ⟨ad4, f4, ok4⟩ := hs4
  rw [← hE2] at ad4
  have cs4 := cs_pf cs3 f4 ok4 (vs_low _ (by decide))
  -- second reading
  refine Terminates.seq ((readP_spec rAd rT rB2 (by decide) s4 _ ad4
    (by rw [f4.2.1, cat3, f2.2.1, cat1]; omega) h1w).mono (fun _ h => h)
    (by have := cs4.2.2.2.2.2.2.1; omega :
      _ ≤ 5 * (Layout.mk I.gates.length b L).size + 8)) (fun s5 hs5 => ?_)
  obtain ⟨hb2, fr5, cat5, out5, ih5, ch5, ok5⟩ := hs5
  have cs5 : CoreState pre I b L w 0 s5 :=
    cs_step cs4 (ok5 ok4)
      (fun k hk => fr5 _ (rg_ne_low k 119 hk (by norm_num) (by norm_num))
        (rg_ne_low k 117 hk (by norm_num) (by norm_num)))
      (by rw [ih5]; exact cs4.2.2.2.2.2.1) (by rw [ch5]; omega) cat5
  have F5 : FR [119, 117] s4 s5 :=
    fun r _ hn => fr5 r (fun e => hn (by rw [e]; decide)) (fun e => hn (by rw [e]; decide))
  have G5 : FR (([116, 117] ++ [118, 117]) ++ ([116, 117] ++ [119, 117])) s1 s5 :=
    G3.trans ((FR.of_pf f4).trans F5)
  -- arguments
  have hSL : SL movArgs := by simp [SL, movArgs]
  refine SL.term hSL s5 ?_ (by simp [sz, movArgs])
  have f6 : PFrame (VS [96, 97, 98]) s5 (ev (pre ++ I.encode) w movArgs s5) :=
    ev_pframe hSL (by simp [Pure, RegOp, movArgs, VS, rg_val']) s5
  have ok6 := ev_regOK (x := pre ++ I.encode) (w := w) hSL s5 (ok5 ok4)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, cs_pf cs5 f6 ok6 (vs_low _ (by decide))⟩
  · rw [f6.1 _ (by decide), F5.get 118 (by norm_num) (by decide), f4.1 _ (by decide), hb1,
      f2.2.1, cat1]
  · rw [f6.1 _ (by decide), hb2, f4.2.1, cat3, f2.2.1, cat1]
  · have : (ev (pre ++ I.encode) w movArgs s5).reg (rg 96) = s5.reg (rg 102) := by
      simp [movArgs, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff]
    rw [this, G5.get 102 (by norm_num) (by decide), c102]
  · have : (ev (pre ++ I.encode) w movArgs s5).reg (rg 97) = s5.reg (rg 103) := by
      simp [movArgs, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff]
    rw [this, G5.get 103 (by norm_num) (by decide), c103]
  · have : (ev (pre ++ I.encode) w movArgs s5).reg (rg 98) = s5.reg (rg 104) := by
      simp [movArgs, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff]
    rw [this, G5.get 104 (by norm_num) (by decide), c104]
  · exact ((F1.trans G5).trans (FR.of_pf f6)).mono (by decide)
  · rw [f6.2.1, cat5, f4.2.1, cat3, f2.2.1, cat1]
  · rw [f6.2.2.1, out5, f4.2.2.1, out3, f2.2.2.1, out1]

/-- Process one pivot and one code. -/
def innerBody (Pm Pc : Prog NR) : Prog NR := .seq (gather Pc) (.seq Pm tally)

def innerW : List ℕ :=
  [96, 97, 98, 99, 102, 103, 104, 105, 106, 107, 108, 109, 112, 116, 117, 118, 119]

def innerCost (b S Tc Tm : ℕ) : ℕ := gatherCost b S Tc + (Tm + 6)

open Classical in
theorem innerBody_spec {Pm Pc : Prog NR} {cm cc Tm Tc : ℕ} (hb : 1 ≤ b)
    (hPm : MatOK pre I b L w Pm cm Tm) (hPc : ScanOK pre I b L w Pc cc Tc)
    (hcm : cm * (logBudget (pre ++ I.encode).length + b + L * Nat.log 2 (b + 2)) ≤ w)
    (hcc : cc * (logBudget (pre ++ I.encode).length + b + L * Nat.log 2 (b + 2)) ≤ w)
    (hSw : (Layout.mk I.gates.length b L).size < 2 ^ w)
    (sl j g : ℕ) (mode : Bool) (X : Finset (Fin (2 ^ (b + 1) - 1)))
    (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b))
    (hg : g < I.gates.length) (hsl1 : 1 ≤ sl) (hsl2 : sl ≤ L) (hj : j + 2 ≤ b + 1)
    (hX : InLevel (j + 2) X)
    (q m : ℕ) (hq : q < X.card) (hm : m < (2 ^ b) ^ (Jq b X j q).card)
    (s : St NR) (hcs : CoreState pre I b L w 0 s) (hin : Inp b sl (j + 2) g mode X σ s)
    (hS1 : s.reg rS1 = 128 * b) (hbase : s.reg rBase = baseOf I.gates.length b L sl j g)
    (h100 : s.reg (rg 100) = q) (h101 : s.reg (rg 101) = m) :
    Terminates (pre ++ I.encode) w (innerBody Pm Pc) s
      (fun s' =>
        s'.reg rAcc = (if BitP I b L s.cat sl j g (if mode then ((memOf (Layout.mk I.gates.length b L) s.cat).buf sl).1 else 0) X σ q m then
            (if s.reg rAcc = 0 then 1 else 0) else s.reg rAcc) ∧
        FR innerW s s' ∧ s'.cat = s.cat ∧ s'.out = s.out ∧ CoreState pre I b L w 0 s')
      (innerCost b (Layout.mk I.gates.length b L).size Tc Tm) := by
  have h1w : 1 < 2 ^ w := by
    have := (base_facts I.gates.length b L sl j g hsl1 hsl2 (by omega) hg).2.2.2.2.1
    omega
  unfold innerBody innerCost
  refine Terminates.seq (gather_spec hb hPc hcc hSw sl j g mode X σ hg hsl1 hsl2 hj hX q m hq hm
    s hcs hin hS1 hbase h100 h101) (fun s6 hs6 => ?_)
  obtain ⟨hb1, hb2, h96, h97, h98, F6, cat6, out6, cs6⟩ := hs6
  obtain ⟨h4, h5, h64, h65, h66, h67⟩ := hin
  refine Terminates.seq (hPm sl g _ _ _ mode hsl1 hsl2 hg (ordAlg b X q).isLt
    ((stateNum_facts b).1 _) ((stateNum_facts b).1 _) s6 (cs_strengthen cs6 hcm)
    (by rw [F6.get 4 (by norm_num) (by decide), h4])
    (by rw [F6.get 64 (by norm_num) (by decide), h64])
    (by rw [F6.get 67 (by norm_num) (by decide), h67]) h96 h97 h98) (fun s7 hs7 => ?_)
  obtain ⟨h99, fr7, cat7, out7, cs7'⟩ := hs7
  have cs7 := cs_weaken cs7'
  have F7 : FR [99] s6 s7 := fun r hr hn => fr7 r hr (by simpa [VS] using hn)
  refine SL.term tally_SL s7 ?_ tally_sz
  have f8 := ev_pframe (x := pre ++ I.encode) (w := w) tally_SL tally_pure s7
  have ok8 := ev_regOK (x := pre ++ I.encode) (w := w) tally_SL s7 cs7.1
  refine ⟨?_, ((F6.trans F7).trans (FR.of_pf f8)).mono (by decide), by rw [f8.2.1, cat7, cat6],
    by rw [f8.2.2.1, out7, out6], cs_pf cs7 f8 ok8 (vs_low _ (by decide))⟩
  rw [tally_acc s7 h1w]
  have v1 : s7.reg rB1 = _ := (F7.get 118 (by norm_num) (by decide)).trans hb1
  have v2 : s7.reg rB2 = _ := (F7.get 119 (by norm_num) (by decide)).trans hb2
  have v0 : s7.reg rAcc = s.reg rAcc :=
    (F7.get 112 (by norm_num) (by decide)).trans (F6.get 112 (by norm_num) (by decide))
  rw [cat6] at h99
  have hiff : (s7.reg rB1 ≠ 0 ∧ s7.reg rB2 ≠ 0 ∧ s7.reg (rg 99) ≠ 0) ↔
      BitP I b L s.cat sl j g (if mode then ((memOf (Layout.mk I.gates.length b L) s.cat).buf sl).1 else 0) X σ q m := by
    rw [v1, v2, h99, ite_ne_zero_iff, ite_ne_zero_iff, ite_ne_zero_iff]
    rfl
  rw [v0]
  by_cases hB : BitP I b L s.cat sl j g (if mode then ((memOf (Layout.mk I.gates.length b L) s.cat).buf sl).1 else 0) X σ q m
  · rw [if_pos (hiff.2 hB), if_pos hB]
  · rw [if_neg (fun h => hB (hiff.1 h)), if_neg hB]

/-! ### The sum over the codes -/

def innerLoop (Pm Pc : Prog NR) : Prog NR :=
  .loop (.lt (rg 101) rWJ) (.seq (innerBody Pm Pc) (.op (.inc (rg 101))))

def loopW : List ℕ :=
  [96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 112, 116, 117, 118, 119]

open Classical in
theorem innerLoop_spec {Pm Pc : Prog NR} {cm cc Tm Tc : ℕ} (hb : 1 ≤ b)
    (hPm : MatOK pre I b L w Pm cm Tm) (hPc : ScanOK pre I b L w Pc cc Tc)
    (hcm : cm * (logBudget (pre ++ I.encode).length + b + L * Nat.log 2 (b + 2)) ≤ w)
    (hcc : cc * (logBudget (pre ++ I.encode).length + b + L * Nat.log 2 (b + 2)) ≤ w)
    (hSw : (Layout.mk I.gates.length b L).size < 2 ^ w)
    (sl j g : ℕ) (mode : Bool) (X : Finset (Fin (2 ^ (b + 1) - 1)))
    (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b))
    (hg : g < I.gates.length) (hsl1 : 1 ≤ sl) (hsl2 : sl ≤ L) (hj : j + 2 ≤ b + 1)
    (hX : InLevel (j + 2) X)
    (q : ℕ) (hq : q < X.card) (WJ : ℕ) (hWJ : WJ = (2 ^ b) ^ (Jq b X j q).card)
    (hWJw : WJ < 2 ^ w)
    (s : St NR) (hcs : CoreState pre I b L w 0 s) (hin : Inp b sl (j + 2) g mode X σ s)
    (hS1 : s.reg rS1 = 128 * b) (hbase : s.reg rBase = baseOf I.gates.length b L sl j g)
    (h100 : s.reg (rg 100) = q) (h101 : s.reg (rg 101) = 0) (hwj : s.reg rWJ = WJ)
    (hacc : s.reg rAcc < 2) :
    Terminates (pre ++ I.encode) w (innerLoop Pm Pc) s
      (fun s' => s'.reg rAcc < 2 ∧
        ((s'.reg rAcc : ℕ) : ZMod 2) = ((s.reg rAcc : ℕ) : ZMod 2) +
          ∑ m ∈ Finset.range WJ, (if BitP I b L s.cat sl j g (if mode then ((memOf (Layout.mk I.gates.length b L) s.cat).buf sl).1 else 0) X σ q m then 1 else 0) ∧
        FR loopW s s' ∧ s'.cat = s.cat ∧ s'.out = s.out ∧ CoreState pre I b L w 0 s')
      ((WJ + 1) * (innerCost b (Layout.mk I.gates.length b L).size Tc Tm + 1 + 1)) := by
  have hloop := Terminates.loop (x := pre ++ I.encode) (w := w) (c := .lt (rg 101) rWJ)
    (p := .seq (innerBody Pm Pc) (.op (.inc (rg 101))))
    (fun s' => CoreState pre I b L w 0 s' ∧ FR loopW s s' ∧ s'.cat = s.cat ∧ s'.out = s.out ∧
      s'.reg (rg 101) ≤ WJ ∧ s'.reg rAcc < 2 ∧
      ((s'.reg rAcc : ℕ) : ZMod 2) = ((s.reg rAcc : ℕ) : ZMod 2) +
        ∑ m ∈ Finset.range (s'.reg (rg 101)),
          (if BitP I b L s.cat sl j g (if mode then ((memOf (Layout.mk I.gates.length b L) s.cat).buf sl).1 else 0) X σ q m then 1 else 0))
    (fun s' => WJ - s'.reg (rg 101))
    (innerCost b (Layout.mk I.gates.length b L).size Tc Tm + 1)
    (by
      rintro s1 ⟨cs1, F1, cat1, out1, hle, hacc1, hsum⟩ hc
      have hwj1 : s1.reg rWJ = WJ := by rw [F1.get 114 (by norm_num) (by decide), hwj]
      simp only [Cond.eval, decide_eq_true_eq, hwj1] at hc
      have hb1 := innerBody_spec hb hPm hPc hcm hcc hSw sl j g mode X σ hg hsl1 hsl2 hj hX q
        (s1.reg (rg 101)) hq (by rw [← hWJ]; exact hc) s1 cs1 (hin.of_low (F1.low (by decide)))
        (by rw [F1.get 120 (by norm_num) (by decide), hS1])
        (by rw [F1.get 115 (by norm_num) (by decide), hbase])
        (by rw [F1.get 100 (by norm_num) (by decide), h100]) rfl
      refine Terminates.seq hb1 (fun s2 hs2 => Terminates.op' ?_)
      obtain ⟨hacc2, F2, cat2, out2, cs2⟩ := hs2
      have h101' : s2.reg (rg 101) = s1.reg (rg 101) := F2.get 101 (by norm_num) (by decide)
      have hmod : (s1.reg (rg 101) + 1) % 2 ^ w = s1.reg (rg 101) + 1 :=
        Nat.mod_eq_of_lt (by omega)
      have hnew : (Op.sem (pre ++ I.encode) w (.inc (rg 101)) s2).reg (rg 101) =
          s1.reg (rg 101) + 1 := by
        simp [Op.sem, setReg, h101', hmod]
      have hacc' : (Op.sem (pre ++ I.encode) w (.inc (rg 101)) s2).reg rAcc = s2.reg rAcc := by
        simp [Op.sem, setReg, Function.update_apply, rg_eq_iff]
      refine ⟨⟨cs_setReg cs2 (rg 101) _ (by decide) (Nat.mod_lt _ (by positivity)), ?_,
        cat2.trans cat1, out2.trans out1, ?_, ?_, ?_⟩, ?_⟩
      · exact ((F1.trans F2).mono (by decide)).setReg 101 (by decide) (by norm_num) _
      · rw [hnew]; omega
      · rw [hacc', hacc2]
        split_ifs <;> omega
      · rw [hacc', hacc2, hnew, Finset.sum_range_succ, ← add_assoc, ← hsum, cat1, Nat.cast_ite,
          (flip_cast _ hacc1).2]
        split_ifs <;> simp
      · rw [hnew]; omega)
  refine (hloop s ⟨hcs, fun _ _ _ => rfl, rfl, rfl, by rw [h101]; omega, hacc,
    by rw [h101]; simp⟩).mono ?_ ?_
  · rintro s' ⟨⟨cs', F', cat', out', hle, hacc', hsum⟩, hc⟩
    have hwj' : s'.reg rWJ = WJ := by rw [F'.get 114 (by norm_num) (by decide), hwj]
    simp only [Cond.eval, decide_eq_false_iff_not, not_lt, hwj'] at hc
    have he : s'.reg (rg 101) = WJ := le_antisymm hle hc
    rw [he] at hsum
    exact ⟨hacc', hsum, F', cat', out', cs'⟩
  · rw [h101]; simp

end case2

end CatalyticNC2.SolLevelBit

namespace CatalyticNC2.SolLevelBit

section frags3

variable {x : List Bool} {w : ℕ}

theorem seq_sl' {P Q : Prog NR} (hP : SL P) {B₁ : ℕ} (hsz : sz P ≤ B₁) {s : St NR}
    {F : St NR → Prop} {B₂ : ℕ} (h : Terminates x w Q (ev x w P s) F B₂) :
    Terminates x w (.seq P Q) s F (B₁ + B₂) :=
  Terminates.seq (SL.term hP s (Q := fun s1 => s1 = ev x w P s) rfl hsz)
    (fun s1 hs1 => by subst hs1; exact h)

/-- `rWJ := (2 ^ b) ^ nJ` for `nJ` in register 109. -/
def wjP : Prog NR :=
  .seq (mulP (rg 109) (rg 1) rT2 rT) (.seq (.seq (.op (.clr rWJ)) (.op (.inc rWJ)))
    (shlBy rWJ rT2 rT))

theorem wjP_spec (b nJ : ℕ) (s : St NR) (hok : RegOK w s) (h109 : s.reg (rg 109) = nJ)
    (h1 : s.reg (rg 1) = b) (hv : nJ * b < w) :
    Terminates x w wjP s
      (fun s' => s'.reg rWJ = (2 ^ b) ^ nJ ∧ PFrame (VS [114, 117, 122]) s s' ∧ RegOK w s')
      ((3 * nJ + 5) + (2 + (3 * (nJ * b) + 4))) := by
  refine term_pg (by simp [Pure, RegOp, wjP, mulP, shlBy, VS, rg_val']) ?_ hok
  have hlt : nJ * b < 2 ^ w := lt_trans hv Nat.lt_two_pow_self
  have h1w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have m1 := term_pure (S := VS [122, 117]) (by simp [Pure, RegOp, mulP, VS, rg_val'])
    (mulP_spec (x := x) (w := w) (rg 109) (rg 1) rT2 rT (by decide) (by decide) (by decide) s
      (by rw [h109, h1]; exact hlt))
  unfold wjP
  refine Terminates.seq (m1.mono (fun _ h => h) (by rw [h109])) (fun s1 hs1 => ?_)
  obtain ⟨hz, f1⟩ := hs1
  rw [h109, h1] at hz
  have hSL : SL (.seq (.op (.clr rWJ)) (.op (.inc rWJ)) : Prog NR) := by simp [SL]
  refine seq_sl' hSL (by simp [sz]) ?_
  have a1 : (ev x w (.seq (.op (.clr rWJ)) (.op (.inc rWJ))) s1).reg rWJ = 1 := by
    simp [ev, Op.sem, setReg, Nat.mod_eq_of_lt h1w]
  have a2 : (ev x w (.seq (.op (.clr rWJ)) (.op (.inc rWJ))) s1).reg rT2 = nJ * b := by
    simp [ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, hz]
  generalize ev x w (.seq (.op (.clr rWJ)) (.op (.inc rWJ))) s1 = s2 at *
  have hpw : 1 * 2 ^ (nJ * b) < 2 ^ w := by
    rw [one_mul]; exact Nat.pow_lt_pow_right (by norm_num) hv
  refine (shlBy_spec (x := x) (w := w) rWJ rT2 rT (by decide) s2
    (by rw [a1, a2]; exact hpw)).mono (fun s3 h3 => ?_) (by rw [a2])
  rw [h3, a1, a2, one_mul, ← pow_mul, mul_comm]

/-! ### Setting up the constants of the loops -/

def shl7 (r : Reg) : Prog NR :=
  .seq (.op (.shl r)) (.seq (.op (.shl r)) (.seq (.op (.shl r)) (.seq (.op (.shl r))
    (.seq (.op (.shl r)) (.seq (.op (.shl r)) (.op (.shl r)))))))

def setupA : Prog NR :=
  .seq (.op (.clr rN)) (.seq (.op (.inc rN)) (.seq (.op (.mov rS1 (rg 1))) (.seq (shl7 rS1)
    (.seq (.op (.clr rAcc)) (.op (.clr (rg 100)))))))

def setupB0 : Prog NR := .seq (.op (.dec rN)) (.seq (.op (.mov rT2 (rg 4))) (.op (.dec rT2)))

def setup1 : Prog NR := .seq setupA (.seq (shlBy rN (rg 5) rT) setupB0)

theorem setup1_spec (b sl j : ℕ) (s : St NR) (hok : RegOK w s) (h1 : s.reg (rg 1) = b)
    (h4 : s.reg (rg 4) = sl) (h5 : s.reg (rg 5) = j + 2) (hbw : 128 * b < 2 ^ w)
    (hjw : 2 ^ (j + 2) < 2 ^ w) :
    Terminates x w setup1 s
      (fun s' => (s'.reg rN = 2 ^ (j + 2) - 1 ∧ s'.reg rS1 = 128 * b ∧ s'.reg rAcc = 0 ∧
          s'.reg (rg 100) = 0 ∧ s'.reg rT2 = sl - 1) ∧
        PFrame (VS [100, 112, 113, 117, 120, 122]) s s' ∧ RegOK w s')
      (12 + ((3 * (j + 2) + 4) + 3)) := by
  refine term_pg (by
    simp [Pure, RegOp, setup1, setupA, setupB0, shl7, shlBy, VS, rg_val']) ?_ hok
  have h1w : 1 < 2 ^ w := lt_of_le_of_lt (Nat.one_lt_two_pow (by omega)).le hjw
  have hSLA : SL setupA := by simp [SL, setupA, shl7]
  unfold setup1
  refine seq_sl' hSLA (by simp [sz, setupA, shl7]) ?_
  have a1 : (ev x w setupA s).reg rN = 1 := by
    simp [setupA, shl7, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff,
      Nat.mod_eq_of_lt h1w]
  have a2 : (ev x w setupA s).reg rS1 = 128 * b := by
    simp (disch := omega) [setupA, shl7, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff,
      Nat.mod_eq_of_lt, h1] <;> omega
  have a3 : (ev x w setupA s).reg rAcc = 0 := by
    simp [setupA, shl7, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff]
  have a4 : (ev x w setupA s).reg (rg 100) = 0 := by
    simp [setupA, shl7, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff]
  have a5 : (ev x w setupA s).reg (rg 5) = j + 2 := by
    simp [setupA, shl7, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, h5]
  have a6 : (ev x w setupA s).reg (rg 4) = sl := by
    simp [setupA, shl7, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, h4]
  generalize ev x w setupA s = s1 at *
  have m1 := term_pure (S := VS [113, 117]) (by simp [Pure, RegOp, shlBy, VS, rg_val'])
    (shlBy_spec (x := x) (w := w) rN (rg 5) rT (by decide) s1
      (by rw [a1, a5, one_mul]; exact hjw))
  refine Terminates.seq (m1.mono (fun _ h => h) (by rw [a5])) (fun s2 hs2 => ?_)
  obtain ⟨hn2, f2⟩ := hs2
  rw [a1, a5, one_mul] at hn2
  have b2 : s2.reg rS1 = 128 * b := by rw [f2.1 _ (by decide), a2]
  have b3 : s2.reg rAcc = 0 := by rw [f2.1 _ (by decide), a3]
  have b4 : s2.reg (rg 100) = 0 := by rw [f2.1 _ (by decide), a4]
  have b6 : s2.reg (rg 4) = sl := by rw [f2.1 _ (by decide), a6]
  refine SL.term (by simp [SL, setupB0]) s2 ?_ (by simp [sz, setupB0])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [setupB0, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, hn2]
  · simp [setupB0, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, b2]
  · simp [setupB0, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, b3]
  · simp [setupB0, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, b4]
  · simp [setupB0, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, b6]

def setupB : Prog NR :=
  .seq (.op (.add rBase (rg 5))) (.seq (.op (.dec rBase)) (.op (.dec rBase)))

def setupC : Prog NR :=
  .seq (.op (.add rAd (rg 64))) (.seq (.op (.mov rS2 (rg 1))) (.seq (.op (.add rS2 (rg 1)))
    (.seq (.op (.inc rS2)) (shl7 rS2))))

def setupD : Prog NR := .seq (.op (.mov rT2 (rg 2))) (.op (.inc rT2))

def setupE : Prog NR := .op (.add rBase rAd)

def setup2 : Prog NR :=
  .seq (mulP (rg 1) rT2 rBase rT) (.seq setupB (.seq (mulP rG rBase rAd rT) (.seq setupC
    (.seq (shlBy rAd rS2 rT) (.seq setupD (.seq (mulP rG rT2 rBase rT) setupE))))))

theorem keepO {l : List ℕ} {s0 s s' : St NR}
    (h : ∀ q : Reg, VS [1, 2, 4, 5, 64, 110] q → s.reg q = s0.reg q) (f : PFrame (VS l) s s')
    (hl : ∀ y ∈ l, y ∉ [1, 2, 4, 5, 64, 110]) :
    ∀ q : Reg, VS [1, 2, 4, 5, 64, 110] q → s'.reg q = s0.reg q :=
  fun q hq => by rw [f.1 q (fun h' => hl _ h' hq), h q hq]

theorem setup2_spec (G b L sl j g : ℕ) (hsl1 : 1 ≤ sl) (hsl2 : sl ≤ L) (hj : j + 1 ≤ b)
    (hg : g < G) (s : St NR) (hok : RegOK w s) (h1 : s.reg (rg 1) = b) (h2 : s.reg (rg 2) = L)
    (h5 : s.reg (rg 5) = j + 2) (h64 : s.reg (rg 64) = g) (hG : s.reg rG = G)
    (hT2 : s.reg rT2 = sl - 1) (hSw : (Layout.mk G b L).size < 2 ^ w)
    (hbw : 256 * b + 128 < 2 ^ w) :
    Terminates x w setup2 s
      (fun s' => s'.reg rBase = baseOf G b L sl j g ∧
        PFrame (VS [115, 116, 117, 121, 122]) s s' ∧ RegOK w s')
      ((3 * b + 5) + (3 + ((3 * G + 5) + (11 + ((3 * (256 * b + 128) + 4) +
        (2 + ((3 * G + 5) + 1))))))) := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := base_facts G b L sl j g hsl1 hsl2 hj hg
  refine term_pg (by
    simp [Pure, RegOp, setup2, setupB, setupC, setupD, setupE, shl7, shlBy, mulP, VS,
      rg_val']) ?_ hok
  unfold setup2
  have hG1 : 1 ≤ G := by omega
  have hbsl : b * (sl - 1) ≤ G * (b * (sl - 1) + j) :=
    le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ hG1)
  -- b * (sl - 1)
  have m2 := term_pure (S := VS [115, 117]) (by simp [Pure, RegOp, mulP, VS, rg_val'])
    (mulP_spec (x := x) (w := w) (rg 1) rT2 rBase rT (by decide) (by decide) (by decide) s
      (by rw [h1, hT2]; omega))
  refine Terminates.seq (m2.mono (fun _ h => h) (by rw [h1])) (fun s1 hs1 => ?_)
  obtain ⟨hz1, f1⟩ := hs1
  rw [h1, hT2] at hz1
  have O1 := keepO (s0 := s) (fun _ _ => rfl) f1 (by decide)
  -- + j
  have hSLB : SL setupB := by simp [SL, setupB]
  refine seq_sl' hSLB (by simp [sz, setupB]) ?_
  have fB : PFrame (VS [115]) s1 (ev x w setupB s1) :=
    ev_pframe hSLB (by simp [Pure, RegOp, setupB, VS, rg_val']) s1
  have b1 : (ev x w setupB s1).reg rBase = b * (sl - 1) + j := by
    simp (disch := omega) [setupB, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff, hz1,
      O1 (rg 5) (by decide), h5, Nat.mod_eq_of_lt] <;> omega
  have O2 := keepO O1 fB (by decide)
  generalize ev x w setupB s1 = s2 at *
  -- * G
  have m3 := term_pure (S := VS [116, 117]) (by simp [Pure, RegOp, mulP, VS, rg_val'])
    (mulP_spec (x := x) (w := w) rG rBase rAd rT (by decide) (by decide) (by decide) s2
      (by rw [O2 rG (by decide), hG, b1]; omega))
  refine Terminates.seq (m3.mono (fun _ h => h) (by rw [O2 rG (by decide), hG])) (fun s3 hs3 => ?_)
  obtain ⟨hz3, f3⟩ := hs3
  rw [O2 rG (by decide), hG, b1] at hz3
  have O3 := keepO O2 f3 (by decide)
  -- + g, and the shift amount
  have hSLC : SL setupC := by simp [SL, setupC, shl7]
  refine seq_sl' hSLC (by simp [sz, setupC, shl7]) ?_
  have fC : PFrame (VS [116, 121]) s3 (ev x w setupC s3) :=
    ev_pframe hSLC (by simp [Pure, RegOp, setupC, shl7, VS, rg_val']) s3
  have c1 : (ev x w setupC s3).reg rAd = G * (b * (sl - 1) + j) + g := by
    simp (disch := omega) [setupC, shl7, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff,
      hz3, O3 (rg 64) (by decide), h64, Nat.mod_eq_of_lt]
  have c2 : (ev x w setupC s3).reg rS2 = 256 * b + 128 := by
    simp (disch := omega) [setupC, shl7, ev, Op.sem, setReg, Function.update_apply, rg_eq_iff,
      O3 (rg 1) (by decide), h1, Nat.mod_eq_of_lt] <;> omega
  have O4 := keepO O3 fC (by decide)
  generalize ev x w setupC s3 = s4 at *
  -- * block
  have m4 := term_pure (S := VS [116, 117]) (by simp [Pure, RegOp, shlBy, VS, rg_val'])
    (shlBy_spec (x := x) (w := w) rAd rS2 rT (by decide) s4 (by rw [c1, c2]; omega))
  refine Terminates.seq (m4.mono (fun _ h => h) (by rw [c2])) (fun s5 hs5 => ?_)
  obtain ⟨hz5, f5⟩ := hs5
  rw [c1, c2] at hz5
  have O5 := keepO O4 f5 (by decide)
  -- L + 1
  have hSLD : SL setupD := by simp [SL, setupD]
  refine seq_sl' hSLD (by simp [sz, setupD]) ?_
  have fD : PFrame (VS [122]) s5 (ev x w setupD s5) :=
    ev_pframe hSLD (by simp [Pure, RegOp, setupD, VS, rg_val']) s5
  have d1 : (ev x w setupD s5).reg rT2 = L + 1 := by
    simp (disch := omega) [setupD, ev, Op.sem, setReg, O5 (rg 2) (by decide), h2,
      Nat.mod_eq_of_lt]
  have d2 : (ev x w setupD s5).reg rAd = _ := (fD.1 _ (by decide)).trans hz5
  have O6 := keepO O5 fD (by decide)
  generalize ev x w setupD s5 = s6 at *
  -- (L + 1) * G
  have m5 := term_pure (S := VS [115, 117]) (by simp [Pure, RegOp, mulP, VS, rg_val'])
    (mulP_spec (x := x) (w := w) rG rT2 rBase rT (by decide) (by decide) (by decide) s6
      (by rw [O6 rG (by decide), hG, d1]; omega))
  refine Terminates.seq (m5.mono (fun _ h => h) (by rw [O6 rG (by decide), hG])) (fun s7 hs7 => ?_)
  obtain ⟨hz7, f7⟩ := hs7
  rw [O6 rG (by decide), hG, d1] at hz7
  have e2 : s7.reg rAd = _ := (f7.1 _ (by decide)).trans d2
  -- sum
  refine Terminates.op' ?_
  show (setReg s7 rBase ((s7.reg rBase + s7.reg rAd) % 2 ^ w)).reg rBase = _
  rw [setReg_reg_self, hz7, e2, Nat.mod_eq_of_lt (by omega), w4]

def setupP : Prog NR := .seq setup1 setup2

def setupW : List ℕ := [100, 112, 113, 115, 116, 117, 120, 121, 122]

def setupCost (b G j : ℕ) : ℕ :=
  (12 + ((3 * (j + 2) + 4) + 3)) + ((3 * b + 5) + (3 + ((3 * G + 5) + (11 +
    ((3 * (256 * b + 128) + 4) + (2 + ((3 * G + 5) + 1)))))))

theorem setupP_spec (G b L sl j g : ℕ) (hsl1 : 1 ≤ sl) (hsl2 : sl ≤ L) (hj : j + 1 ≤ b)
    (hg : g < G) (s : St NR) (hok : RegOK w s) (h1 : s.reg (rg 1) = b) (h2 : s.reg (rg 2) = L)
    (h4 : s.reg (rg 4) = sl) (h5 : s.reg (rg 5) = j + 2) (h64 : s.reg (rg 64) = g)
    (hG : s.reg rG = G) (hSw : (Layout.mk G b L).size < 2 ^ w)
    (hbw : 256 * b + 128 < 2 ^ w) (hjw : 2 ^ (j + 2) < 2 ^ w) :
    Terminates x w setupP s
      (fun s' => (s'.reg rN = 2 ^ (j + 2) - 1 ∧ s'.reg rS1 = 128 * b ∧
          s'.reg rBase = baseOf G b L sl j g ∧ s'.reg rAcc = 0 ∧ s'.reg (rg 100) = 0) ∧
        PFrame (VS setupW) s s' ∧ RegOK w s')
      (setupCost b G j) := by
  refine term_pg (by
    simp [Pure, RegOp, setupP, setup1, setup2, setupA, setupB0, setupB, setupC, setupD, setupE,
      shl7, shlBy, mulP, VS, setupW, rg_val']) ?_ hok
  unfold setupP setupCost
  refine Terminates.seq (setup1_spec b sl j s hok h1 h4 h5 (by omega) hjw) (fun s1 hs1 => ?_)
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, f1, ok1⟩ := hs1
  refine (setup2_spec G b L sl j g hsl1 hsl2 hj hg s1 ok1 (by rw [f1.1 _ (by decide), h1])
    (by rw [f1.1 _ (by decide), h2]) (by rw [f1.1 _ (by decide), h5])
    (by rw [f1.1 _ (by decide), h64]) (by rw [f1.1 _ (by decide), hG]) a5 hSw hbw).mono
    (fun s2 hs2 => ?_) le_rfl
  obtain ⟨hbase, f2, -⟩ := hs2
  exact ⟨by rw [f2.1 _ (by decide), a1], by rw [f2.1 _ (by decide), a2], hbase,
    by rw [f2.1 _ (by decide), a3], by rw [f2.1 _ (by decide), a4]⟩

end frags3

end CatalyticNC2.SolLevelBit

namespace CatalyticNC2.SolLevelBit

section loops

variable {pre : List Bool} {I : Instance} {b L w : ℕ}

/-! ### The sum over the pivots -/

/-- Process one pivot. -/
def outerBody (Pm Pc : Prog NR) : Prog NR :=
  .seq (.op (.clr (rg 101))) (.seq Pc (.seq wjP (innerLoop Pm Pc)))

def outerW : List ℕ :=
  [96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 112, 114, 116, 117, 118, 119, 122]

def outerCost (b S Tc Tm : ℕ) : ℕ :=
  1 + (Tc + (((3 * 130 + 5) + (2 + (3 * (130 * b) + 4))) +
    (2 ^ (130 * b) + 1) * (innerCost b S Tc Tm + 1 + 1)))

open Classical in
theorem outerBody_spec {Pm Pc : Prog NR} {cm cc Tm Tc : ℕ} (hb : 1 ≤ b)
    (hPm : MatOK pre I b L w Pm cm Tm) (hPc : ScanOK pre I b L w Pc cc Tc)
    (hcm : cm * (logBudget (pre ++ I.encode).length + b + L * Nat.log 2 (b + 2)) ≤ w)
    (hcc : cc * (logBudget (pre ++ I.encode).length + b + L * Nat.log 2 (b + 2)) ≤ w)
    (hSw : (Layout.mk I.gates.length b L).size < 2 ^ w) (hJw : 130 * b < w)
    (sl j g : ℕ) (mode : Bool) (X : Finset (Fin (2 ^ (b + 1) - 1)))
    (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b))
    (hg : g < I.gates.length) (hsl1 : 1 ≤ sl) (hsl2 : sl ≤ L) (hj : j + 2 ≤ b + 1)
    (hX : InLevel (j + 2) X)
    (q : ℕ) (hq : q < X.card)
    (s : St NR) (hcs : CoreState pre I b L w 0 s) (hin : Inp b sl (j + 2) g mode X σ s)
    (hS1 : s.reg rS1 = 128 * b) (hbase : s.reg rBase = baseOf I.gates.length b L sl j g)
    (h100 : s.reg (rg 100) = q) (hacc : s.reg rAcc < 2) :
    Terminates (pre ++ I.encode) w (outerBody Pm Pc) s
      (fun s' => s'.reg rAcc < 2 ∧
        ((s'.reg rAcc : ℕ) : ZMod 2) = ((s.reg rAcc : ℕ) : ZMod 2) +
          ∑ m ∈ Finset.range ((2 ^ b) ^ (Jq b X j q).card),
            (if BitP I b L s.cat sl j g (if mode then ((memOf (Layout.mk I.gates.length b L) s.cat).buf sl).1 else 0) X σ q m then 1 else 0) ∧
        FR outerW s s' ∧ s'.cat = s.cat ∧ s'.out = s.out ∧ CoreState pre I b L w 0 s')
      (outerCost b (Layout.mk I.gates.length b L).size Tc Tm) := by
  have hJ := Jq_card b j X hX q
  have hnJb : (Jq b X j q).card * b ≤ 130 * b := Nat.mul_le_mul_right _ hJ
  have hWJle : (2 ^ b) ^ (Jq b X j q).card ≤ 2 ^ (130 * b) := by
    rw [← pow_mul, mul_comm]; exact Nat.pow_le_pow_right (by norm_num) hnJb
  have hWJw : (2 ^ b) ^ (Jq b X j q).card < 2 ^ w :=
    lt_of_le_of_lt hWJle (Nat.pow_lt_pow_right (by norm_num) hJw)
  unfold outerBody outerCost
  -- clear the code
  refine Terminates.seq (Terminates.op' (o := .clr (rg 101))
    (Q := fun s1 => s1 = setReg s (rg 101) 0) rfl) (fun s1 hs1 => ?_)
  subst hs1
  have cs1 : CoreState pre I b L w 0 (setReg s (rg 101) 0) :=
    cs_setReg hcs _ _ (by decide) (by positivity)
  have F1 : FR [101] s (setReg s (rg 101) 0) :=
    (show FR [101] s s from fun _ _ _ => rfl).setReg 101 (by decide) (by norm_num) 0
  have hin1 := hin.of_low (F1.low (by decide))
  -- number of junction cuts
  refine Terminates.seq (hPc j q X σ hX hq _ (cs_strengthen cs1 hcc) hin1.2.1 hin1.2.2.2.1
    hin1.2.2.2.2.1 (by rw [F1.get 100 (by norm_num) (by decide), h100])) (fun s2 hs2 => ?_)
  obtain ⟨-, -, -, c109, -, fr2, cat2, out2, cs2'⟩ := hs2
  have cs2 := cs_weaken cs2'
  have F2 : FR [102, 103, 104, 105, 106, 107, 108, 109] (setReg s (rg 101) 0) s2 :=
    fun r hr hn => fr2 r hr (by simp [VS] at hn; omega)
  -- number of codes
  refine Terminates.seq ((wjP_spec b _ s2 cs2.1 c109 cs2.2.2.1 (lt_of_le_of_lt hnJb hJw)).mono
    (fun _ h => h) (by omega : _ ≤ (3 * 130 + 5) + (2 + (3 * (130 * b) + 4)))) (fun s3 hs3 => ?_)
  obtain ⟨hwj, f3, ok3⟩ := hs3
  have cs3 := cs_pf cs2 f3 ok3 (vs_low _ (by decide))
  have F3 : FR (([101] ++ [102, 103, 104, 105, 106, 107, 108, 109]) ++ [114, 117, 122]) s s3 :=
    (F1.trans F2).trans (FR.of_pf f3)
  have cat3 : s3.cat = s.cat := by rw [f3.2.1, cat2]; rfl
  have out3 : s3.out = s.out := by rw [f3.2.2.1, out2]; rfl
  have h101 : s3.reg (rg 101) = 0 := by
    rw [f3.1 _ (by decide), F2.get 101 (by norm_num) (by decide)]; simp
  -- the codes
  have hl := innerLoop_spec hb hPm hPc hcm hcc hSw sl j g mode X σ hg hsl1 hsl2 hj hX q hq _ rfl
    hWJw s3 cs3 (hin.of_low (F3.low (by decide)))
    (by rw [F3.get 120 (by norm_num) (by decide), hS1])
    (by rw [F3.get 115 (by norm_num) (by decide), hbase])
    (by rw [F3.get 100 (by norm_num) (by decide), h100]) h101 hwj
    (by rw [F3.get 112 (by norm_num) (by decide)]; exact hacc)
  refine hl.mono (fun s4 hs4 => ?_) (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨hacc4, hsum4, F4, cat4, out4, cs4⟩ := hs4
  rw [cat3, F3.get 112 (by norm_num) (by decide)] at hsum4
  exact ⟨hacc4, hsum4, (F3.trans F4).mono (by decide), cat4.trans cat3, out4.trans out3, cs4⟩

def outerLoop (Pm Pc : Prog NR) : Prog NR :=
  .loop (.lt (rg 100) rN) (.seq (outerBody Pm Pc) (.op (.inc (rg 100))))

def allW : List ℕ :=
  [96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 112, 114, 116, 117, 118, 119,
    122]

open Classical in
theorem outerLoop_spec {Pm Pc : Prog NR} {cm cc Tm Tc : ℕ} (hb : 1 ≤ b)
    (hPm : MatOK pre I b L w Pm cm Tm) (hPc : ScanOK pre I b L w Pc cc Tc)
    (hcm : cm * (logBudget (pre ++ I.encode).length + b + L * Nat.log 2 (b + 2)) ≤ w)
    (hcc : cc * (logBudget (pre ++ I.encode).length + b + L * Nat.log 2 (b + 2)) ≤ w)
    (hSw : (Layout.mk I.gates.length b L).size < 2 ^ w) (hJw : 130 * b < w)
    (sl j g : ℕ) (mode : Bool) (X : Finset (Fin (2 ^ (b + 1) - 1)))
    (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b))
    (hg : g < I.gates.length) (hsl1 : 1 ≤ sl) (hsl2 : sl ≤ L) (hj : j + 2 ≤ b + 1)
    (hX : InLevel (j + 2) X)
    (s : St NR) (hcs : CoreState pre I b L w 0 s) (hin : Inp b sl (j + 2) g mode X σ s)
    (hS1 : s.reg rS1 = 128 * b) (hbase : s.reg rBase = baseOf I.gates.length b L sl j g)
    (hN : s.reg rN = X.card) (hNw : X.card < 2 ^ w)
    (h100 : s.reg (rg 100) = 0) (hacc : s.reg rAcc = 0) :
    Terminates (pre ++ I.encode) w (outerLoop Pm Pc) s
      (fun s' => s'.reg rAcc < 2 ∧
        ((s'.reg rAcc : ℕ) : ZMod 2) =
          ∑ q ∈ Finset.range X.card, ∑ m ∈ Finset.range ((2 ^ b) ^ (Jq b X j q).card),
            (if BitP I b L s.cat sl j g (if mode then ((memOf (Layout.mk I.gates.length b L) s.cat).buf sl).1 else 0) X σ q m then 1 else 0) ∧
        FR allW s s' ∧ s'.cat = s.cat ∧ s'.out = s.out ∧ CoreState pre I b L w 0 s')
      ((X.card + 1) * (outerCost b (Layout.mk I.gates.length b L).size Tc Tm + 1 + 1)) := by
  have hloop := Terminates.loop (x := pre ++ I.encode) (w := w) (c := .lt (rg 100) rN)
    (p := .seq (outerBody Pm Pc) (.op (.inc (rg 100))))
    (fun s' => CoreState pre I b L w 0 s' ∧ FR allW s s' ∧ s'.cat = s.cat ∧ s'.out = s.out ∧
      s'.reg (rg 100) ≤ X.card ∧ s'.reg rAcc < 2 ∧
      ((s'.reg rAcc : ℕ) : ZMod 2) =
        ∑ q ∈ Finset.range (s'.reg (rg 100)), ∑ m ∈ Finset.range ((2 ^ b) ^ (Jq b X j q).card),
          (if BitP I b L s.cat sl j g (if mode then ((memOf (Layout.mk I.gates.length b L) s.cat).buf sl).1 else 0) X σ q m then 1 else 0))
    (fun s' => X.card - s'.reg (rg 100))
    (outerCost b (Layout.mk I.gates.length b L).size Tc Tm + 1)
    (by
      rintro s1 ⟨cs1, F1, cat1, out1, hle, hacc1, hsum⟩ hc
      have hN1 : s1.reg rN = X.card := by rw [F1.get 113 (by norm_num) (by decide), hN]
      simp only [Cond.eval, decide_eq_true_eq, hN1] at hc
      have hb1 := outerBody_spec hb hPm hPc hcm hcc hSw hJw sl j g mode X σ hg hsl1 hsl2 hj hX
        (s1.reg (rg 100)) hc s1 cs1 (hin.of_low (F1.low (by decide)))
        (by rw [F1.get 120 (by norm_num) (by decide), hS1])
        (by rw [F1.get 115 (by norm_num) (by decide), hbase]) rfl hacc1
      refine Terminates.seq hb1 (fun s2 hs2 => Terminates.op' ?_)
      obtain ⟨hacc2, hsum2, F2, cat2, out2, cs2⟩ := hs2
      have h100' : s2.reg (rg 100) = s1.reg (rg 100) := F2.get 100 (by norm_num) (by decide)
      have hmod : (s1.reg (rg 100) + 1) % 2 ^ w = s1.reg (rg 100) + 1 :=
        Nat.mod_eq_of_lt (by omega)
      have hnew : (Op.sem (pre ++ I.encode) w (.inc (rg 100)) s2).reg (rg 100) =
          s1.reg (rg 100) + 1 := by
        simp [Op.sem, setReg, h100', hmod]
      have hacc' : (Op.sem (pre ++ I.encode) w (.inc (rg 100)) s2).reg rAcc = s2.reg rAcc := by
        simp [Op.sem, setReg, Function.update_apply, rg_eq_iff]
      refine ⟨⟨cs_setReg cs2 (rg 100) _ (by decide) (Nat.mod_lt _ (by positivity)), ?_,
        cat2.trans cat1, out2.trans out1, ?_, ?_, ?_⟩, ?_⟩
      · exact ((F1.trans F2).mono (by decide)).setReg 100 (by decide) (by norm_num) _
      · rw [hnew]; omega
      · rw [hacc']; exact hacc2
      · rw [hacc', hsum2, hsum, hnew, Finset.sum_range_succ, cat1]
      · rw [hnew]; omega)
  refine (hloop s ⟨hcs, fun _ _ _ => rfl, rfl, rfl, by rw [h100]; omega, by rw [hacc]; omega,
    by rw [h100, hacc]; simp⟩).mono ?_ ?_
  · rintro s' ⟨⟨cs', F', cat', out', hle, hacc', hsum⟩, hc⟩
    have hN' : s'.reg rN = X.card := by rw [F'.get 113 (by norm_num) (by decide), hN]
    simp only [Cond.eval, decide_eq_false_iff_not, not_lt, hN'] at hc
    have he : s'.reg (rg 100) = X.card := le_antisymm hle hc
    rw [he] at hsum
    exact ⟨hacc', hsum, F', cat', out', cs'⟩
  · rw [h100]; simp

/-! ### Levels above 1 -/

def case2 (Pm Pc : Prog NR) : Prog NR :=
  .seq setupP (.seq (outerLoop Pm Pc) (.op (.mov (rg 68) rAcc)))

def case2Cost (b G S Tc Tm : ℕ) : ℕ :=
  setupCost b G b + ((2 ^ (b + 1) + 1) * (outerCost b S Tc Tm + 1 + 1) + 1)

theorem bit_of_cast (a : ℕ) (ha : a < 2) (z : ZMod 2) (h : ((a : ℕ) : ZMod 2) = z) :
    (if z = 1 then 1 else 0) = a := by
  subst h
  interval_cases a <;> decide

theorem case2_spec {Pm Pc : Prog NR} {cm cc Tm Tc : ℕ} (hb : 1 ≤ b)
    (hPm : MatOK pre I b L w Pm cm Tm) (hPc : ScanOK pre I b L w Pc cc Tc)
    (hcm : cm * (logBudget (pre ++ I.encode).length + b + L * Nat.log 2 (b + 2)) ≤ w)
    (hcc : cc * (logBudget (pre ++ I.encode).length + b + L * Nat.log 2 (b + 2)) ≤ w)
    (hSw : (Layout.mk I.gates.length b L).size < 2 ^ w) (hJw : 130 * b < w) (hbw : 256 * b + 128 < 2 ^ w)
    (sl j g : ℕ) (mode : Bool) (X : Finset (Fin (2 ^ (b + 1) - 1)))
    (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b))
    (hg : g < I.gates.length) (hsl1 : 1 ≤ sl) (hsl2 : sl ≤ L) (hj : j + 2 ≤ b + 1)
    (hX : InLevel (j + 2) X)
    (s : St NR) (hcs : CoreState pre I b L w 0 s) (hin : Inp b sl (j + 2) g mode X σ s)
    (hG : s.reg rG = I.gates.length) :
    Terminates (pre ++ I.encode) w (case2 Pm Pc) s
      (fun s' =>
        s'.reg (rg 68) = (if levelOp (wordMatrix I.gates I.input b g) (ordAlg b) (j + 2)
            (((memOf (Layout.mk I.gates.length b L) s.cat).bank sl (j + 2 - 1)).2 ⟨g, hg⟩)
            (if mode then ((memOf (Layout.mk I.gates.length b L) s.cat).buf sl).1 else 0) X σ = 1 then 1 else 0) ∧
        (∀ r : Reg, r.val < 96 → r.val ≠ 68 → s'.reg r = s.reg r) ∧
        s'.cat = s.cat ∧ s'.out = s.out ∧ CoreState pre I b L w 0 s')
      (case2Cost b I.gates.length (Layout.mk I.gates.length b L).size Tc Tm) := by
  have hcard : X.card = 2 ^ (j + 2) - 1 := hX.1
  have hpj : 2 ^ (j + 2) ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by norm_num) hj
  have hpw : 2 ^ (b + 1) < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hp1 : 1 ≤ 2 ^ (j + 2) := Nat.one_le_two_pow
  obtain ⟨h4, h5, h64, h65, h66, h67⟩ := hin
  unfold case2 case2Cost
  refine Terminates.seq ((setupP_spec I.gates.length b L sl j g hsl1 hsl2 (by omega) hg s hcs.1
    hcs.2.2.1 hcs.2.2.2.1 h4 h5 h64 hG hSw hbw (by omega)).mono (fun _ h => h)
    (by unfold setupCost; omega)) (fun s1 hs1 => ?_)
  obtain ⟨⟨aN, aS1, aBase, aAcc, a100⟩, f1, ok1⟩ := hs1
  have cs1 := cs_pf hcs f1 ok1 (vs_low _ (by decide))
  have F1 := FR.of_pf f1
  have hin1 : Inp b sl (j + 2) g mode X σ s1 :=
    Inp.of_low ⟨h4, h5, h64, h65, h66, h67⟩ (F1.low (by decide))
  refine Terminates.seq ((outerLoop_spec hb hPm hPc hcm hcc hSw hJw sl j g mode X σ hg hsl1 hsl2
    hj hX s1 cs1 hin1 aS1 aBase (by rw [aN, hcard]) (by rw [hcard]; omega) a100 aAcc).mono
    (fun _ h => h) (Nat.mul_le_mul_right _ (by rw [hcard]; omega)))
    (fun s2 hs2 => Terminates.op' ?_)
  obtain ⟨hacc, hsum, F2, cat2, out2, cs2⟩ := hs2
  have hlev := level_two I b L hb s.cat sl j g hg (if mode then ((memOf (Layout.mk I.gates.length b L) s.cat).buf sl).1 else 0) hsl1 hsl2 hj X hX σ
  rw [f1.2.1, ← hlev] at hsum
  refine ⟨?_, ?_, cat2.trans f1.2.1, out2.trans f1.2.2.1,
    cs_setReg cs2 (rg 68) _ (by decide) (cs2.1 _)⟩
  · show (setReg s2 (rg 68) (s2.reg rAcc)).reg (rg 68) = _
    rw [setReg_reg_self]
    exact (bit_of_cast _ hacc _ hsum).symm
  · intro r hr hne
    show (setReg s2 (rg 68) (s2.reg rAcc)).reg r = s.reg r
    rw [setReg_reg_ne _ _ (fun e => hne (by rw [e]; rfl)), F2.low (by decide) r hr,
      F1.low (by decide) r hr]

/-! ### The whole program -/

def topP (Pm Pc : Prog NR) : Prog NR :=
  .seq progG (.seq (.seq (.op (.mov rT (rg 5))) (.op (.dec rT)))
    (.ite (.zero rT) (case1 Pm) (case2 Pm Pc)))

def case1Cost (b Tm : ℕ) : ℕ := (9 * b + 23) + (Tm + 1)

def topCost (n b G S Tc Tm : ℕ) : ℕ :=
  (5 * n + 12) + (2 + ((case1Cost b Tm + case2Cost b G S Tc Tm) + 1))

theorem top_spec {Pm Pc : Prog NR} {cm cc Tm Tc : ℕ} (hb : 1 ≤ b)
    (hPm : MatOK pre I b L w Pm cm Tm) (hPc : ScanOK pre I b L w Pc cc Tc)
    (hcm : cm * (logBudget (pre ++ I.encode).length + b + L * Nat.log 2 (b + 2)) ≤ w)
    (hcc : cc * (logBudget (pre ++ I.encode).length + b + L * Nat.log 2 (b + 2)) ≤ w)
    (hSw : (Layout.mk I.gates.length b L).size < 2 ^ w) (hJw : 130 * b < w) (hbw : 256 * b + 128 < 2 ^ w)
    (hnw : (pre ++ I.encode).length + 2 < 2 ^ w)
    (sl j g : ℕ) (mode : Bool) (X : Finset (Fin (2 ^ (b + 1) - 1)))
    (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b))
    (hg : g < I.gates.length) (hsl1 : 1 ≤ sl) (hsl2 : sl ≤ L) (hj1 : 1 ≤ j) (hj2 : j ≤ b + 1)
    (hX : InLevel j X)
    (s : St NR) (hcs : CoreState pre I b L w 0 s) (hin : Inp b sl j g mode X σ s) :
    Terminates (pre ++ I.encode) w (topP Pm Pc) s
      (fun s' =>
        s'.reg (rg 68) = (if levelOp (wordMatrix I.gates I.input b g) (ordAlg b) j
            (((memOf (Layout.mk I.gates.length b L) s.cat).bank sl (j - 1)).2 ⟨g, hg⟩)
            (if mode then ((memOf (Layout.mk I.gates.length b L) s.cat).buf sl).1 else 0) X σ = 1 then 1 else 0) ∧
        (∀ r : Reg, r.val < 96 → r.val ≠ 68 → s'.reg r = s.reg r) ∧
        s'.cat = s.cat ∧ s'.out = s.out ∧ CoreState pre I b L w 0 s')
      (topCost (pre ++ I.encode).length b I.gates.length (Layout.mk I.gates.length b L).size
        Tc Tm) := by
  unfold topP topCost
  refine Terminates.seq (readG_spec pre I b L s hcs hnw) (fun s1 hs1 => ?_)
  obtain ⟨hG1, fr1, cat1, out1, cs1⟩ := hs1
  have low1 : ∀ r : Reg, r.val < 96 → s1.reg r = s.reg r := fun r hr =>
    fr1 r (fun e => by rw [e] at hr; exact absurd hr (by decide))
      (fun e => by rw [e] at hr; exact absurd hr (by decide))
  have hSL : SL (.seq (.op (.mov rT (rg 5))) (.op (.dec rT)) : Prog NR) := by simp [SL]
  refine seq_sl' hSL (by simp [sz]) ?_
  have f2 : PFrame (VS [117]) s1
      (ev (pre ++ I.encode) w (.seq (.op (.mov rT (rg 5))) (.op (.dec rT))) s1) :=
    ev_pframe hSL (by simp [Pure, RegOp, VS, rg_val']) s1
  have ok2 := ev_regOK (x := pre ++ I.encode) (w := w) hSL s1 cs1.1
  have hT : (ev (pre ++ I.encode) w (.seq (.op (.mov rT (rg 5))) (.op (.dec rT))) s1).reg rT =
      j - 1 := by
    simp [ev, Op.sem, setReg, low1 (rg 5) (by decide), hin.2.1]
  have cs2 := cs_pf cs1 f2 ok2 (vs_low _ (by decide))
  have low2 : ∀ r : Reg, r.val < 96 →
      (ev (pre ++ I.encode) w (.seq (.op (.mov rT (rg 5))) (.op (.dec rT))) s1).reg r =
        s.reg r := fun r hr =>
    ((FR.of_pf f2).low (by decide) r hr).trans (low1 r hr)
  have hin2 := hin.of_low low2
  have hG2 : (ev (pre ++ I.encode) w (.seq (.op (.mov rT (rg 5))) (.op (.dec rT))) s1).reg rG =
      I.gates.length := by rw [f2.1 _ (by decide), hG1]
  have cat2 : (ev (pre ++ I.encode) w (.seq (.op (.mov rT (rg 5))) (.op (.dec rT))) s1).cat =
      s.cat := f2.2.1.trans cat1
  have out2 : (ev (pre ++ I.encode) w (.seq (.op (.mov rT (rg 5))) (.op (.dec rT))) s1).out =
      s.out := f2.2.2.1.trans out1
  generalize ev (pre ++ I.encode) w (.seq (.op (.mov rT (rg 5))) (.op (.dec rT))) s1 = s2 at *
  refine Terminates.ite (fun hc => ?_) (fun hc => ?_)
  · simp only [Cond.eval, beq_iff_eq, hT] at hc
    have hj : j = 1 := by omega
    subst hj
    refine (case1_spec hb hPm hcm (by omega) sl g mode X σ
      (((memOf (Layout.mk I.gates.length b L) s.cat).bank sl (1 - 1)).2 ⟨g, hg⟩) hg hsl1 hsl2 hX
      s2 cs2 hin2).mono (fun s3 hs3 => ?_) (by unfold case1Cost; omega)
    obtain ⟨h68, fr3, cat3, out3, cs3⟩ := hs3
    rw [cat2] at h68
    exact ⟨h68, fun r hr hne => (fr3 r hr hne).trans (low2 r hr), cat3.trans cat2,
      out3.trans out2, cs3⟩
  · simp only [Cond.eval, beq_eq_false_iff_ne, ne_eq, hT] at hc
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
    refine (case2_spec hb hPm hPc hcm hcc hSw hJw hbw sl j' g mode X σ hg hsl1 hsl2 hj2 hX
      s2 cs2 hin2 hG2).mono (fun s3 hs3 => ?_) (by omega)
    obtain ⟨h68, fr3, cat3, out3, cs3⟩ := hs3
    rw [cat2] at h68
    exact ⟨h68, fun r hr hne => (fr3 r hr hne).trans (low2 r hr), cat3.trans cat2,
      out3.trans out2, cs3⟩

end loops

end CatalyticNC2.SolLevelBit

namespace CatalyticNC2.SolLevelBit

/-! ### Widths and running time -/

theorem encode_len' (pre : List Bool) (I : Instance) :
    I.gates.length + 4 ≤ (pre ++ I.encode).length := by
  rw [List.length_append, encode_len]; omega

theorem width_facts (n b L lb lg w G : ℕ) (hlg1 : 1 ≤ lg) (hlb : n + 2 < 2 ^ lb)
    (hw : 400 * (lb + b + L * lg) ≤ w) (hG : G ≤ n) :
    n + 2 < 2 ^ w ∧ 130 * b < w ∧ 256 * b + 128 < 2 ^ w ∧ (Layout.mk G b L).size < 2 ^ w := by
  have hlb1 : 1 ≤ lb := by
    by_contra h
    have : lb = 0 := by omega
    subst this
    simp at hlb
  have hLlg : L ≤ L * lg := Nat.le_mul_of_pos_right _ hlg1
  refine ⟨?_, by omega, ?_, ?_⟩
  · exact lt_of_lt_of_le hlb (Nat.pow_le_pow_right (by norm_num) (by omega))
  · calc 256 * b + 128 < 2 ^ (256 * b + 128) := Nat.lt_two_pow_self
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [size_eq]
    have h1 : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
    have h2 : b ≤ 2 ^ b := Nat.lt_two_pow_self.le
    have h3 : G ≤ 2 ^ lb := by omega
    have hA : (L + 1) * G ≤ 2 ^ (L + lb) := by rw [pow_add]; exact Nat.mul_le_mul h1 h3
    have hB : L * b * G * 2 ^ (256 * b + 128) ≤ 2 ^ (L + b + lb + (256 * b + 128)) := by
      have e : 2 ^ (L + b + lb + (256 * b + 128)) =
          2 ^ L * 2 ^ b * 2 ^ lb * 2 ^ (256 * b + 128) := by ring
      have h0 : L ≤ 2 ^ L := by omega
      rw [e]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 h2) h3) le_rfl
    have hA' : 2 ^ (L + lb) ≤ 2 ^ (L + b + lb + (256 * b + 128)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hC : 2 ^ (L + b + lb + (256 * b + 128)) + 2 ^ (L + b + lb + (256 * b + 128)) =
        2 ^ (L + b + lb + (256 * b + 128) + 1) := by rw [pow_succ]; ring
    calc (L + 1) * G + L * b * G * 2 ^ (256 * b + 128)
        ≤ 2 ^ (L + b + lb + (256 * b + 128)) + 2 ^ (L + b + lb + (256 * b + 128)) := by omega
      _ = 2 ^ (L + b + lb + (256 * b + 128) + 1) := hC
      _ < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem time_arith (M n b G S Tc Tm : ℕ) (hM : 2000 ≤ M) (h1 : n ≤ M) (h2 : b ≤ M) (h3 : G ≤ M)
    (h4 : S ≤ M) (h5 : Tc ≤ M) (h6 : Tm ≤ M) (h7 : 2 ^ (b + 1) + 1 ≤ M)
    (h8 : 2 ^ (130 * b) + 1 ≤ M) :
    topCost n b G S Tc Tm ≤ 786 * (M * (M * M)) := by
  have hM2 : 2000 * M ≤ M * M := Nat.mul_le_mul_right M hM
  have hM3 : 2000 * (M * M) ≤ M * (M * M) := Nat.mul_le_mul_right (M * M) hM
  have hi : innerCost b S Tc Tm + 1 + 1 ≤ 783 * M := by unfold innerCost gatherCost; omega
  have hil : (2 ^ (130 * b) + 1) * (innerCost b S Tc Tm + 1 + 1) ≤ M * (783 * M) :=
    Nat.mul_le_mul h8 hi
  have e1 : M * (783 * M) = 783 * (M * M) := by ring
  have ho : outerCost b S Tc Tm + 1 + 1 ≤ 785 * (M * M) := by
    unfold outerCost
    generalize (2 ^ (130 * b) + 1) * (innerCost b S Tc Tm + 1 + 1) = Y at *
    omega
  have hol : (2 ^ (b + 1) + 1) * (outerCost b S Tc Tm + 1 + 1) ≤ M * (785 * (M * M)) :=
    Nat.mul_le_mul h7 ho
  have e2 : M * (785 * (M * M)) = 785 * (M * (M * M)) := by ring
  unfold topCost case1Cost case2Cost setupCost
  generalize (2 ^ (b + 1) + 1) * (outerCost b S Tc Tm + 1 + 1) = Y at *
  omega

theorem z_bounds (n b L kc km kl S G : ℕ) (hb : 1 ≤ b) (hn : 4 ≤ n) (hG : G ≤ n)
    (hS : S ≤ (L + 1) * n ^ kl * 2 ^ (kl * b)) :
    2000 ≤ ((L + 1) * n * 2 ^ b) ^ (kc + km + kl + 131) ∧ n ≤ ((L + 1) * n * 2 ^ b) ^ (kc + km + kl + 131) ∧ b ≤ ((L + 1) * n * 2 ^ b) ^ (kc + km + kl + 131) ∧ G ≤ ((L + 1) * n * 2 ^ b) ^ (kc + km + kl + 131) ∧ S ≤ ((L + 1) * n * 2 ^ b) ^ (kc + km + kl + 131) ∧
    ((L + 1) * n * 2 ^ b) ^ kc ≤ ((L + 1) * n * 2 ^ b) ^ (kc + km + kl + 131) ∧ ((L + 1) * n * 2 ^ b) ^ km ≤ ((L + 1) * n * 2 ^ b) ^ (kc + km + kl + 131) ∧
    2 ^ (b + 1) + 1 ≤ ((L + 1) * n * 2 ^ b) ^ (kc + km + kl + 131) ∧ 2 ^ (130 * b) + 1 ≤ ((L + 1) * n * 2 ^ b) ^ (kc + km + kl + 131) ∧ 4096 ≤ ((L + 1) * n * 2 ^ b) ^ 4 := by
  have hb2 : b < 2 ^ b := Nat.lt_two_pow_self
  have hp1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have h2b : 2 ≤ 2 ^ b := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  have hnZ : n ≤ (L + 1) * n * 2 ^ b := by
    calc n = 1 * n * 1 := by ring
      _ ≤ (L + 1) * n * 2 ^ b := Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) hp1
  have hEZ : 2 ^ b ≤ (L + 1) * n * 2 ^ b :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have hLZ : L + 1 ≤ (L + 1) * n * 2 ^ b := by
    calc L + 1 = (L + 1) * 1 * 1 := by ring
      _ ≤ (L + 1) * n * 2 ^ b := Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) hp1
  have hnE : n * 2 ^ b ≤ (L + 1) * n * 2 ^ b := by
    calc n * 2 ^ b = 1 * n * 2 ^ b := by ring
      _ ≤ (L + 1) * n * 2 ^ b :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hZ8 : 8 ≤ (L + 1) * n * 2 ^ b := by
    calc 8 = 1 * 4 * 2 := by norm_num
      _ ≤ (L + 1) * n * 2 ^ b := Nat.mul_le_mul (Nat.mul_le_mul (by omega) hn) h2b
  generalize (L + 1) * n * 2 ^ b = Z at *
  have hZ1 : 1 ≤ Z := by omega
  have hmono : ∀ a, a ≤ kc + km + kl + 131 → Z ^ a ≤ Z ^ (kc + km + kl + 131) :=
    fun a ha => Nat.pow_le_pow_right hZ1 ha
  have hZself : Z ≤ Z ^ (kc + km + kl + 131) := by simpa using hmono 1 (by omega)
  have h4096 : 4096 ≤ Z ^ 4 := by
    calc 4096 = 8 ^ 4 := by norm_num
      _ ≤ Z ^ 4 := Nat.pow_le_pow_left hZ8 4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h4096⟩
  · exact le_trans (by omega) (h4096.trans (hmono 4 (by omega)))
  · exact hnZ.trans hZself
  · exact (hb2.le.trans hEZ).trans hZself
  · exact (hG.trans hnZ).trans hZself
  · have h1 : n ^ kl * 2 ^ (kl * b) ≤ Z ^ kl := by
      have e : n ^ kl * 2 ^ (kl * b) = (n * 2 ^ b) ^ kl := by
        rw [mul_pow, ← pow_mul]; congr 2; ring
      rw [e]; exact Nat.pow_le_pow_left hnE _
    calc S ≤ (L + 1) * n ^ kl * 2 ^ (kl * b) := hS
      _ = (L + 1) * (n ^ kl * 2 ^ (kl * b)) := by ring
      _ ≤ Z * Z ^ kl := Nat.mul_le_mul hLZ h1
      _ = Z ^ (kl + 1) := by ring
      _ ≤ _ := hmono _ (by omega)
  · exact hmono _ (by omega)
  · exact hmono _ (by omega)
  · calc 2 ^ (b + 1) + 1 ≤ 4 * 2 ^ b := by rw [pow_succ]; omega
      _ ≤ Z * Z := Nat.mul_le_mul (by omega) hEZ
      _ = Z ^ 2 := by ring
      _ ≤ _ := hmono _ (by omega)
  · have h1 : 1 ≤ 2 ^ (130 * b) := Nat.one_le_two_pow
    calc 2 ^ (130 * b) + 1 ≤ 2 * 2 ^ (130 * b) := by omega
      _ = 2 * (2 ^ b) ^ 130 := by rw [← pow_mul]; congr 2; ring
      _ ≤ Z * Z ^ 130 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hEZ 130)
      _ = Z ^ 131 := by ring
      _ ≤ _ := hmono _ (by omega)

end CatalyticNC2.SolLevelBit

open CatalyticNC2.SolLevelBit in
theorem solution :
    ∃ (P : CatalyticMatching.Impl.Prog CatalyticMatching.Impl.NR) (c k : ℕ),
      ∀ (pre : List Bool) (I : Instance), I.Valid →
        ∀ (b L w : ℕ), 1 ≤ b →
          ∀ (sl j g : ℕ) (mode : Bool) (X : Finset (Fin (2 ^ (b + 1) - 1)))
            (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b)) (hg : g < I.gates.length),
            1 ≤ sl → sl ≤ L → 1 ≤ j → j ≤ b + 1 → InLevel j X →
            ∀ s : CatalyticMatching.Impl.St CatalyticMatching.Impl.NR,
              CoreState pre I b L w c s →
              s.reg (CatalyticMatching.Impl.rg 4) = sl →
              s.reg (CatalyticMatching.Impl.rg 5) = j →
              s.reg (CatalyticMatching.Impl.rg 64) = g →
              s.reg (CatalyticMatching.Impl.rg 65) = Nat.ofDigits (2 ^ (b + 1)) (endCuts X) →
              s.reg (CatalyticMatching.Impl.rg 66) =
                Nat.ofDigits (2 ^ b) ((endCuts X).map fun c =>
                  stateNum b (σ ⟨min c (2 ^ (b + 1) - 1), by omega⟩)) →
              s.reg (CatalyticMatching.Impl.rg 67) = (if mode then 1 else 0) →
              CatalyticMatching.Impl.Terminates (pre ++ I.encode) w P s
                (fun s' =>
                  s'.reg (CatalyticMatching.Impl.rg 68) =
                    (if levelOp (wordMatrix I.gates I.input b g) (ordAlg b) j
                        (((memOf (Layout.mk I.gates.length b L) s.cat).bank sl (j - 1)).2 ⟨g, hg⟩)
                        (if mode then ((memOf (Layout.mk I.gates.length b L) s.cat).buf sl).1
                          else 0) X σ = 1 then 1 else 0) ∧
                  (∀ r : CatalyticMatching.Impl.Reg, r.val < 96 → r.val ≠ 68 →
                    s'.reg r = s.reg r) ∧
                  s'.cat = s.cat ∧ s'.out = s.out ∧ CoreState pre I b L w c s')
                (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ k) := by
  obtain ⟨Pm, cm, km, hPm⟩ := matOK_ex
  obtain ⟨Pc, cc, kc, hPc⟩ := scanOK_ex
  obtain ⟨kl, hkl⟩ := layout_size_le
  refine ⟨topP Pm Pc, cm + cc + 400, 3 * (kc + km + kl + 131) + 4, ?_⟩
  intro pre I hI b L w hb sl j g mode X σ hg hsl1 hsl2 hj1 hj2 hX s hcs h4 h5 h64 h65 h66 h67
  have hlen := encode_len' pre I
  have hlg1 : 1 ≤ Nat.log 2 (b + 2) := Nat.log_pos (by norm_num) (by omega)
  have hlb : (pre ++ I.encode).length + 2 < 2 ^ logBudget (pre ++ I.encode).length :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have hwc := hcs.2.2.2.2.2.2.2.2
  have hcm : cm * (logBudget (pre ++ I.encode).length + b + L * Nat.log 2 (b + 2)) ≤ w :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hwc
  have hcc : cc * (logBudget (pre ++ I.encode).length + b + L * Nat.log 2 (b + 2)) ≤ w :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hwc
  have h400 : 400 * (logBudget (pre ++ I.encode).length + b + L * Nat.log 2 (b + 2)) ≤ w :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hwc
  obtain ⟨hnw, hJw, hbw, hSw⟩ := width_facts (pre ++ I.encode).length b L
    (logBudget (pre ++ I.encode).length) (Nat.log 2 (b + 2)) w I.gates.length hlg1 hlb h400
    (by omega)
  have hsize := hkl (Layout.mk I.gates.length b L) (pre ++ I.encode).length (by omega)
    (by show I.gates.length ≤ _; omega)
  change (Layout.mk I.gates.length b L).size ≤
    (L + 1) * (pre ++ I.encode).length ^ kl * 2 ^ (kl * b) at hsize
  have hmain := top_spec hb (hPm pre I hI b L w hb) (hPc pre I hI b L w hb) hcm hcc hSw hJw hbw
    hnw sl j g mode X σ hg hsl1 hsl2 hj1 hj2 hX s (cs_weaken hcs) ⟨h4, h5, h64, h65, h66, h67⟩
  refine hmain.mono (fun s' hs' => ⟨hs'.1, hs'.2.1, hs'.2.2.1, hs'.2.2.2.1,
    cs_strengthen hs'.2.2.2.2 hwc⟩) ?_
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10⟩ := z_bounds (pre ++ I.encode).length b L kc km
    kl (Layout.mk I.gates.length b L).size I.gates.length hb (by omega) (by omega) hsize
  refine (time_arith _ _ _ _ _ _ _ z1 z2 z3 z4 z5 z6 z7 z8 z9).trans ?_
  generalize ((L + 1) * (pre ++ I.encode).length * 2 ^ b) = Z at *
  calc 786 * (Z ^ (kc + km + kl + 131) * (Z ^ (kc + km + kl + 131) * Z ^ (kc + km + kl + 131)))
      ≤ Z ^ 4 * (Z ^ (kc + km + kl + 131) *
        (Z ^ (kc + km + kl + 131) * Z ^ (kc + km + kl + 131))) :=
        Nat.mul_le_mul_right _ (by omega)
    _ = Z ^ (3 * (kc + km + kl + 131) + 4) := by ring
