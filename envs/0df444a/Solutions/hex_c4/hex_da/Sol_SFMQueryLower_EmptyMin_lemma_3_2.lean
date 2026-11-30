-- Prove2me | solution 1 for SFMQueryLower.EmptyMin.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:21:43.475224+00:00
-- url     : https://prove2.me/submissions/fe587e20-6239-4e93-85b6-55d265fb9720

import Definitions.hex_08.hex_ec.Def_SFMQueryLower_EmptyMin_LayerSampling
import Theorems.hex_f0.hex_4d.Thm_SFMQueryLower_EmptyMin_lemma_3_1
set_option autoImplicit false
open scoped ENNReal
namespace SFMQueryLower.EmptyMin
namespace SQ
noncomputable def memoOracle {QA QB : Type} [DecidableEq QB] (out : QA → Option ℝ) (tr : QA → QB)
    (ans : QA → Fin 3 → ℝ) (hB : List (QB × Fin 3)) (S : QA) : ℝ :=
  match out S with
  | some v => v
  | none =>
    match hB.lookup (tr S) with
    | some r => ans S r
    | none => 0
def Unknown {QA QB : Type} (out : QA → Option ℝ) (tr : QA → QB) (hB : List (QB × Fin 3))
    (S : QA) : Prop :=
  out S = none ∧ tr S ∉ hB.map Prod.fst
noncomputable def simStrategy {QA QB : Type} [DecidableEq QB] (A0 : OracleStrategy QA ℝ Bool)
    (out : QA → Option ℝ) (tr : QA → QB) (ans : QA → Fin 3 → ℝ) :
    OracleStrategy QB (Fin 3) Bool :=
  fun hB => by
    classical
    exact if h : ∃ s S, issuedQuery A0 (memoOracle out tr ans hB) s = some S ∧
        Unknown out tr hB S then
      .query (tr (Classical.choose (Nat.find_spec h)))
    else .diverge
def outerData {m k : ℕ} (π : OrderedPartition m k) (i : ℕ) : Fin k → Bool → Finset (Fin m) :=
  fun j b => if i ≤ j.val then π.val j b else ∅
def groundAbove {m k : ℕ} (o : Fin k → Bool → Finset (Fin m)) (l : ℕ) : Finset (Fin m) :=
  Finset.univ \ Finset.univ.biUnion (fun j : Fin k => if l ≤ j.val then o j false ∪ o j true else ∅)
def outerStop {m k : ℕ} (o : Fin k → Bool → Finset (Fin m)) (U : Finset (Fin m)) : ℕ :=
  Finset.univ.sup (fun j : Fin k => if Disjoint U (o j true) ∧ o j false ⊆ U then 0 else j.val + 1)
def eqWeight (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => eqWeight k j * (2 * k * (j + 1)) ^ 2
noncomputable def failValue {m k : ℕ} (o : Fin k → Bool → Finset (Fin m)) (J : Fin k)
    (U : Finset (Fin m)) : ℝ :=
  let V := groundAbove o (J.val + 1)
  let T := U ∩ V
  if ¬ Disjoint T (o J true) then (((eqWeight k J.val : ℤ) * V.card * (V \ T).card : ℤ) : ℝ)
  else (((eqWeight k J.val : ℤ) * T.card : ℤ) : ℝ)
noncomputable def outF {m k : ℕ} (i : ℕ) (o : Fin k → Bool → Finset (Fin m))
    (U : Finset (Fin m)) : Option ℝ :=
  if i < outerStop o U then
    if hj : outerStop o U - 1 < k then some (failValue o ⟨outerStop o U - 1, hj⟩ U) else none
  else none
noncomputable def transportSet {m : ℕ} (V : Finset (Fin m)) (M : ℕ) (S : Finset (Fin m)) :
    Finset (Fin M) :=
  if h : V.card = M then Finset.univ.filter (fun x => ((V.orderIsoOfFin h x : V) : Fin m) ∈ S)
  else ∅
noncomputable def trF {m k : ℕ} (i M : ℕ) (o : Fin k → Bool → Finset (Fin m))
    (U : Finset (Fin m)) : Finset (Fin M) :=
  transportSet (groundAbove o i) M U
noncomputable def ansF {m k : ℕ} (i : ℕ) (o : Fin k → Bool → Finset (Fin m))
    (U : Finset (Fin m)) (r : Fin 3) : ℝ :=
  let V := groundAbove o i
  let T := U ∩ V
  if r = 0 then (((eqWeight k (i - 1) : ℤ) * V.card * (V \ T).card : ℤ) : ℝ)
  else (((eqWeight k (i - 1) : ℤ) * T.card : ℤ) : ℝ)
def layerBlock {m k : ℕ} (π : OrderedPartition m k) (i : ℕ) (b : Bool) : Finset (Fin m) :=
  if h : i - 1 < k then π.val ⟨i - 1, h⟩ b else ∅
noncomputable def pairOf {k : ℕ} (π : EqualPartition k) (i : ℕ) :
    Finset (Fin (2 * k * i)) × Finset (Fin (2 * k * i)) :=
  (transportSet (remainingGround π.val i) (2 * k * i) (layerBlock π.val i false),
   transportSet (remainingGround π.val i) (2 * k * i) (layerBlock π.val i true))
end SQ
end SFMQueryLower.EmptyMin
set_option autoImplicit false
open scoped ENNReal
namespace SFMQueryLower.EmptyMin
namespace SQ
open Finset
theorem C_block_disj {m k : ℕ} (π : OrderedPartition m k) {j j' : Fin k} {b b' : Bool}
    (h : (j, b) ≠ (j', b')) : Disjoint (π.val j b) (π.val j' b') :=
  π.prop.2.1 (j, b) (j', b') h
theorem C_remainingGround_eq {m k : ℕ} (π : OrderedPartition m k) (i : ℕ) :
    remainingGround π i = groundAbove (outerData π i) i := by
  unfold remainingGround groundAbove outerData goodBlock badBlock
  congr 2
  funext j
  by_cases h : i ≤ j.val <;> simp [h]
theorem C_not_mem_rg {m k : ℕ} (π : OrderedPartition m k) (i : ℕ) (j : Fin k) (b : Bool)
    (hj : i ≤ j.val) {x : Fin m} (hx : x ∈ π.val j b) : x ∉ remainingGround π i := by
  unfold remainingGround
  simp only [mem_sdiff, mem_univ, true_and, mem_biUnion, not_exists]
  intro hall
  apply hall j
  rw [if_pos hj]
  cases b
  · exact mem_union_left _ hx
  · exact mem_union_right _ hx
theorem C_layerBlock_sub {m k : ℕ} (π : OrderedPartition m k) (i : ℕ) (hi1 : 1 ≤ i) (b : Bool) :
    layerBlock π i b ⊆ remainingGround π i := by
  intro x hx
  unfold layerBlock at hx
  split_ifs at hx with h
  · unfold remainingGround
    simp only [mem_sdiff, mem_univ, true_and, mem_biUnion, not_exists]
    intro j hxj
    split_ifs at hxj with hij
    · have hne : ∀ b', ((⟨i - 1, h⟩ : Fin k), b) ≠ (j, b') := by
        intro b' heq
        have := congrArg (fun p => p.1.val) heq
        simp at this
        omega
      rcases mem_union.1 hxj with h1 | h1
      · exact Finset.disjoint_left.1 (C_block_disj π (hne false)) hx h1
      · exact Finset.disjoint_left.1 (C_block_disj π (hne true)) hx h1
    · simp at hxj
  · simp at hx
theorem C_card_filter_le (k i : ℕ) (hik : i ≤ k) :
    (univ.filter (fun j : Fin k => i ≤ j.val)).card = k - i := by
  have : (univ.filter (fun j : Fin k => i ≤ j.val)) =
      (Finset.Ico i k).attachFin (fun x hx => (Finset.mem_Ico.1 hx).2) := by
    ext j; simp [j.isLt]
  rw [this, Finset.card_attachFin, Nat.card_Ico]
theorem C_card_rg {k : ℕ} (π : EqualPartition k) (i : ℕ) (hik : i ≤ k) :
    (remainingGround π.val i).card = 2 * k * i := by
  set U := univ.biUnion (fun j : Fin k =>
    if i ≤ j.val then goodBlock π.val j ∪ badBlock π.val j else ∅) with hU
  have hdisj : ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (fun j : Fin k =>
      if i ≤ j.val then goodBlock π.val j ∪ badBlock π.val j else ∅) := by
    intro j _ j' _ hne
    simp only [Function.onFun]
    split_ifs
    · unfold goodBlock badBlock
      have h1 : ∀ b b' : Bool, (j, b) ≠ (j', b') := fun b b' h => hne (congrArg Prod.fst h)
      refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2 ⟨?_, ?_⟩,
        Finset.disjoint_union_right.2 ⟨?_, ?_⟩⟩ <;> exact C_block_disj _ (h1 _ _)
    all_goals simp
  have hcardU : U.card = 2 * k * (k - i) := by
    rw [hU, Finset.card_biUnion hdisj]
    have : ∀ j : Fin k, (if i ≤ j.val then goodBlock π.val j ∪ badBlock π.val j else ∅).card =
        if i ≤ j.val then 2 * k else 0 := by
      intro j
      split_ifs
      · unfold goodBlock badBlock
        rw [Finset.card_union_of_disjoint (C_block_disj _ (by simp))]
        have h1 := (π.prop j).1
        have h2 := (π.prop j).2
        unfold goodBlock badBlock at h1 h2
        rw [h1, h2]; ring
      · rfl
    rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, C_card_filter_le k i hik, smul_eq_mul]
    ring
  have : remainingGround π.val i = univ \ U := rfl
  rw [this, Finset.card_univ_sdiff, hcardU, Fintype.card_fin]
  have h2 : 2 * k * (k - i) + 2 * k * i = 2 * k ^ 2 := by
    rw [← mul_add, Nat.sub_add_cancel hik]; ring
  omega
theorem C_transport_eq {m : ℕ} (V : Finset (Fin m)) (M : ℕ) (h : V.card = M) (S : Finset (Fin m)) :
    transportSet V M S = univ.filter (fun x => ((V.orderIsoOfFin h x : V) : Fin m) ∈ S) := by
  unfold transportSet; rw [dif_pos h]
theorem C_transport_card {m : ℕ} (V : Finset (Fin m)) (M : ℕ) (h : V.card = M)
    (S : Finset (Fin m)) (hS : S ⊆ V) : (transportSet V M S).card = S.card := by
  rw [C_transport_eq V M h]
  set e := V.orderIsoOfFin h
  refine Finset.card_bij (fun x _ => ((e x : V) : Fin m)) ?_ ?_ ?_
  · intro x hx; simpa using hx
  · intro x _ y _ hxy
    exact e.injective (Subtype.ext hxy)
  · intro y hy
    refine ⟨e.symm ⟨y, hS hy⟩, ?_, ?_⟩
    · simp [hy]
    · simp
theorem C_transport_disj {m : ℕ} (V : Finset (Fin m)) (M : ℕ) (S T : Finset (Fin m))
    (hST : Disjoint S T) : Disjoint (transportSet V M S) (transportSet V M T) := by
  unfold transportSet
  split_ifs with h
  · rw [Finset.disjoint_left]
    intro x hx hy
    simp only [mem_filter, mem_univ, true_and] at hx hy
    exact Finset.disjoint_left.1 hST hx hy
  · simp
theorem pairOf_valid {k : ℕ} (π : EqualPartition k) (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    Disjoint (pairOf π i).1 (pairOf π i).2 ∧ (pairOf π i).1.card = k ∧
      (pairOf π i).2.card = k := by
  have hc := C_card_rg π i hik
  have hlt : i - 1 < k := by omega
  have hb : ∀ b, layerBlock π.val i b = π.val.val ⟨i - 1, hlt⟩ b := by
    intro b; unfold layerBlock; rw [dif_pos hlt]
  refine ⟨?_, ?_, ?_⟩
  · unfold pairOf
    apply C_transport_disj
    rw [hb, hb]
    exact C_block_disj _ (by simp)
  · unfold pairOf
    rw [C_transport_card _ _ hc _ (C_layerBlock_sub _ i hi1 false), hb]
    exact (π.prop ⟨i - 1, hlt⟩).1
  · unfold pairOf
    rw [C_transport_card _ _ hc _ (C_layerBlock_sub _ i hi1 true), hb]
    exact (π.prop ⟨i - 1, hlt⟩).2
theorem C_perm_exists {α : Type} [Fintype α] [DecidableEq α] (A B A' B' : Finset α)
    (hAB : Disjoint A B) (hAB' : Disjoint A' B') (hA : A.card = A'.card) (hB : B.card = B'.card) :
    ∃ τ : Equiv.Perm α, A.map τ.toEmbedding = A' ∧ B.map τ.toEmbedding = B' := by
  have eA : A ≃ A' := Fintype.equivOfCardEq (by simp [hA])
  have eB : B ≃ B' := Fintype.equivOfCardEq (by simp [hB])
  let f : α → α := fun x => if hx : x ∈ A then (eA ⟨x, hx⟩ : α) else
    if hx : x ∈ B then (eB ⟨x, hx⟩ : α) else x
  have fA : ∀ x (hx : x ∈ A), f x = eA ⟨x, hx⟩ := fun x hx => by simp [f, hx]
  have fB : ∀ x (hx : x ∈ B), f x = eB ⟨x, hx⟩ := fun x hx => by
    have : x ∉ A := fun h => Finset.disjoint_left.1 hAB h hx
    simp [f, hx, this]
  have hinj : Set.InjOn f ↑(A ∪ B) := by
    intro x hx y hy hxy
    simp only [coe_union, Set.mem_union, mem_coe] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [fA x hx, fA y hy] at hxy
      have := eA.injective (Subtype.ext hxy)
      simpa using this
    · rw [fA x hx, fB y hy] at hxy
      exact absurd ((eB ⟨y, hy⟩).prop) (Finset.disjoint_left.1 hAB' (hxy ▸ (eA ⟨x, hx⟩).prop))
    · rw [fB x hx, fA y hy] at hxy
      exact absurd ((eB ⟨x, hx⟩).prop) (Finset.disjoint_left.1 hAB' (hxy ▸ (eA ⟨y, hy⟩).prop))
    · rw [fB x hx, fB y hy] at hxy
      have := eB.injective (Subtype.ext hxy)
      simpa using this
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := (univ : Finset α))
    (by simp) (subset_univ _) hinj
  let τ : Equiv.Perm α := g.trans (Equiv.subtypeUnivEquiv (fun x => mem_univ x))
  have hτ : ∀ x ∈ A ∪ B, τ x = f x := fun x hx => by
    simp [τ, Equiv.subtypeUnivEquiv, hg x hx]
  refine ⟨τ, ?_, ?_⟩
  · apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
      simp only [Equiv.coe_toEmbedding]
      rw [hτ x (mem_union_left _ hx), fA x hx]; exact (eA _).prop
    · simp [hA]
  · apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
      simp only [Equiv.coe_toEmbedding]
      rw [hτ x (mem_union_right _ hx), fB x hx]; exact (eB _).prop
    · simp [hB]
noncomputable def C_ext {m M : ℕ} (V : Finset (Fin m)) (h : V.card = M) (τ : Equiv.Perm (Fin M)) :
    Equiv.Perm (Fin m) :=
  Equiv.Perm.subtypeCongr (p := fun x => x ∈ V)
    (((V.orderIsoOfFin h).toEquiv.symm.trans τ).trans (V.orderIsoOfFin h).toEquiv) (Equiv.refl _)
theorem C_ext_out {m M : ℕ} (V : Finset (Fin m)) (h : V.card = M) (τ : Equiv.Perm (Fin M))
    (x : Fin m) (hx : x ∉ V) : C_ext V h τ x = x := by
  unfold C_ext
  rw [Equiv.Perm.subtypeCongr.right_apply _ _ hx]
  rfl
theorem C_ext_e {m M : ℕ} (V : Finset (Fin m)) (h : V.card = M) (τ : Equiv.Perm (Fin M))
    (y : Fin M) : C_ext V h τ ((V.orderIsoOfFin h y : V) : Fin m) =
      ((V.orderIsoOfFin h (τ y) : V) : Fin m) := by
  unfold C_ext
  rw [Equiv.Perm.subtypeCongr.left_apply _ _ (V.orderIsoOfFin h y).prop]
  simp only [Equiv.trans_apply, Subtype.coe_eta]
  rw [show (V.orderIsoOfFin h).toEquiv.symm (V.orderIsoOfFin h y) = y from
    (V.orderIsoOfFin h).toEquiv.symm_apply_apply y]
  rfl
theorem C_ext_symm_e {m M : ℕ} (V : Finset (Fin m)) (h : V.card = M) (τ : Equiv.Perm (Fin M))
    (y : Fin M) : (C_ext V h τ).symm ((V.orderIsoOfFin h y : V) : Fin m) =
      ((V.orderIsoOfFin h (τ.symm y) : V) : Fin m) := by
  rw [Equiv.symm_apply_eq, C_ext_e]; simp
theorem C_ext_fix {m M : ℕ} (V : Finset (Fin m)) (h : V.card = M) (τ : Equiv.Perm (Fin M))
    (S : Finset (Fin m)) (hS : ∀ x ∈ S, x ∉ V) : S.map (C_ext V h τ).toEmbedding = S := by
  ext x
  rw [Finset.mem_map_equiv]
  by_cases hx : x ∈ V
  · obtain ⟨y, hy⟩ : ∃ y, ((V.orderIsoOfFin h y : V) : Fin m) = x :=
      ⟨(V.orderIsoOfFin h).symm ⟨x, hx⟩, by simp⟩
    subst hy
    rw [C_ext_symm_e]
    constructor
    · intro h1; exact absurd (V.orderIsoOfFin h (τ.symm y)).prop (hS _ h1)
    · intro h1; exact absurd (V.orderIsoOfFin h y).prop (hS _ h1)
  · have : (C_ext V h τ).symm x = x := by rw [Equiv.symm_apply_eq, C_ext_out V h τ x hx]
    rw [this]
theorem C_transport_map {m M : ℕ} (V : Finset (Fin m)) (h : V.card = M) (τ : Equiv.Perm (Fin M))
    (L : Finset (Fin m)) :
    transportSet V M (L.map (C_ext V h τ).toEmbedding) =
      (transportSet V M L).map τ.toEmbedding := by
  ext y
  rw [Finset.mem_map_equiv, C_transport_eq V M h, C_transport_eq V M h]
  simp only [mem_filter, mem_univ, true_and]
  rw [Finset.mem_map_equiv, C_ext_symm_e]
noncomputable def C_act {k : ℕ} (σ : Equiv.Perm (Fin (2 * k ^ 2))) (π : EqualPartition k) :
    EqualPartition k :=
  ⟨⟨fun j b => (π.val.val j b).map σ.toEmbedding,
    ⟨fun j b => (π.val.prop.1 j b).map,
     fun a c hac => (Finset.disjoint_map _).2 (π.val.prop.2.1 a c hac),
     fun x => by
       obtain ⟨j, b, hx⟩ := π.val.prop.2.2 (σ.symm x)
       exact ⟨j, b, Finset.mem_map_equiv.2 hx⟩⟩⟩,
   fun j => by
     have h1 := (π.prop j).1
     have h2 := (π.prop j).2
     unfold goodBlock badBlock at h1 h2 ⊢
     simp [h1, h2]⟩
theorem C_act_inj {k : ℕ} (σ : Equiv.Perm (Fin (2 * k ^ 2))) :
    Function.Injective (C_act (k := k) σ) := by
  intro π1 π2 heq
  apply Subtype.ext; apply Subtype.ext
  funext j b
  have := congrArg (fun π : EqualPartition k => π.val.val j b) heq
  exact Finset.map_injective σ.toEmbedding this
theorem C_layerBlock_act {k : ℕ} (σ : Equiv.Perm (Fin (2 * k ^ 2))) (π : EqualPartition k)
    (i : ℕ) (b : Bool) :
    layerBlock (C_act σ π).val i b = (layerBlock π.val i b).map σ.toEmbedding := by
  unfold layerBlock
  split_ifs
  · rfl
  · simp
theorem C_fiber_le {k : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k)
    (o : Fin k → Bool → Finset (Fin (2 * k ^ 2))) (X X' : LayerPair (2 * k * i) k) :
    (univ.filter (fun π : EqualPartition k => outerData π.val i = o ∧ pairOf π i = X.val)).card ≤
    (univ.filter (fun π : EqualPartition k => outerData π.val i = o ∧ pairOf π i = X'.val)).card := by
  by_cases hne : (univ.filter (fun π : EqualPartition k =>
      outerData π.val i = o ∧ pairOf π i = X.val)).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
  obtain ⟨π0, hπ0⟩ := hne
  simp only [mem_filter, mem_univ, true_and] at hπ0
  set V := groundAbove o i with hVdef
  have hV : V.card = 2 * k * i := by
    rw [hVdef, ← hπ0.1, ← C_remainingGround_eq]; exact C_card_rg π0 i hik
  obtain ⟨τ, hτ1, hτ2⟩ := C_perm_exists X.val.1 X.val.2 X'.val.1 X'.val.2 X.prop.1 X'.prop.1
    (by rw [X.prop.2.1, X'.prop.2.1]) (by rw [X.prop.2.2, X'.prop.2.2])
  set σ := C_ext V hV τ with hσ
  apply Finset.card_le_card_of_injOn (C_act σ)
  · intro π hπ
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hπ ⊢
    have hrg : remainingGround π.val i = V := by rw [C_remainingGround_eq, hπ.1]
    have hout : outerData (C_act σ π).val i = o := by
      rw [← hπ.1]
      funext j b
      unfold outerData
      split_ifs with hj
      · exact C_ext_fix V hV τ _ (fun x hx => by
          rw [← hrg]; exact C_not_mem_rg π.val i j b hj hx)
      · rfl
    have hrg' : remainingGround (C_act σ π).val i = V := by rw [C_remainingGround_eq, hout]
    refine ⟨hout, ?_⟩
    have hX := hπ.2
    unfold pairOf at hX ⊢
    rw [hrg] at hX
    rw [hrg', C_layerBlock_act, C_layerBlock_act, hσ, C_transport_map, C_transport_map]
    rw [Prod.ext_iff] at hX
    simp only at hX
    rw [hX.1, hX.2, hτ1, hτ2]
  · exact (C_act_inj σ).injOn
theorem avg_le {k : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k)
    (G : (Fin k → Bool → Finset (Fin (2 * k ^ 2))) →
      Finset (Fin (2 * k * i)) × Finset (Fin (2 * k * i)) → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ o, uniformAverage (fun X : LayerPair (2 * k * i) k => G o X.val) ≤ c) :
    uniformAverage (fun π : EqualPartition k => G (outerData π.val i) (pairOf π i)) ≤ c := by
  classical
  unfold uniformAverage
  apply ENNReal.div_le_of_le_mul
  let φ : EqualPartition k → (Fin k → Bool → Finset (Fin (2 * k ^ 2))) × LayerPair (2 * k * i) k :=
    fun π => (outerData π.val i, ⟨pairOf π i, pairOf_valid π i hi1 hik⟩)
  let N : (Fin k → Bool → Finset (Fin (2 * k ^ 2))) × LayerPair (2 * k * i) k → ℕ :=
    fun y => (univ.filter (fun π => φ π = y)).card
  have hsum : ∑ π : EqualPartition k, G (outerData π.val i) (pairOf π i) =
      ∑ y, (N y : ℝ≥0∞) * G y.1 y.2.val := by
    rw [← Finset.sum_fiberwise' univ φ (fun y => G y.1 y.2.val)]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Fintype.card (EqualPartition k) : ℝ≥0∞) = ∑ y, (N y : ℝ≥0∞) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := φ) (t := univ)
      (fun _ _ => mem_univ _)]
    push_cast; rfl
  rw [hsum, hcard, Finset.mul_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_le_sum (fun o _ => ?_)
  have hN : ∀ X : LayerPair (2 * k * i) k, N (o, X) =
      (univ.filter (fun π : EqualPartition k => outerData π.val i = o ∧ pairOf π i = X.val)).card := by
    intro X
    simp only [N]
    congr 1
    apply Finset.filter_congr
    intro π _
    rw [Prod.ext_iff]
    exact and_congr Iff.rfl Subtype.ext_iff
  by_cases hLP : IsEmpty (LayerPair (2 * k * i) k)
  · simp
  rw [not_isEmpty_iff] at hLP
  obtain ⟨X0⟩ := hLP
  have hconst : ∀ X, N (o, X) = N (o, X0) := by
    intro X
    rw [hN, hN]
    exact le_antisymm (C_fiber_le i hi1 hik o X X0) (C_fiber_le i hi1 hik o X0 X)
  simp only [hconst]
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hc := h o
  unfold uniformAverage at hc
  have hpos : (Fintype.card (LayerPair (2 * k * i) k) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.2 ⟨X0⟩).ne'
  rw [ENNReal.div_le_iff hpos (by simp)] at hc
  calc (N (o, X0) : ℝ≥0∞) * ∑ X : LayerPair (2 * k * i) k, G o X.val
      ≤ (N (o, X0) : ℝ≥0∞) * (c * Fintype.card (LayerPair (2 * k * i) k)) := by gcongr
    _ = (Fintype.card (LayerPair (2 * k * i) k) : ℝ≥0∞) * (c * N (o, X0)) := by ring
end SQ
end SFMQueryLower.EmptyMin
set_option autoImplicit false
open scoped ENNReal
namespace SFMQueryLower.EmptyMin
namespace SQ
theorem D_exec_agree {Q R O : Type} (B : OracleStrategy Q R O) (f g : Q → R) (t : ℕ)
    (h : ∀ t' < t, ∀ S, issuedQuery B f t' = some S → f S = g S) :
    execution B f t = execution B g t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih (fun t' ht' => h t' (by omega))
    have ht := h t (by omega)
    rw [execution, execution, ← ih']
    rcases hx : execution B f t with _ | (a | hist)
    · rfl
    · rfl
    · simp only
      rcases hb : B hist with S | a | _
      · simp only
        have : issuedQuery B f t = some S := by simp [issuedQuery, hx, hb]
        rw [ht S this]
      · rfl
      · rfl
theorem D_issued_agree {Q R O : Type} (B : OracleStrategy Q R O) (f g : Q → R) (t : ℕ)
    (h : ∀ t' < t, ∀ S, issuedQuery B f t' = some S → f S = g S) :
    issuedQuery B f t = issuedQuery B g t := by
  unfold issuedQuery; rw [D_exec_agree B f g t h]
theorem D_lookup {α β : Type} [DecidableEq α] (g : α → β) (h : List (α × β))
    (hh : ∀ e ∈ h, e.2 = g e.1) (u : α) (hu : u ∈ h.map Prod.fst) :
    h.lookup u = some (g u) := by
  induction h with
  | nil => simp at hu
  | cons e es ih =>
    obtain ⟨a, b⟩ := e
    by_cases hua : u = a
    · subst hua
      have := hh (u, b) (by simp)
      simp only at this
      simp [List.lookup, this]
    · have hu' : u ∈ es.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at hu
        rcases hu with hu | hu
        · exact absurd hu hua
        · exact hu
      have := ih (fun e he => hh e (by simp [he])) hu'
      have hb : (u == a) = false := by simp [hua]
      simp only [List.lookup, hb, this]
theorem D_next {QA : Type} {M k : ℕ} (A0 : OracleStrategy QA ℝ Bool) (F : QA → ℝ)
    (out : QA → Option ℝ) (tr : QA → Finset (Fin M)) (ans : QA → Fin 3 → ℝ) (X : LayerPair M k)
    (hout : ∀ S v, out S = some v → F S = v)
    (hnone : ∀ S, out S = none → layerOracle X (tr S) ≠ 2 → F S = ans S (layerOracle X (tr S)))
    (s0 : ℕ) (S0 : QA) (hS0 : issuedQuery A0 F s0 = some S0) (hS0o : out S0 = none)
    (hS0r : layerOracle X (tr S0) = 2)
    (hmin : ∀ s < s0, ∀ S, issuedQuery A0 F s = some S → out S = none →
      layerOracle X (tr S) ≠ 2)
    (hB : List (Finset (Fin M) × Fin 3))
    (hBe : ∀ e ∈ hB, e.2 = layerOracle X e.1 ∧ layerOracle X e.1 ≠ 2) :
    ∃ u', simStrategy A0 out tr ans hB = .query u' ∧
      (layerOracle X u' = 2 ∨ (u' ∉ hB.map Prod.fst ∧
        ∃ s < s0, ∃ S, issuedQuery A0 F s = some S ∧ out S = none ∧ tr S = u')) := by
  classical
  have hbad : ∃ s, ∃ S, issuedQuery A0 F s = some S ∧ out S = none ∧
      tr S ∉ hB.map Prod.fst := by
    refine ⟨s0, S0, hS0, hS0o, ?_⟩
    intro hm
    obtain ⟨e, he, he1⟩ := List.mem_map.1 hm
    exact (hBe e he).2 (he1 ▸ hS0r)
  set ss := Nat.find hbad with hss
  obtain ⟨Ss, hSs, hSso, hSsk⟩ := Nat.find_spec hbad
  have hss0 : ss ≤ s0 := Nat.find_min' hbad ⟨S0, hS0, hS0o, fun hm => by
    obtain ⟨e, he, he1⟩ := List.mem_map.1 hm
    exact (hBe e he).2 (he1 ▸ hS0r)⟩
  have hagree : ∀ s < ss, ∀ S, issuedQuery A0 F s = some S →
      F S = memoOracle out tr ans hB S := by
    intro s hs S hS
    rcases ho : out S with _ | v
    · have hk : tr S ∈ hB.map Prod.fst := by
        by_contra hk; exact Nat.find_min hbad hs ⟨S, hS, ho, hk⟩
      have hl := D_lookup (layerOracle X) hB (fun e he => (hBe e he).1) (tr S) hk
      have hr := hmin s (by omega) S hS ho
      rw [hnone S ho hr]
      simp only [memoOracle, ho, hl]
    · rw [hout S v ho]; simp only [memoOracle, ho]
  have hiss : ∀ s ≤ ss, issuedQuery A0 F s = issuedQuery A0 (memoOracle out tr ans hB) s :=
    fun s hs => D_issued_agree A0 _ _ s (fun t' ht' S hS => hagree t' (by omega) S hS)
  have hex : ∃ s S, issuedQuery A0 (memoOracle out tr ans hB) s = some S ∧
      Unknown out tr hB S := ⟨ss, Ss, (hiss ss le_rfl) ▸ hSs, hSso, hSsk⟩
  have hfind : Nat.find hex = ss := by
    apply le_antisymm
    · exact Nat.find_min' hex ⟨Ss, (hiss ss le_rfl) ▸ hSs, hSso, hSsk⟩
    · by_contra hlt
      push Not at hlt
      obtain ⟨C, hC, hCo, hCk⟩ := Nat.find_spec hex
      rw [← hiss _ hlt.le] at hC
      exact Nat.find_min hbad hlt ⟨C, hC, hCo, hCk⟩
  have key : ∀ n (hn : ∃ S, issuedQuery A0 (memoOracle out tr ans hB) n = some S ∧
      Unknown out tr hB S), n = ss → Classical.choose hn = Ss := by
    intro n hn hnss
    have h1 := (Classical.choose_spec hn).1
    have h2 : issuedQuery A0 F n = some Ss := by rw [hnss]; exact hSs
    rw [hiss n hnss.le, h1] at h2
    exact Option.some.inj h2
  have hchoose : Classical.choose (Nat.find_spec hex) = Ss := key _ _ hfind
  refine ⟨tr Ss, ?_, ?_⟩
  · simp only [simStrategy]
    rw [dif_pos hex, hchoose]
  · by_cases h2 : layerOracle X (tr Ss) = 2
    · exact Or.inl h2
    · right
      refine ⟨hSsk, ss, ?_, Ss, hSs, hSso, rfl⟩
      rcases lt_or_eq_of_le hss0 with h | h
      · exact h
      · exfalso; rw [← hss, h, hS0] at hSs; cases hSs; exact h2 hS0r
theorem sim_passes {QA : Type} {M k : ℕ} (A0 : OracleStrategy QA ℝ Bool) (F : QA → ℝ)
    (out : QA → Option ℝ) (tr : QA → Finset (Fin M)) (ans : QA → Fin 3 → ℝ) (X : LayerPair M k)
    (hout : ∀ S v, out S = some v → F S = v)
    (hnone : ∀ S, out S = none → layerOracle X (tr S) ≠ 2 → F S = ans S (layerOracle X (tr S)))
    (q : ℕ)
    (hZ : ∃ s S, issuedQuery A0 F s = some S ∧ out S = none ∧ layerOracle X (tr S) = 2 ∧
      ((Finset.range s).filter (fun s' => ∃ S', issuedQuery A0 F s' = some S' ∧ out S' = none ∧
        layerOracle X (tr S') ≠ 2)).card < q) :
    PassesWithin (simStrategy A0 out tr ans) X q := by
  classical
  have hex0 : ∃ s, ∃ S, issuedQuery A0 F s = some S ∧ out S = none ∧
      layerOracle X (tr S) = 2 := by
    obtain ⟨s, S, h1, h2, h3, _⟩ := hZ; exact ⟨s, S, h1, h2, h3⟩
  obtain ⟨S0, hS0, hS0o, hS0r⟩ := Nat.find_spec hex0
  have hmin : ∀ s < Nat.find hex0, ∀ S, issuedQuery A0 F s = some S → out S = none →
      layerOracle X (tr S) ≠ 2 := by
    intro s hs S h1 h2 h3; exact Nat.find_min hex0 hs ⟨S, h1, h2, h3⟩
  obtain ⟨s, Sz, hz1, hz2, hz3, hzc⟩ := hZ
  have hs0s : Nat.find hex0 ≤ s := Nat.find_min' hex0 ⟨Sz, hz1, hz2, hz3⟩
  set s0 := Nat.find hex0 with hs0def
  set Cnt := (Finset.range s0).filter (fun s' => ∃ S', issuedQuery A0 F s' = some S' ∧
    out S' = none ∧ layerOracle X (tr S') ≠ 2) with hCntdef
  have hCnt : Cnt.card < q := by
    refine lt_of_le_of_lt (Finset.card_le_card ?_) hzc
    intro x hx
    simp only [hCntdef, Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨by omega, hx.2⟩
  let g : ℕ → Finset (Fin M) := fun s' =>
    match issuedQuery A0 F s' with
    | some S => tr S
    | none => ∅
  set K := Cnt.image g with hKdef
  have hK : ∀ s' < s0, ∀ S, issuedQuery A0 F s' = some S → out S = none → tr S ∈ K := by
    intro s' hs' S hS ho
    refine Finset.mem_image.2 ⟨s', ?_, ?_⟩
    · simp only [hCntdef, Finset.mem_filter, Finset.mem_range]
      exact ⟨hs', S, hS, ho, hmin s' hs' S hS ho⟩
    · simp only [g, hS]
  have hKr : ∀ u ∈ K, layerOracle X u ≠ 2 := by
    intro u hu
    obtain ⟨s', hs', hg⟩ := Finset.mem_image.1 hu
    simp only [hCntdef, Finset.mem_filter, Finset.mem_range] at hs'
    obtain ⟨_, S', hS', _, hr⟩ := hs'
    simp only [g, hS'] at hg
    rw [← hg]; exact hr
  set B := simStrategy A0 out tr ans with hBdef
  have inv : ∀ t, (∃ t' < t, ∃ S, issuedQuery B (layerOracle X) t' = some S ∧
      layerOracle X S = 2) ∨
      (∃ hB, execution B (layerOracle X) t = some (.inr hB) ∧ hB.length = t ∧
        (hB.map Prod.fst).Nodup ∧ ∀ e ∈ hB, e.1 ∈ K ∧ e.2 = layerOracle X e.1) := by
    intro t
    induction t with
    | zero => exact Or.inr ⟨[], rfl, rfl, by simp, by simp⟩
    | succ t ih =>
      rcases ih with ⟨t', ht', h⟩ | ⟨hB, hex, hlen, hnd, hmem⟩
      · exact Or.inl ⟨t', by omega, h⟩
      · obtain ⟨u', hu', hcase⟩ := D_next A0 F out tr ans X hout hnone s0 S0 hS0 hS0o hS0r
          hmin hB (fun e he => ⟨(hmem e he).2, hKr _ (hmem e he).1⟩)
        have hu'' : B hB = .query u' := hu'
        have hiss : issuedQuery B (layerOracle X) t = some u' := by
          simp only [issuedQuery, hex, hu'']
        rcases hcase with h2 | ⟨hnot, s', hs', S, hS, ho, htr⟩
        · exact Or.inl ⟨t, by omega, u', hiss, h2⟩
        · right
          refine ⟨hB ++ [(u', layerOracle X u')], ?_, ?_, ?_, ?_⟩
          · rw [execution, hex]; simp only [hu'']
          · simp [hlen]
          · rw [List.map_append, List.nodup_append]
            refine ⟨hnd, by simp, ?_⟩
            intro a ha b hb hab
            simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
            subst hb; subst hab; exact hnot ha
          · intro e he
            rcases List.mem_append.1 he with he | he
            · exact hmem e he
            · simp only [List.mem_singleton] at he
              subst he
              exact ⟨htr ▸ hK s' hs' S hS ho, rfl⟩
  rcases inv (K.card + 1) with ⟨t', ht', h⟩ | ⟨hB, -, hlen, hnd, hmem⟩
  · have := Finset.card_image_le (s := Cnt) (f := g)
    rw [← hKdef] at this
    exact ⟨t', by omega, h⟩
  · exfalso
    have hsub : (hB.map Prod.fst).toFinset ⊆ K := by
      intro u hu
      rw [List.mem_toFinset] at hu
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hu
      exact (hmem e he).1
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, List.length_map] at this
    omega
end SQ
end SFMQueryLower.EmptyMin
set_option autoImplicit false
open scoped ENNReal
namespace SFMQueryLower.EmptyMin
namespace SQ
theorem E_mem_ground {m k : ℕ} (π : OrderedPartition m k) (l : ℕ) (x : Fin m) :
    x ∈ remainingGround π l ↔ ∀ j : Fin k, l ≤ j.val → x ∉ goodBlock π j ∧ x ∉ badBlock π j := by
  unfold remainingGround
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion]
  constructor
  · intro h j hj
    by_contra hc
    apply h
    refine ⟨j, ?_⟩
    simp only [hj, if_true, Finset.mem_union]
    tauto
  · rintro h ⟨j, hj⟩
    by_cases hl : l ≤ j.val
    · simp only [hl, if_true, Finset.mem_union] at hj
      have := h j hl
      tauto
    · simp [hl] at hj
theorem E_block_disj {m k : ℕ} (π : OrderedPartition m k) {j j' : Fin k} (b b' : Bool)
    (h : j ≠ j') : Disjoint (π.val j b) (π.val j' b') :=
  π.property.2.1 (j, b) (j', b') (by intro h'; exact h (congrArg Prod.fst h'))
theorem E_PR_disj {m k : ℕ} (π : OrderedPartition m k) (j : Fin k) :
    Disjoint (goodBlock π j) (badBlock π j) :=
  π.property.2.1 (j, false) (j, true) (by simp)
theorem E_block_sub {m k : ℕ} (π : OrderedPartition m k) (j : Fin k) (l : ℕ)
    (hjl : j.val < l) (b : Bool) : π.val j b ⊆ remainingGround π l := by
  intro x hx
  rw [E_mem_ground]
  intro j' hj'
  have hne : j ≠ j' := by intro h; subst h; omega
  unfold goodBlock badBlock
  exact ⟨fun hx' => Finset.disjoint_left.1 (E_block_disj π b false hne) hx hx',
    fun hx' => Finset.disjoint_left.1 (E_block_disj π b true hne) hx hx'⟩
theorem E_ground_mono {m k : ℕ} (π : OrderedPartition m k) {l l' : ℕ} (h : l ≤ l') :
    remainingGround π l ⊆ remainingGround π l' := by
  intro x hx
  rw [E_mem_ground] at *
  intro j hj
  exact hx j (le_trans h hj)
theorem E_ground_top {m k : ℕ} (π : OrderedPartition m k) :
    remainingGround π k = Finset.univ := by
  ext x
  simp only [E_mem_ground, Finset.mem_univ, iff_true]
  intro j hj
  exact absurd j.isLt (by omega)
theorem E_hardAux_inter {m k : ℕ} (π : OrderedPartition m k) (b : Bool) (j : ℕ)
    (S : Finset (Fin m)) :
    hardAux π b j S = hardAux π b j (S ∩ remainingGround π j) := by
  cases j with
  | zero => rfl
  | succ j =>
    simp only [hardAux, Finset.inter_assoc, Finset.inter_self]
theorem E_hardAux_pass {m k : ℕ} (π : OrderedPartition m k) (b : Bool) (j : ℕ) (hj : j < k)
    (S : Finset (Fin m))
    (hR : Disjoint (S ∩ remainingGround π (j + 1)) (badBlock π ⟨j, hj⟩))
    (hP : goodBlock π ⟨j, hj⟩ ⊆ S ∩ remainingGround π (j + 1)) :
    hardAux π b (j + 1) S =
      hardAux π b j ((S ∩ remainingGround π (j + 1)) \ goodBlock π ⟨j, hj⟩) := by
  simp only [hardAux, dif_pos hj, hR, hP, not_true_eq_false, if_false]
theorem E_hardAux_fail {m k : ℕ} (π : OrderedPartition m k) (b : Bool) (j : ℕ) (hj : j < k)
    (S : Finset (Fin m))
    (hf : ¬ (Disjoint (S ∩ remainingGround π (j + 1)) (badBlock π ⟨j, hj⟩) ∧
      goodBlock π ⟨j, hj⟩ ⊆ S ∩ remainingGround π (j + 1))) :
    hardAux π b (j + 1) S =
      if ¬ Disjoint (S ∩ remainingGround π (j + 1)) (badBlock π ⟨j, hj⟩) then
        (layerWeight π j : ℤ) * (remainingGround π (j + 1)).card *
          (remainingGround π (j + 1) \ (S ∩ remainingGround π (j + 1))).card
      else (layerWeight π j : ℤ) * (S ∩ remainingGround π (j + 1)).card := by
  simp only [hardAux, dif_pos hj]
  by_cases h1 : Disjoint (S ∩ remainingGround π (j + 1)) (badBlock π ⟨j, hj⟩)
  · have h2 : ¬ goodBlock π ⟨j, hj⟩ ⊆ S ∩ remainingGround π (j + 1) := fun h => hf ⟨h1, h⟩
    simp [h1, h2]
  · simp [h1]
def E_passes {m k : ℕ} (π : OrderedPartition m k) (j : Fin k) (U : Finset (Fin m)) : Prop :=
  Disjoint U (badBlock π j) ∧ goodBlock π j ⊆ U
theorem E_unroll {m k : ℕ} (π : OrderedPartition m k) (b : Bool) (U : Finset (Fin m)) (l : ℕ) :
    ∀ d, l + d ≤ k → (∀ j : Fin k, l ≤ j.val → j.val < l + d → E_passes π j U) →
      hardAux π b (l + d) (U ∩ remainingGround π (l + d)) =
        hardAux π b l (U ∩ remainingGround π l)
  | 0, _, _ => rfl
  | d + 1, hk, hp => by
    have hj : l + d < k := by omega
    have hJ := hp ⟨l + d, hj⟩ (by simp) (by simp)
    have hsub : goodBlock π ⟨l + d, hj⟩ ⊆ remainingGround π (l + d + 1) :=
      E_block_sub π ⟨l + d, hj⟩ (l + d + 1) (by simp) false
    have heq : U ∩ remainingGround π (l + d + 1) ∩ remainingGround π (l + d + 1) =
        U ∩ remainingGround π (l + d + 1) := by rw [Finset.inter_assoc, Finset.inter_self]
    rw [show l + (d + 1) = l + d + 1 by omega]
    have hR : Disjoint (U ∩ remainingGround π (l + d + 1) ∩ remainingGround π (l + d + 1))
        (badBlock π ⟨l + d, hj⟩) := by
      rw [heq]; exact Finset.disjoint_of_subset_left Finset.inter_subset_left hJ.1
    have hP : goodBlock π ⟨l + d, hj⟩ ⊆
        U ∩ remainingGround π (l + d + 1) ∩ remainingGround π (l + d + 1) := by
      rw [heq]; exact Finset.subset_inter hJ.2 hsub
    rw [E_hardAux_pass π b (l + d) hj _ hR hP]
    rw [heq, E_hardAux_inter]
    have h2 : (U ∩ remainingGround π (l + d + 1)) \ goodBlock π ⟨l + d, hj⟩ ∩
        remainingGround π (l + d) = U ∩ remainingGround π (l + d) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨⟨h1, _⟩, _⟩, h4⟩; exact ⟨h1, h4⟩
      · rintro ⟨h1, h4⟩
        refine ⟨⟨⟨h1, E_ground_mono π (by omega) h4⟩, ?_⟩, h4⟩
        rw [E_mem_ground] at h4
        exact (h4 ⟨l + d, hj⟩ (by simp)).1
    rw [h2]
    exact E_unroll π b U l d (by omega) (fun j h1 h2 => hp j h1 (by omega))
theorem E_unroll_top {m k : ℕ} (π : OrderedPartition m k) (b : Bool) (U : Finset (Fin m))
    (l : ℕ) (hl : l ≤ k) (hp : ∀ j : Fin k, l ≤ j.val → E_passes π j U) :
    hardAux π b k U = hardAux π b l (U ∩ remainingGround π l) := by
  have := E_unroll π b U l (k - l) (by omega) (fun j h1 _ => hp j h1)
  rw [show l + (k - l) = k by omega, E_ground_top, Finset.inter_univ] at this
  exact this
theorem E_sum_ite (c l d : ℕ) :
    (∑ j ∈ Finset.range (l + d), if l ≤ j then c else 0) = d * c := by
  rw [Finset.sum_range_add]
  have h1 : (∑ j ∈ Finset.range l, if l ≤ j then c else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_range] at hj
    simp [show ¬ l ≤ j by omega]
  rw [h1]
  simp
theorem E_card_ground {k : ℕ} (π : EqualPartition k) (l : ℕ) (hl : l ≤ k) :
    (remainingGround π.val l).card = 2 * k * l := by
  unfold remainingGround
  rw [Finset.card_univ_sdiff, Fintype.card_fin]
  rw [Finset.card_biUnion]
  · have hc : ∀ j : Fin k, (if l ≤ j.val then goodBlock π.val j ∪ badBlock π.val j
        else (∅ : Finset (Fin (2 * k ^ 2)))).card = if l ≤ j.val then 2 * k else 0 := by
      intro j
      split_ifs
      · rw [Finset.card_union_of_disjoint (E_PR_disj π.val j), (π.property j).1,
          (π.property j).2]
        ring
      · rfl
    simp only [hc]
    rw [Fin.sum_univ_eq_sum_range (fun j => if l ≤ j then 2 * k else 0) k]
    obtain ⟨d, rfl⟩ : ∃ d, k = l + d := ⟨k - l, by omega⟩
    rw [E_sum_ite]
    have : 2 * (l + d) ^ 2 = d * (2 * (l + d)) + 2 * (l + d) * l := by ring
    omega
  · intro j _ j' _ hne
    simp only [Function.onFun]
    split_ifs
    · unfold goodBlock badBlock
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨E_block_disj _ _ _ hne, E_block_disj _ _ _ hne⟩,
        ⟨E_block_disj _ _ _ hne, E_block_disj _ _ _ hne⟩⟩
    all_goals simp
theorem E_weight {k : ℕ} (π : EqualPartition k) : ∀ j, j ≤ k → layerWeight π.val j = eqWeight k j
  | 0, _ => rfl
  | j + 1, hj => by
    simp only [layerWeight, eqWeight]
    rw [E_weight π j (by omega), E_card_ground π (j + 1) hj]
theorem E_stop_le_iff {m k : ℕ} (π : OrderedPartition m k) (U : Finset (Fin m)) (s : ℕ) :
    stopLayer π U ≤ s ↔ ∀ j : Fin k, s ≤ j.val → E_passes π j U := by
  unfold stopLayer E_passes
  rw [Finset.sup_le_iff]
  apply forall_congr'
  intro j
  simp only [Finset.mem_univ, true_imp_iff]
  split_ifs with h
  · simp [h]
  · constructor
    · intro h1 h2; omega
    · intro h1
      by_contra h2
      exact h (h1 (by omega))
theorem E_stop_fail {m k : ℕ} (π : OrderedPartition m k) (U : Finset (Fin m))
    (h : 0 < stopLayer π U) : ∃ J : Fin k, J.val + 1 = stopLayer π U ∧ ¬ E_passes π J U := by
  by_contra hc
  push Not at hc
  have h1 := (E_stop_le_iff π U (stopLayer π U)).1 le_rfl
  have : stopLayer π U ≤ stopLayer π U - 1 := by
    rw [E_stop_le_iff]
    intro j hj
    by_cases hj' : stopLayer π U ≤ j.val
    · exact h1 j hj'
    · exact hc j (by omega)
  omega
theorem E_disj_inter {m : ℕ} {U V R : Finset (Fin m)} (hR : R ⊆ V) :
    Disjoint (U ∩ V) R ↔ Disjoint U R := by
  constructor
  · intro h
    rw [Finset.disjoint_left] at *
    intro x hxU hxR
    exact h (Finset.mem_inter.2 ⟨hxU, hR hxR⟩) hxR
  · intro h; exact Finset.disjoint_of_subset_left Finset.inter_subset_left h
theorem E_sub_inter {m : ℕ} {U V P : Finset (Fin m)} (hP : P ⊆ V) :
    P ⊆ U ∩ V ↔ P ⊆ U := by
  constructor
  · intro h; exact h.trans Finset.inter_subset_left
  · intro h; exact Finset.subset_inter h hP
theorem E_mem_groundAbove {m k : ℕ} (o : Fin k → Bool → Finset (Fin m)) (l : ℕ) (x : Fin m) :
    x ∈ groundAbove o l ↔ ∀ j : Fin k, l ≤ j.val → x ∉ o j false ∧ x ∉ o j true := by
  unfold groundAbove
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion]
  constructor
  · intro h j hj
    by_contra hc
    apply h
    refine ⟨j, ?_⟩
    simp only [hj, if_true, Finset.mem_union]
    tauto
  · rintro h ⟨j, hj⟩
    by_cases hl : l ≤ j.val
    · simp only [hl, if_true, Finset.mem_union] at hj
      have := h j hl
      tauto
    · simp [hl] at hj
theorem E_groundAbove {m k : ℕ} (π : OrderedPartition m k) (i l : ℕ) (h : i ≤ l) :
    groundAbove (outerData π i) l = remainingGround π l := by
  ext x
  rw [E_mem_groundAbove, E_mem_ground]
  apply forall_congr'
  intro j
  constructor
  · intro H hj
    have := H hj
    simp only [outerData, le_trans h hj, if_true] at this
    exact this
  · intro H hj
    have := H hj
    simp only [outerData, le_trans h hj, if_true]
    exact this
theorem E_outer_le_iff {m k : ℕ} (π : OrderedPartition m k) (i : ℕ) (U : Finset (Fin m))
    (s : ℕ) : outerStop (outerData π i) U ≤ s ↔
      ∀ j : Fin k, s ≤ j.val → i ≤ j.val → E_passes π j U := by
  unfold outerStop E_passes
  rw [Finset.sup_le_iff]
  apply forall_congr'
  intro j
  simp only [Finset.mem_univ, true_imp_iff]
  by_cases hij : i ≤ j.val
  · simp only [outerData, hij, if_true, true_imp_iff]
    split_ifs with h
    · simp only [zero_le, true_iff]; intro _; exact h
    · constructor
      · intro h1 h2; omega
      · intro h1
        by_contra h2
        exact h (h1 (by omega))
  · simp [outerData, hij]
theorem E_outer_le_k {m k : ℕ} (π : OrderedPartition m k) (i : ℕ) (U : Finset (Fin m)) :
    outerStop (outerData π i) U ≤ k := by
  rw [E_outer_le_iff]
  intro j hj
  exact absurd j.isLt (by omega)
theorem E_outF_none {m k : ℕ} (π : OrderedPartition m k) (i : ℕ) (U : Finset (Fin m)) :
    outF i (outerData π i) U = none ↔ stopLayer π U ≤ i := by
  have hk := E_outer_le_k π i U
  have e1 : outerStop (outerData π i) U ≤ i ↔ stopLayer π U ≤ i := by
    rw [E_outer_le_iff, E_stop_le_iff]
    exact ⟨fun H j hj => H j hj hj, fun H j hj _ => H j hj⟩
  rw [← e1]
  unfold outF
  by_cases h : i < outerStop (outerData π i) U
  · rw [if_pos h, dif_pos (by omega)]
    simp only [reduceCtorEq, false_iff]
    omega
  · rw [if_neg h]
    simp only [true_iff]
    omega
theorem E_outer_eq {m k : ℕ} (π : OrderedPartition m k) (i : ℕ) (U : Finset (Fin m))
    (h : i < outerStop (outerData π i) U) : outerStop (outerData π i) U = stopLayer π U := by
  apply le_antisymm
  · rw [E_outer_le_iff]
    intro j hj _
    exact (E_stop_le_iff π U _).1 le_rfl j hj
  · rw [E_stop_le_iff]
    intro j hj
    exact (E_outer_le_iff π i U _).1 le_rfl j hj (by omega)
theorem E_transport_mem {m : ℕ} (V : Finset (Fin m)) (M : ℕ) (S : Finset (Fin m))
    (h : V.card = M) (x : Fin M) :
    x ∈ transportSet V M S ↔ ((V.orderIsoOfFin h x : V) : Fin m) ∈ S := by
  unfold transportSet
  rw [dif_pos h, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h' => ⟨Finset.mem_univ _, h'⟩⟩
theorem E_transport_disj {m : ℕ} (V : Finset (Fin m)) (M : ℕ) (A B : Finset (Fin m))
    (h : V.card = M) :
    Disjoint (transportSet V M A) (transportSet V M B) ↔ ∀ y ∈ V, y ∈ A → y ∉ B := by
  constructor
  · intro hd y hy hA hB
    set x := (V.orderIsoOfFin h).symm ⟨y, hy⟩ with hx
    have hxy : ((V.orderIsoOfFin h x : V) : Fin m) = y := by simp [hx]
    have h1 : x ∈ transportSet V M A := by rw [E_transport_mem _ _ _ h, hxy]; exact hA
    have h2 : x ∈ transportSet V M B := by rw [E_transport_mem _ _ _ h, hxy]; exact hB
    exact Finset.disjoint_left.1 hd h1 h2
  · intro H
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rw [E_transport_mem _ _ _ h] at hxA hxB
    exact H _ (V.orderIsoOfFin h x).2 hxA hxB
theorem E_transport_sub {m : ℕ} (V : Finset (Fin m)) (M : ℕ) (A B : Finset (Fin m))
    (h : V.card = M) :
    transportSet V M A ⊆ transportSet V M B ↔ ∀ y ∈ V, y ∈ A → y ∈ B := by
  constructor
  · intro hd y hy hA
    set x := (V.orderIsoOfFin h).symm ⟨y, hy⟩ with hx
    have hxy : ((V.orderIsoOfFin h x : V) : Fin m) = y := by simp [hx]
    have h1 : x ∈ transportSet V M A := by rw [E_transport_mem _ _ _ h, hxy]; exact hA
    have h2 := hd h1
    rw [E_transport_mem _ _ _ h, hxy] at h2
    exact h2
  · intro H x hx
    rw [E_transport_mem _ _ _ h] at hx ⊢
    exact H _ (V.orderIsoOfFin h x).2 hx
theorem E_reply {k : ℕ} (π : EqualPartition k) (t : ℕ) (ht : t < k)
    (X : LayerPair (2 * k * (t + 1)) k) (hX : X.val = pairOf π (t + 1))
    (U : Finset (Fin (2 * k ^ 2))) :
    (layerOracle X (trF (t + 1) (2 * k * (t + 1)) (outerData π.val (t + 1)) U) = 2 ↔
      E_passes π.val ⟨t, ht⟩ U) ∧
    (layerOracle X (trF (t + 1) (2 * k * (t + 1)) (outerData π.val (t + 1)) U) = 0 ↔
      ¬ Disjoint U (badBlock π.val ⟨t, ht⟩)) := by
  set V := remainingGround π.val (t + 1) with hVdef
  have hc : V.card = 2 * k * (t + 1) := E_card_ground π (t + 1) (by omega)
  have htr : trF (t + 1) (2 * k * (t + 1)) (outerData π.val (t + 1)) U =
      transportSet V (2 * k * (t + 1)) U := by
    unfold trF; rw [E_groundAbove _ _ _ le_rfl]
  have hlb : ∀ b, layerBlock π.val (t + 1) b = π.val.val ⟨t, ht⟩ b := by
    intro b; simp only [layerBlock, Nat.add_sub_cancel, dif_pos ht]
  have hP : pairOf π (t + 1) = (transportSet V (2 * k * (t + 1)) (goodBlock π.val ⟨t, ht⟩),
      transportSet V (2 * k * (t + 1)) (badBlock π.val ⟨t, ht⟩)) := by
    unfold pairOf; rw [hlb, hlb]; rfl
  have hRV : badBlock π.val ⟨t, ht⟩ ⊆ V := E_block_sub π.val ⟨t, ht⟩ (t + 1) (by simp) true
  have hPV : goodBlock π.val ⟨t, ht⟩ ⊆ V := E_block_sub π.val ⟨t, ht⟩ (t + 1) (by simp) false
  have hd : Disjoint (transportSet V (2 * k * (t + 1)) U)
      (transportSet V (2 * k * (t + 1)) (badBlock π.val ⟨t, ht⟩)) ↔
      Disjoint U (badBlock π.val ⟨t, ht⟩) := by
    rw [E_transport_disj _ _ _ _ hc]
    constructor
    · intro H
      rw [Finset.disjoint_left]
      intro y hyU hyR
      exact H y (hRV hyR) hyU hyR
    · intro H y _ hyU
      exact Finset.disjoint_left.1 H hyU
  have hs : transportSet V (2 * k * (t + 1)) (goodBlock π.val ⟨t, ht⟩) ⊆
      transportSet V (2 * k * (t + 1)) U ↔ goodBlock π.val ⟨t, ht⟩ ⊆ U := by
    rw [E_transport_sub _ _ _ _ hc]
    constructor
    · intro H y hy
      exact H y (hPV hy) hy
    · intro H y _ hy
      exact H hy
  unfold layerOracle
  rw [hX, htr, hP]
  dsimp only
  unfold E_passes
  simp only [hd, hs]
  by_cases h1 : Disjoint U (badBlock π.val ⟨t, ht⟩) <;>
    by_cases h2 : goodBlock π.val ⟨t, ht⟩ ⊆ U <;> simp [h1, h2]
theorem outer_spec {k : ℕ} (π : EqualPartition k) (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k)
    (X : LayerPair (2 * k * i) k) (hX : X.val = pairOf π i) (U : Finset (Fin (2 * k ^ 2))) :
    (∀ v, outF i (outerData π.val i) U = some v → hardFunction π.val true U = v) ∧
    (outF i (outerData π.val i) U = none →
      layerOracle X (trF i (2 * k * i) (outerData π.val i) U) ≠ 2 →
      hardFunction π.val true U =
        ansF i (outerData π.val i) U (layerOracle X (trF i (2 * k * i) (outerData π.val i) U))) ∧
    (stopLayer π.val U = i ↔ (outF i (outerData π.val i) U = none ∧
      layerOracle X (trF i (2 * k * i) (outerData π.val i) U) ≠ 2)) ∧
    (stopLayer π.val U < i ↔ (outF i (outerData π.val i) U = none ∧
      layerOracle X (trF i (2 * k * i) (outerData π.val i) U) = 2)) := by
  obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
  have ht : t < k := by omega
  obtain ⟨hr2, hr0⟩ := E_reply π t ht X hX U
  have hnone := E_outF_none π.val (t + 1) U
  have hlt : stopLayer π.val U < t + 1 ↔
      stopLayer π.val U ≤ t + 1 ∧ E_passes π.val ⟨t, ht⟩ U := by
    constructor
    · intro h
      have h' := (E_stop_le_iff π.val U t).1 (by omega)
      exact ⟨by omega, h' ⟨t, ht⟩ le_rfl⟩
    · rintro ⟨h1, h2⟩
      have : stopLayer π.val U ≤ t := by
        rw [E_stop_le_iff]
        intro j hj
        rcases Nat.lt_or_ge t j.val with h | h
        · exact (E_stop_le_iff π.val U (t + 1)).1 h1 j h
        · have : j = ⟨t, ht⟩ := Fin.ext (by simp; omega)
          rw [this]; exact h2
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    have hlt' : t + 1 < outerStop (outerData π.val (t + 1)) U := by
      by_contra hc
      unfold outF at hv
      rw [if_neg hc] at hv
      exact absurd hv (by simp)
    have hos := E_outer_eq π.val (t + 1) U hlt'
    obtain ⟨J, hJs, hJf⟩ := E_stop_fail π.val U (by omega)
    have hk' : outerStop (outerData π.val (t + 1)) U - 1 < k := by omega
    unfold outF at hv
    rw [if_pos hlt', dif_pos hk'] at hv
    have hJeq : (⟨outerStop (outerData π.val (t + 1)) U - 1, hk'⟩ : Fin k) = J :=
      Fin.ext (by simp only; omega)
    rw [hJeq, Option.some_inj] at hv
    rw [← hv]
    have hpass : ∀ j : Fin k, J.val + 1 ≤ j.val → E_passes π.val j U :=
      fun j hj => (E_stop_le_iff π.val U _).1 (by omega) j hj
    unfold hardFunction
    rw [E_unroll_top π.val true U (J.val + 1) (by omega) hpass]
    have hRV : badBlock π.val J ⊆ remainingGround π.val (J.val + 1) :=
      E_block_sub π.val J _ (by omega) true
    have hPV : goodBlock π.val J ⊆ remainingGround π.val (J.val + 1) :=
      E_block_sub π.val J _ (by omega) false
    have heq : U ∩ remainingGround π.val (J.val + 1) ∩ remainingGround π.val (J.val + 1) =
        U ∩ remainingGround π.val (J.val + 1) := by rw [Finset.inter_assoc, Finset.inter_self]
    have hcond : ¬ (Disjoint (U ∩ remainingGround π.val (J.val + 1) ∩
        remainingGround π.val (J.val + 1)) (badBlock π.val ⟨J.val, J.isLt⟩) ∧
        goodBlock π.val ⟨J.val, J.isLt⟩ ⊆ U ∩ remainingGround π.val (J.val + 1) ∩
          remainingGround π.val (J.val + 1)) := by
      rw [heq, E_disj_inter hRV, E_sub_inter hPV]; exact hJf
    rw [E_hardAux_fail π.val true J.val J.isLt _ hcond, heq]
    unfold failValue
    rw [E_groundAbove π.val (t + 1) (J.val + 1) (by omega)]
    have hoJ : outerData π.val (t + 1) J true = badBlock π.val J := by
      simp only [outerData, if_pos (show t + 1 ≤ J.val by omega)]; rfl
    rw [hoJ, ← E_weight π J.val (by omega)]
    simp only [Fin.eta]
    split_ifs <;> push_cast <;> rfl
  · intro hn h2
    have hs : stopLayer π.val U ≤ t + 1 := hnone.1 hn
    have hfail : ¬ E_passes π.val ⟨t, ht⟩ U := fun h => h2 (hr2.2 h)
    have hpass : ∀ j : Fin k, t + 1 ≤ j.val → E_passes π.val j U :=
      (E_stop_le_iff π.val U _).1 hs
    unfold hardFunction
    rw [E_unroll_top π.val true U (t + 1) hik hpass]
    have hRV : badBlock π.val ⟨t, ht⟩ ⊆ remainingGround π.val (t + 1) :=
      E_block_sub π.val ⟨t, ht⟩ _ (by simp) true
    have hPV : goodBlock π.val ⟨t, ht⟩ ⊆ remainingGround π.val (t + 1) :=
      E_block_sub π.val ⟨t, ht⟩ _ (by simp) false
    have heq : U ∩ remainingGround π.val (t + 1) ∩ remainingGround π.val (t + 1) =
        U ∩ remainingGround π.val (t + 1) := by rw [Finset.inter_assoc, Finset.inter_self]
    have hcond : ¬ (Disjoint (U ∩ remainingGround π.val (t + 1) ∩
        remainingGround π.val (t + 1)) (badBlock π.val ⟨t, ht⟩) ∧
        goodBlock π.val ⟨t, ht⟩ ⊆ U ∩ remainingGround π.val (t + 1) ∩
          remainingGround π.val (t + 1)) := by
      rw [heq, E_disj_inter hRV, E_sub_inter hPV]; exact hfail
    rw [E_hardAux_fail π.val true t ht _ hcond, heq]
    unfold ansF
    dsimp only
    rw [E_groundAbove π.val (t + 1) (t + 1) le_rfl, Nat.add_sub_cancel, ← E_weight π t (by omega)]
    by_cases h0 : Disjoint U (badBlock π.val ⟨t, ht⟩)
    · have hr : layerOracle X (trF (t + 1) (2 * k * (t + 1)) (outerData π.val (t + 1)) U) ≠ 0 :=
        fun h => (hr0.1 h) h0
      rw [if_neg (not_not.2 ((E_disj_inter hRV).2 h0)), if_neg hr]
    · have hr : layerOracle X (trF (t + 1) (2 * k * (t + 1)) (outerData π.val (t + 1)) U) = 0 :=
        hr0.2 h0
      rw [if_pos (fun h => h0 ((E_disj_inter hRV).1 h)), if_pos hr]
  · rw [hnone]
    constructor
    · intro h
      exact ⟨le_of_eq h, fun h' => by have := hlt.2 ⟨by omega, hr2.1 h'⟩; omega⟩
    · rintro ⟨h1, h2⟩
      by_contra hne
      exact h2 (hr2.2 (hlt.1 (by omega)).2)
  · rw [hnone]
    constructor
    · intro h
      obtain ⟨a, b⟩ := hlt.1 h
      exact ⟨a, hr2.2 b⟩
    · rintro ⟨a, b⟩
      exact hlt.2 ⟨a, hr2.1 b⟩
end SQ
end SFMQueryLower.EmptyMin
set_option autoImplicit false
open scoped ENNReal
open MeasureTheory
namespace SFMQueryLower.EmptyMin
namespace SQ
noncomputable def A_nestCore {n : ℕ} (V P R : Finset (Fin n)) (w : ℕ) (g : Finset (Fin n) → ℝ)
    (A : Finset (Fin n)) : ℝ :=
  if ¬ Disjoint A R then (w : ℝ) * V.card * (V \ A).card
  else if ¬ P ⊆ A then (w : ℝ) * A.card
  else g (A \ P)
lemma A_card_sdiff_union {n : ℕ} {V A B : Finset (Fin n)} (hA : A ⊆ V) (hB : B ⊆ V) :
    ((V \ A).card : ℝ) = (V \ (A ∪ B)).card + (B \ A).card := by
  have h1 : V \ A = (V \ (A ∪ B)) ∪ (B \ A) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hv, ha⟩; by_cases hb : x ∈ B
      · right; exact ⟨hb, ha⟩
      · left; exact ⟨hv, by tauto⟩
    · rintro (⟨hv, h⟩ | ⟨hb, ha⟩)
      · exact ⟨hv, by tauto⟩
      · exact ⟨hB hb, ha⟩
  have h2 : Disjoint (V \ (A ∪ B)) (B \ A) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [Finset.mem_sdiff, Finset.mem_union] at hx hx'; tauto
  rw [h1, Finset.card_union_of_disjoint h2]; push_cast; ring
lemma A_card_sdiff_inter {n : ℕ} {V A B : Finset (Fin n)} (hA : A ⊆ V) (hB : B ⊆ V) :
    ((V \ (A ∩ B)).card : ℝ) = (V \ B).card + (B \ A).card := by
  have h1 : V \ (A ∩ B) = (V \ B) ∪ (B \ A) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ⟨hv, h⟩; by_cases hb : x ∈ B
      · right; exact ⟨hb, fun ha => h ⟨ha, hb⟩⟩
      · left; exact ⟨hv, hb⟩
    · rintro (⟨hv, h⟩ | ⟨hb, ha⟩)
      · exact ⟨hv, fun h' => h h'.2⟩
      · exact ⟨hB hb, fun h' => ha h'.1⟩
  have h2 : Disjoint (V \ B) (B \ A) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [Finset.mem_sdiff] at hx hx'; tauto
  rw [h1, Finset.card_union_of_disjoint h2]; push_cast; ring
lemma A_card_union_inter {n : ℕ} (A B : Finset (Fin n)) :
    ((A ∪ B).card : ℝ) + (A ∩ B).card = A.card + B.card := by
  have := Finset.card_union_add_card_inter A B
  exact_mod_cast this
lemma A_core_disj_bound {n : ℕ} {V P R : Finset (Fin n)} (hP : P.Nonempty) {w : ℕ}
    {g : Finset (Fin n) → ℝ} (hg : ∀ S, -1 ≤ g S ∧ g S ≤ (w : ℝ) - 1)
    {A : Finset (Fin n)} (hA : Disjoint A R) :
    -1 ≤ A_nestCore V P R w g A ∧ A_nestCore V P R w g A ≤ (w : ℝ) * A.card := by
  unfold A_nestCore
  rw [if_neg (not_not.mpr hA)]
  by_cases h : P ⊆ A
  · rw [if_neg (not_not.mpr h)]
    have hc : 1 ≤ A.card := by
      obtain ⟨x, hx⟩ := hP
      exact Finset.card_pos.mpr ⟨x, h hx⟩
    have hc' : (1:ℝ) ≤ A.card := by exact_mod_cast hc
    have hw : (0:ℝ) ≤ w := by positivity
    refine ⟨(hg _).1, ?_⟩
    have := (hg (A \ P)).2
    nlinarith
  · rw [if_pos h]
    constructor
    · have : (0:ℝ) ≤ (w : ℝ) * A.card := by positivity
      linarith
    · exact le_rfl
lemma A_core_ge {n : ℕ} {V P R : Finset (Fin n)} (hP : P.Nonempty) {w : ℕ}
    {g : Finset (Fin n) → ℝ} (hg : ∀ S, -1 ≤ g S ∧ g S ≤ (w : ℝ) - 1)
    (A : Finset (Fin n)) : -1 ≤ A_nestCore V P R w g A := by
  by_cases hA : Disjoint A R
  · exact (A_core_disj_bound hP hg hA).1
  · unfold A_nestCore; rw [if_pos hA]
    have : (0:ℝ) ≤ (w : ℝ) * V.card * (V \ A).card := by positivity
    linarith
lemma A_core_submod {n : ℕ} {V P R : Finset (Fin n)} (hP : P.Nonempty) {w : ℕ} (hw : 0 < w)
    {g : Finset (Fin n) → ℝ} (hgs : NonmonotoneSubmod.Shared.Submodular g)
    (hg : ∀ S, -1 ≤ g S ∧ g S ≤ (w : ℝ) - 1)
    {A B : Finset (Fin n)} (hA : A ⊆ V) (hB : B ⊆ V) :
    A_nestCore V P R w g (A ∪ B) + A_nestCore V P R w g (A ∩ B) ≤
      A_nestCore V P R w g A + A_nestCore V P R w g B := by
  by_cases hAB : A ⊆ B
  · rw [Finset.union_eq_right.mpr hAB, Finset.inter_eq_left.mpr hAB, add_comm]
  by_cases hBA : B ⊆ A
  · rw [Finset.union_eq_left.mpr hBA, Finset.inter_eq_right.mpr hBA]
  have hBA1 : (1:ℝ) ≤ (B \ A).card := by
    have : (B \ A).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro h; exact hBA (Finset.sdiff_eq_empty_iff_subset.mp h)
    exact_mod_cast Finset.card_pos.mpr this
  have hAB1 : (1:ℝ) ≤ (A \ B).card := by
    have : (A \ B).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro h; exact hAB (Finset.sdiff_eq_empty_iff_subset.mp h)
    exact_mod_cast Finset.card_pos.mpr this
  have hwr : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hV : ((A ∩ B).card : ℝ) + 1 ≤ V.card := by
    have h1 : (A ∩ B).card < B.card := by
      apply Finset.card_lt_card
      refine ⟨Finset.inter_subset_right, ?_⟩
      intro h; exact hBA (fun x hx => (Finset.mem_inter.mp (h hx)).1)
    have h2 : B.card ≤ V.card := Finset.card_le_card hB
    have : (A ∩ B).card + 1 ≤ V.card := by omega
    exact_mod_cast this
  have hV' : ((A ∩ B).card : ℝ) + 1 ≤ V.card := hV
  by_cases hAR : Disjoint A R
  · by_cases hBR : Disjoint B R
    · 
      have hUR : Disjoint (A ∪ B) R := Finset.disjoint_union_left.mpr ⟨hAR, hBR⟩
      have hIR : Disjoint (A ∩ B) R := Finset.disjoint_of_subset_left Finset.inter_subset_left hAR
      have hU := A_core_disj_bound (V := V) hP hg hUR
      have hcu := A_card_union_inter A B
      by_cases hPA : P ⊆ A
      · by_cases hPB : P ⊆ B
        · 
          have hPI : P ⊆ A ∩ B := Finset.subset_inter hPA hPB
          have hPU : P ⊆ A ∪ B := hPA.trans Finset.subset_union_left
          unfold A_nestCore
          rw [if_neg (not_not.mpr hUR), if_neg (not_not.mpr hIR), if_neg (not_not.mpr hAR),
            if_neg (not_not.mpr hBR), if_neg (not_not.mpr hPU), if_neg (not_not.mpr hPI),
            if_neg (not_not.mpr hPA), if_neg (not_not.mpr hPB)]
          have := hgs (A \ P) (B \ P)
          have eu : (A \ P) ∪ (B \ P) = (A ∪ B) \ P := by
            ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
          have ei : (A \ P) ∩ (B \ P) = (A ∩ B) \ P := by
            ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
          rw [eu, ei] at this
          linarith
        · 
          have hPI : ¬ P ⊆ A ∩ B := fun h => hPB (h.trans Finset.inter_subset_right)
          have hPU : P ⊆ A ∪ B := hPA.trans Finset.subset_union_left
          unfold A_nestCore
          rw [if_neg (not_not.mpr hUR), if_neg (not_not.mpr hIR), if_neg (not_not.mpr hAR),
            if_neg (not_not.mpr hBR), if_neg (not_not.mpr hPU), if_pos hPI,
            if_neg (not_not.mpr hPA), if_pos hPB]
          have h1 := (hg (A \ P)).1
          have h2 := (hg ((A ∪ B) \ P)).2
          have hb : (B.card : ℝ) = (A ∩ B).card + (B \ A).card := by
            have := Finset.card_inter_add_card_sdiff B A
            rw [Finset.inter_comm] at this; exact_mod_cast this.symm
          nlinarith
      · by_cases hPB : P ⊆ B
        · 
          have hPI : ¬ P ⊆ A ∩ B := fun h => hPA (h.trans Finset.inter_subset_left)
          have hPU : P ⊆ A ∪ B := hPB.trans Finset.subset_union_right
          unfold A_nestCore
          rw [if_neg (not_not.mpr hUR), if_neg (not_not.mpr hIR), if_neg (not_not.mpr hAR),
            if_neg (not_not.mpr hBR), if_neg (not_not.mpr hPU), if_pos hPI,
            if_pos hPA, if_neg (not_not.mpr hPB)]
          have h1 := (hg (B \ P)).1
          have h2 := (hg ((A ∪ B) \ P)).2
          have ha : (A.card : ℝ) = (A ∩ B).card + (A \ B).card := by
            have := Finset.card_inter_add_card_sdiff A B
            exact_mod_cast this.symm
          nlinarith
        · 
          have hPI : ¬ P ⊆ A ∩ B := fun h => hPA (h.trans Finset.inter_subset_left)
          have e1 : A_nestCore V P R w g (A ∩ B) = (w : ℝ) * (A ∩ B).card := by
            unfold A_nestCore; rw [if_neg (not_not.mpr hIR), if_pos hPI]
          have e2 : A_nestCore V P R w g A = (w : ℝ) * A.card := by
            unfold A_nestCore; rw [if_neg (not_not.mpr hAR), if_pos hPA]
          have e3 : A_nestCore V P R w g B = (w : ℝ) * B.card := by
            unfold A_nestCore; rw [if_neg (not_not.mpr hBR), if_pos hPB]
          rw [e1, e2, e3]
          nlinarith [hU.2]
    · 
      have hUR : ¬ Disjoint (A ∪ B) R := fun h => hBR (Finset.disjoint_of_subset_left
        Finset.subset_union_right h)
      have hIR : Disjoint (A ∩ B) R := Finset.disjoint_of_subset_left Finset.inter_subset_left hAR
      have hI := A_core_disj_bound (V := V) hP hg hIR
      have hAge := A_core_ge (V := V) (R := R) hP hg A
      have e1 : A_nestCore V P R w g (A ∪ B) = (w : ℝ) * V.card * (V \ (A ∪ B)).card := by
        unfold A_nestCore; rw [if_pos hUR]
      have e2 : A_nestCore V P R w g B = (w : ℝ) * V.card * (V \ B).card := by
        unfold A_nestCore; rw [if_pos hBR]
      have hcB := A_card_sdiff_union hB hA
      rw [Finset.union_comm B A] at hcB
      rw [e1, e2, hcB]
      have hVc : (0:ℝ) ≤ V.card := by positivity
      have hwV : (0:ℝ) ≤ (w : ℝ) * V.card := by positivity
      have k1 : (w : ℝ) * V.card ≤ (w : ℝ) * V.card * (A \ B).card := by nlinarith
      have k2 : (w : ℝ) * (A ∩ B).card ≤ (w : ℝ) * (V.card - 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      nlinarith [hI.2]
  · 
    have hUR : ¬ Disjoint (A ∪ B) R := fun h => hAR (Finset.disjoint_of_subset_left
      Finset.subset_union_left h)
    have e1 : A_nestCore V P R w g (A ∪ B) = (w : ℝ) * V.card * (V \ (A ∪ B)).card := by
      unfold A_nestCore; rw [if_pos hUR]
    have e2 : A_nestCore V P R w g A = (w : ℝ) * V.card * (V \ A).card := by
      unfold A_nestCore; rw [if_pos hAR]
    have hcA := A_card_sdiff_union hA hB
    by_cases hIR : Disjoint (A ∩ B) R
    · have hI := A_core_disj_bound (V := V) hP hg hIR
      have hBge := A_core_ge (V := V) (R := R) hP hg B
      rw [e1, e2, hcA]
      have hVc : (0:ℝ) ≤ V.card := by positivity
      have hwV : (0:ℝ) ≤ (w : ℝ) * V.card := by positivity
      have k1 : (w : ℝ) * V.card ≤ (w : ℝ) * V.card * (B \ A).card := by nlinarith
      have k2 : (w : ℝ) * (A ∩ B).card ≤ (w : ℝ) * (V.card - 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      nlinarith [hI.2]
    · have hBR : ¬ Disjoint B R := fun h => hIR (Finset.disjoint_of_subset_left
        Finset.inter_subset_right h)
      have e3 : A_nestCore V P R w g (A ∩ B) = (w : ℝ) * V.card * (V \ (A ∩ B)).card := by
        unfold A_nestCore; rw [if_pos hIR]
      have e4 : A_nestCore V P R w g B = (w : ℝ) * V.card * (V \ B).card := by
        unfold A_nestCore; rw [if_pos hBR]
      rw [e1, e2, e3, e4, hcA, A_card_sdiff_inter hA hB]
      ring_nf; exact le_refl _
lemma A_core_range {n : ℕ} {V P R : Finset (Fin n)} (hP : P.Nonempty) (hR : R.Nonempty)
    (hRV : R ⊆ V) {w : ℕ}
    {g : Finset (Fin n) → ℝ} (hg : ∀ S, -1 ≤ g S ∧ g S ≤ (w : ℝ) - 1)
    {A : Finset (Fin n)} (hA : A ⊆ V) :
    -1 ≤ A_nestCore V P R w g A ∧
      A_nestCore V P R w g A ≤ (w : ℝ) * V.card * ((V.card : ℝ) - 1) := by
  refine ⟨A_core_ge hP hg A, ?_⟩
  have hw : (0:ℝ) ≤ w := by positivity
  have hV1 : 1 ≤ V.card := by
    obtain ⟨x, hx⟩ := hR; exact Finset.card_pos.mpr ⟨x, hRV hx⟩
  have hV1' : (1:ℝ) ≤ V.card := by exact_mod_cast hV1
  by_cases hAR : Disjoint A R
  · have h := (A_core_disj_bound (V := V) hP hg hAR).2
    have hc : A.card + 1 ≤ V.card := by
      have : A ∪ R ⊆ V := Finset.union_subset hA hRV
      have h2 := Finset.card_le_card this
      rw [Finset.card_union_of_disjoint hAR] at h2
      have : 1 ≤ R.card := Finset.card_pos.mpr hR
      omega
    have hc' : (A.card : ℝ) + 1 ≤ V.card := by exact_mod_cast hc
    have : (w : ℝ) * A.card ≤ (w : ℝ) * ((V.card : ℝ) - 1) := by
      apply mul_le_mul_of_nonneg_left _ hw; linarith
    have : (w : ℝ) * ((V.card : ℝ) - 1) ≤ (w : ℝ) * V.card * ((V.card : ℝ) - 1) := by
      have h0 : (0:ℝ) ≤ (w : ℝ) * ((V.card : ℝ) - 1) := by
        apply mul_nonneg hw; linarith
      nlinarith
    linarith
  · unfold A_nestCore; rw [if_pos hAR]
    have hA1 : 1 ≤ A.card := by
      rw [Finset.not_disjoint_iff] at hAR
      obtain ⟨x, hx, -⟩ := hAR; exact Finset.card_pos.mpr ⟨x, hx⟩
    have hc : ((V \ A).card : ℝ) ≤ (V.card : ℝ) - 1 := by
      rw [Finset.card_sdiff_of_subset hA]
      have : A.card ≤ V.card := Finset.card_le_card hA
      push_cast [this]; have : (1:ℝ) ≤ A.card := by exact_mod_cast hA1
      linarith
    have h0 : (0:ℝ) ≤ (w : ℝ) * V.card := by positivity
    exact mul_le_mul_of_nonneg_left hc h0
theorem A_nest_general {n : ℕ} {V P R : Finset (Fin n)} (hP : P.Nonempty) (hR : R.Nonempty)
    (hRV : R ⊆ V) {w : ℕ} (hw : 0 < w)
    {g : Finset (Fin n) → ℝ} (hgs : NonmonotoneSubmod.Shared.Submodular g)
    (hg : ∀ S, -1 ≤ g S ∧ g S ≤ (w : ℝ) - 1) :
    NonmonotoneSubmod.Shared.Submodular (fun S => A_nestCore V P R w g (S ∩ V)) ∧
    ∀ S, -1 ≤ A_nestCore V P R w g (S ∩ V) ∧
      A_nestCore V P R w g (S ∩ V) ≤ (w : ℝ) * V.card * ((V.card : ℝ) - 1) := by
  refine ⟨fun S T => ?_, fun S => A_core_range hP hR hRV hg Finset.inter_subset_right⟩
  simp only
  rw [Finset.union_inter_distrib_right, Finset.inter_inter_distrib_right]
  exact A_core_submod hP hw hgs hg Finset.inter_subset_right Finset.inter_subset_right
end SQ
end SFMQueryLower.EmptyMin
namespace SFMQueryLower.EmptyMin
namespace SQ
lemma A_mem_rg {n k : ℕ} (π : OrderedPartition n k) (i : ℕ) (x : Fin n) :
    x ∈ remainingGround π i ↔ ∀ j : Fin k, i ≤ j.val → x ∉ goodBlock π j ∧ x ∉ badBlock π j := by
  unfold remainingGround
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, not_exists, not_and]
  constructor
  · intro h j hj
    have := h j
    rw [if_pos hj] at this
    simpa [Finset.mem_union, not_or] using this
  · intro h j
    split_ifs with hj
    · simpa [Finset.mem_union, not_or] using h j hj
    · simp
lemma A_block_disj {n k : ℕ} (π : OrderedPartition n k) {j l : Fin k} {b c : Bool}
    (h : (j, b) ≠ (l, c)) {x : Fin n} (hx : x ∈ π.val j b) : x ∉ π.val l c := by
  have := π.prop.2.1 (j, b) (l, c) h
  exact Finset.disjoint_left.mp this hx
lemma A_block_sub_rg {n k : ℕ} (π : OrderedPartition n k) {J : Fin k} (b : Bool) {i : ℕ}
    (hJ : J.val < i) : π.val J b ⊆ remainingGround π i := by
  intro x hx
  rw [A_mem_rg]
  intro j hj
  have hne : j ≠ J := by intro h; subst h; omega
  constructor
  · exact A_block_disj π (by intro h; exact hne (Prod.mk.inj h).1.symm) hx
  · exact A_block_disj π (by intro h; exact hne (Prod.mk.inj h).1.symm) hx
lemma A_rg_step {n k : ℕ} (π : OrderedPartition n k) (j : ℕ) (hj : j < k) :
    remainingGround π j =
      remainingGround π (j + 1) \ (goodBlock π ⟨j, hj⟩ ∪ badBlock π ⟨j, hj⟩) := by
  ext x
  rw [Finset.mem_sdiff, A_mem_rg, A_mem_rg]
  simp only [Finset.mem_union, not_or]
  constructor
  · intro h
    exact ⟨fun l hl => h l (by omega), h ⟨j, hj⟩ le_rfl⟩
  · rintro ⟨h1, h2⟩ l hl
    by_cases hl' : l.val = j
    · have : l = ⟨j, hj⟩ := Fin.ext hl'
      subst this; exact h2
    · exact h1 l (by omega)
lemma A_rg_zero {n k : ℕ} (π : OrderedPartition n k) : remainingGround π 0 = ∅ := by
  ext x
  simp only [Finset.notMem_empty, iff_false]
  rw [A_mem_rg]
  intro h
  obtain ⟨j, b, hx⟩ := π.prop.2.2 x
  have := h j (Nat.zero_le _)
  cases b
  · exact this.1 hx
  · exact this.2 hx
lemma A_rg_top {n k : ℕ} (π : OrderedPartition n k) : remainingGround π k = Finset.univ := by
  ext x
  simp only [Finset.mem_univ, iff_true]
  rw [A_mem_rg]
  intro j hj
  exact absurd j.2 (by omega)
lemma A_hardAux_succ {n k : ℕ} (π : OrderedPartition n k) (b : Bool) (j : ℕ) (hj : j < k)
    (S : Finset (Fin n)) :
    ((hardAux π b (j + 1) S : ℤ) : ℝ) =
      A_nestCore (remainingGround π (j + 1)) (goodBlock π ⟨j, hj⟩) (badBlock π ⟨j, hj⟩)
        (layerWeight π j) (fun X => ((hardAux π b j X : ℤ) : ℝ)) (S ∩ remainingGround π (j + 1)) := by
  simp only [hardAux, dif_pos hj]
  unfold A_nestCore
  split_ifs <;> push_cast <;> rfl
theorem A_hard_aux_submod {n k : ℕ} (π : OrderedPartition n k) (b : Bool) :
    ∀ j, j ≤ k →
      NonmonotoneSubmod.Shared.Submodular (fun S => ((hardAux π b j S : ℤ) : ℝ)) ∧
      (∀ S, -1 ≤ ((hardAux π b j S : ℤ) : ℝ) ∧
        ((hardAux π b j S : ℤ) : ℝ) ≤ (layerWeight π j : ℝ) - 1) ∧
      1 ≤ layerWeight π j := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun S T => ?_, fun S => ?_, by simp [layerWeight]⟩
    · simp [hardAux]
    · cases b <;> simp [hardAux, layerWeight]
  | succ j ih =>
    intro hj1
    have hj : j < k := hj1
    obtain ⟨hs, hr, hw⟩ := ih (by omega)
    set V := remainingGround π (j + 1) with hV
    have hP : (goodBlock π ⟨j, hj⟩).Nonempty := π.prop.1 _ _
    have hR : (badBlock π ⟨j, hj⟩).Nonempty := π.prop.1 _ _
    have hRV : badBlock π ⟨j, hj⟩ ⊆ V := A_block_sub_rg π true (by simp)
    have hgen := A_nest_general (V := V) hP hR hRV (by omega : 0 < layerWeight π j) hs hr
    have hVc : 1 ≤ V.card := by
      obtain ⟨x, hx⟩ := hR; exact Finset.card_pos.mpr ⟨x, hRV hx⟩
    have hLW : layerWeight π (j + 1) = layerWeight π j * V.card ^ 2 := rfl
    refine ⟨fun S T => ?_, fun S => ?_, ?_⟩
    · simp only
      rw [A_hardAux_succ π b j hj, A_hardAux_succ π b j hj, A_hardAux_succ π b j hj,
        A_hardAux_succ π b j hj]
      exact hgen.1 S T
    · rw [A_hardAux_succ π b j hj]
      refine ⟨(hgen.2 S).1, (hgen.2 S).2.trans ?_⟩
      rw [hLW]
      push_cast
      have h1 : (1:ℝ) ≤ (layerWeight π j : ℝ) := by exact_mod_cast hw
      have h2 : (1:ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hVc
      nlinarith
    · rw [hLW]
      have : 1 ≤ V.card ^ 2 := Nat.one_le_pow _ _ hVc
      nlinarith
def A_Pstar {n k : ℕ} (π : OrderedPartition n k) (j : ℕ) : Finset (Fin n) :=
  Finset.univ.biUnion (fun l : Fin k => if l.val < j then goodBlock π l else ∅)
lemma A_mem_Pstar {n k : ℕ} (π : OrderedPartition n k) (j : ℕ) (x : Fin n) :
    x ∈ A_Pstar π j ↔ ∃ l : Fin k, l.val < j ∧ x ∈ goodBlock π l := by
  unfold A_Pstar
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨l, hl⟩
    split_ifs at hl with h
    · exact ⟨l, h, hl⟩
    · simp at hl
  · rintro ⟨l, h, hl⟩
    exact ⟨l, by rw [if_pos h]; exact hl⟩
theorem A_hard_aux_vals {n k : ℕ} (π : OrderedPartition n k) :
    ∀ j, j ≤ k →
      (∀ b : Bool, hardAux π b j (A_Pstar π j) = (if b then (1 : ℤ) else 0) - 1) ∧
      (∀ S, S ∩ remainingGround π j ≠ A_Pstar π j →
        hardAux π false j S = hardAux π true j S ∧ 0 ≤ hardAux π true j S) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun b => by simp [hardAux], fun S hS => ?_⟩
    exfalso; apply hS
    rw [A_rg_zero]
    ext x; simp only [Finset.inter_empty, Finset.notMem_empty, false_iff]
    rw [A_mem_Pstar]; rintro ⟨l, hl, -⟩; omega
  | succ j ih =>
    intro hj1
    have hj : j < k := hj1
    obtain ⟨ihv, iho⟩ := ih (by omega)
    set J : Fin k := ⟨j, hj⟩ with hJ
    set V := remainingGround π (j + 1) with hV
    have hPsV : A_Pstar π (j + 1) ⊆ V := by
      intro x hx
      rw [A_mem_Pstar] at hx
      obtain ⟨l, hl, hxl⟩ := hx
      exact A_block_sub_rg π false hl hxl
    have hPsR : Disjoint (A_Pstar π (j + 1)) (badBlock π J) := by
      rw [Finset.disjoint_left]
      intro x hx hxR
      rw [A_mem_Pstar] at hx
      obtain ⟨l, -, hxl⟩ := hx
      exact A_block_disj π (by simp) hxl hxR
    have hPJ : goodBlock π J ⊆ A_Pstar π (j + 1) := by
      intro x hx; rw [A_mem_Pstar]; exact ⟨J, by simp [hJ], hx⟩
    have hdiff : A_Pstar π (j + 1) \ goodBlock π J = A_Pstar π j := by
      ext x
      rw [Finset.mem_sdiff, A_mem_Pstar, A_mem_Pstar]
      constructor
      · rintro ⟨⟨l, hl, hxl⟩, hxJ⟩
        refine ⟨l, ?_, hxl⟩
        by_contra hc
        have : l = J := Fin.ext (by simp [hJ]; omega)
        subst this; exact hxJ hxl
      · rintro ⟨l, hl, hxl⟩
        refine ⟨⟨l, by omega, hxl⟩, ?_⟩
        have hne : l ≠ J := by intro h; rw [h] at hl; simp [hJ] at hl
        exact A_block_disj π (by intro h; exact hne (Prod.mk.inj h).1) hxl
    have hrgj : remainingGround π j = V \ (goodBlock π J ∪ badBlock π J) := A_rg_step π j hj
    have unfoldA : ∀ b S, hardAux π b (j + 1) S =
        (if ¬ Disjoint (S ∩ V) (badBlock π J) then
          (layerWeight π j : ℤ) * V.card * (V \ (S ∩ V)).card
        else if ¬ goodBlock π J ⊆ S ∩ V then (layerWeight π j : ℤ) * (S ∩ V).card
        else hardAux π b j ((S ∩ V) \ goodBlock π J)) := by
      intro b S; simp only [hardAux, dif_pos hj]; rfl
    refine ⟨fun b => ?_, fun S hS => ?_⟩
    · rw [unfoldA, Finset.inter_eq_left.mpr hPsV, if_neg (not_not.mpr hPsR),
        if_neg (not_not.mpr hPJ), hdiff]
      exact ihv b
    · rw [unfoldA, unfoldA]
      by_cases h1 : Disjoint (S ∩ V) (badBlock π J)
      swap
      · rw [if_pos h1, if_pos h1]; exact ⟨rfl, by positivity⟩
      rw [if_neg (not_not.mpr h1), if_neg (not_not.mpr h1)]
      by_cases h2 : goodBlock π J ⊆ S ∩ V
      swap
      · rw [if_pos h2, if_pos h2]; exact ⟨rfl, by positivity⟩
      · rw [if_neg (not_not.mpr h2), if_neg (not_not.mpr h2)]
        apply iho
        have hsub : (S ∩ V) \ goodBlock π J ⊆ remainingGround π j := by
          rw [hrgj]
          intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union, not_or] at hx ⊢
          refine ⟨hx.1.2, hx.2, ?_⟩
          intro hxR
          exact Finset.disjoint_left.mp h1 (Finset.mem_inter.mpr hx.1) hxR
        rw [Finset.inter_eq_left.mpr hsub]
        intro heq
        apply hS
        rw [← hdiff] at heq
        rw [← Finset.sdiff_union_of_subset h2, ← Finset.sdiff_union_of_subset hPJ, heq]
lemma A_dist_eq {n k : ℕ} (π : OrderedPartition n k) : distinguishedSet π = A_Pstar π k := by
  ext x; rw [A_mem_Pstar]
  simp [distinguishedSet]
lemma A_k_pos {n k : ℕ} (hn : 2 ≤ n) (π : OrderedPartition n k) : 0 < k := by
  obtain ⟨j, -, -⟩ := π.prop.2.2 ⟨0, by omega⟩
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
theorem A_hard_submodular {n k : ℕ} (hn : 2 ≤ n) (π : OrderedPartition n k) (b : Bool) :
    NonmonotoneSubmod.Shared.Submodular (hardFunction π b) :=
  (A_hard_aux_submod π b k le_rfl).1
theorem A_hard_dist {n k : ℕ} (hn : 2 ≤ n) (π : OrderedPartition n k) (b : Bool) :
    hardFunction π b (distinguishedSet π) = (if b then (1 : ℝ) else 0) - 1 := by
  unfold hardFunction
  rw [A_dist_eq, (A_hard_aux_vals π k le_rfl).1 b]
  cases b <;> simp
theorem A_hard_off {n k : ℕ} (hn : 2 ≤ n) (π : OrderedPartition n k) (S : Finset (Fin n))
    (hS : S ≠ distinguishedSet π) :
    hardFunction π false S = hardFunction π true S ∧ 0 ≤ hardFunction π true S := by
  have := (A_hard_aux_vals π k le_rfl).2 S (by rw [A_rg_top, Finset.inter_univ, ← A_dist_eq]; exact hS)
  unfold hardFunction
  exact ⟨by rw [this.1], by exact_mod_cast this.2⟩
theorem A_hard_eq_off {n k : ℕ} (hn : 2 ≤ n) (π : OrderedPartition n k) (S : Finset (Fin n))
    (hS : S ≠ distinguishedSet π) : hardFunction π false S = hardFunction π true S :=
  (A_hard_off hn π S hS).1
theorem A_hard_empty {n k : ℕ} (hn : 2 ≤ n) (π : OrderedPartition n k) (b : Bool) :
    hardFunction π b ∅ = 0 := by
  have hk := A_k_pos hn π
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  unfold hardFunction
  have hj : j < j + 1 := by omega
  rw [A_hardAux_succ π b j hj]
  unfold A_nestCore
  rw [Finset.empty_inter, if_neg (not_not.mpr (Finset.disjoint_empty_left _))]
  have hne : ¬ goodBlock π ⟨j, hj⟩ ⊆ ∅ := by
    intro h
    obtain ⟨x, hx⟩ := π.prop.1 ⟨j, hj⟩ false
    exact Finset.notMem_empty x (h hx)
  rw [if_pos hne]; simp
theorem A_hard_least {n k : ℕ} (hn : 2 ≤ n) (π : OrderedPartition n k) (b : Bool) :
    IsLeast (Set.range (hardFunction π b)) ((if b then (1 : ℝ) else 0) - 1) := by
  refine ⟨⟨distinguishedSet π, A_hard_dist hn π b⟩, ?_⟩
  rintro _ ⟨S, rfl⟩
  by_cases hS : S = distinguishedSet π
  · rw [hS, A_hard_dist hn π b]
  · obtain ⟨h1, h2⟩ := A_hard_off hn π S hS
    have : hardFunction π b S = hardFunction π true S := by cases b <;> simp [h1]
    rw [this]
    cases b <;> simp <;> linarith
theorem A_hard_emptymin {n k : ℕ} (hn : 2 ≤ n) (π : OrderedPartition n k) (b : Bool) :
    EmptyMinimizes (hardFunction π b) ↔ b = true := by
  constructor
  · intro h
    by_contra hb
    have h1 := h (distinguishedSet π)
    rw [A_hard_empty hn π b, A_hard_dist hn π b] at h1
    cases b <;> simp at hb h1 <;> linarith
  · rintro rfl S
    rw [A_hard_empty hn π true]
    have := (A_hard_least hn π true).2 ⟨S, rfl⟩
    simpa using this
end SQ
end SFMQueryLower.EmptyMin
namespace SFMQueryLower.EmptyMin
namespace SQ
lemma A_exec_agree {Q R O : Type} (B : OracleStrategy Q R O) (f g : Q → R) :
    ∀ t, (∀ t' < t, ∀ S, issuedQuery B f t' = some S → f S = g S) →
      execution B f t = execution B g t
  | 0, _ => rfl
  | t + 1, h => by
    have ih := A_exec_agree B f g t (fun t' ht' => h t' (by omega))
    rw [execution, execution, ← ih]
    rcases hE : execution B f t with _ | (a | hh)
    · rfl
    · rfl
    · simp only
      rcases hB : B hh with S | a | _
      · simp only
        rw [h t (by omega) S (by simp [issuedQuery, hE, hB])]
      · rfl
      · rfl
lemma A_exec_absorb {Q R O : Type} (B : OracleStrategy Q R O) (f : Q → R) (t : ℕ) (a : O)
    (h : execution B f t = some (.inl a)) : ∀ d, execution B f (t + d) = some (.inl a)
  | 0 => h
  | d + 1 => by
    rw [← add_assoc, execution, A_exec_absorb B f t a h d]
lemma A_returns_unique {Q R O : Type} {B : OracleStrategy Q R O} {f : Q → R} {a a' : O}
    (h : Returns B f a) (h' : Returns B f a') : a = a' := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨t', ht'⟩ := h'
  have e1 := A_exec_absorb B f t a ht (max t t' - t)
  have e2 := A_exec_absorb B f t' a' ht' (max t t' - t')
  rw [Nat.add_sub_cancel' (le_max_left _ _)] at e1
  rw [Nat.add_sub_cancel' (le_max_right _ _)] at e2
  rw [e1] at e2
  simpa using e2
theorem cor24g {n : ℕ} (A : EmptyMinAlgorithm n) (f0 f1 : Finset (Fin n) → ℝ)
    (D : Finset (Fin n) → Prop)
    (hD : ∀ S, ¬ D S → f0 S = f1 S) (h1 : EmptyMinimizes f1) (h0 : ¬ EmptyMinimizes f0)
    (c0 : CorrectOn A (1 / 3) f0) (c1 : CorrectOn A (1 / 3) f1) :
    (1 / 3 : ℝ≥0∞) ≤ A.law {ω | ∃ t S, issuedQuery (A.choose ω) f1 t = some S ∧ D S} := by
  letI := A.seedMeasurable
  haveI := A.probability
  set E := {ω | ∃ t S, issuedQuery (A.choose ω) f1 t = some S ∧ D S} with hEdef
  have hE : MeasurableSet E := by
    have : E = ⋃ t : ℕ, ⋃ S : Finset (Fin n),
        {ω | issuedQuery (A.choose ω) f1 t = some S ∧ D S} := by
      ext ω; simp [hEdef]
    rw [this]
    refine MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun S => ?_
    by_cases hDS : D S
    · simpa [hDS] using A.measurable_issue f1 t S
    · simp [hDS]
  have hsub : Eᶜ ⊆
      {ω | ¬ ∃ b : Bool, Returns (A.choose ω) f0 b ∧ (b = true ↔ EmptyMinimizes f0)} ∪
      {ω | ¬ ∃ b : Bool, Returns (A.choose ω) f1 b ∧ (b = true ↔ EmptyMinimizes f1)} := by
    intro ω hω
    simp only [hEdef, Set.mem_compl_iff, Set.mem_setOf_eq, not_exists, not_and] at hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    obtain ⟨⟨b0, hr0, hb0⟩, ⟨b1, hr1, hb1⟩⟩ := hc
    have hagree : ∀ t, execution (A.choose ω) f1 t = execution (A.choose ω) f0 t := fun t =>
      A_exec_agree _ _ _ t (fun t' _ S hS => (hD S (hω t' S hS)).symm)
    have hr0' : Returns (A.choose ω) f1 b0 := by
      obtain ⟨t, ht⟩ := hr0; exact ⟨t, by rw [hagree]; exact ht⟩
    have := A_returns_unique hr0' hr1
    subst this
    exact h0 (hb0.mp (hb1.mpr h1))
  have h2 : A.law Eᶜ ≤ 1 / 3 + 1 / 3 :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add c0 c1))
  have h3 := measure_add_measure_compl (μ := A.law) hE
  rw [measure_univ] at h3
  have h4 : (1 / 3 : ℝ≥0∞) + (1 / 3 + 1 / 3) ≤ A.law E + (1 / 3 + 1 / 3) :=
    calc (1 / 3 : ℝ≥0∞) + (1 / 3 + 1 / 3) = 1 := by
          rw [← add_assoc]; exact ENNReal.add_thirds 1
      _ = A.law E + A.law Eᶜ := h3.symm
      _ ≤ A.law E + (1 / 3 + 1 / 3) := by gcongr
  exact ENNReal.le_of_add_le_add_right (by simp) h4
end SQ
end SFMQueryLower.EmptyMin
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.deprecated false
open scoped ENNReal
open MeasureTheory
namespace SFMQueryLower.EmptyMin
namespace SQ
theorem G_meas_issue {n : ℕ} (A : EmptyMinAlgorithm n) (f : Finset (Fin n) → ℝ)
    (p : Finset (Fin n) → Prop) (t : ℕ) :
    @MeasurableSet A.Seed A.seedMeasurable
      {ω | ∃ S, issuedQuery (A.choose ω) f t = some S ∧ p S} := by
  classical
  letI : MeasurableSpace A.Seed := A.seedMeasurable
  have : {ω | ∃ S, issuedQuery (A.choose ω) f t = some S ∧ p S} =
      ⋃ S : Finset (Fin n), (if p S then {ω | issuedQuery (A.choose ω) f t = some S} else ∅) := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨S, h1, h2⟩; exact ⟨S, by simp [h2, h1]⟩
    · rintro ⟨S, hS⟩
      by_cases h : p S
      · simp only [h, if_true, Set.mem_setOf_eq] at hS; exact ⟨S, hS, h⟩
      · simp [h] at hS
  rw [this]
  refine MeasurableSet.iUnion fun S => ?_
  split_ifs
  · exact A.measurable_issue f t S
  · exact MeasurableSet.empty
theorem G_queryCount_eq {n : ℕ} (A : EmptyMinAlgorithm n) (f : Finset (Fin n) → ℝ)
    (p : Finset (Fin n) → Prop) (ω : A.Seed) :
    queryCount (A.choose ω) f p = ∑' t : ℕ,
      Set.indicator {ω | ∃ S, issuedQuery (A.choose ω) f t = some S ∧ p S} (fun _ => (1 : ℝ≥0∞)) ω := by
  classical
  unfold queryCount
  congr 1; funext t
  simp only [Set.indicator, Set.mem_setOf_eq]
theorem G_markov {n : ℕ} (A : EmptyMinAlgorithm n) (f : Finset (Fin n) → ℝ)
    (p : Finset (Fin n) → Prop) (q : ℝ≥0∞) :
    q * A.law {ω | q ≤ queryCount (A.choose ω) f p} ≤ expectedCount A f p := by
  classical
  letI : MeasurableSpace A.Seed := A.seedMeasurable
  have hm : ∀ t, Measurable (Set.indicator {ω | ∃ S, issuedQuery (A.choose ω) f t = some S ∧ p S}
      (fun _ => (1 : ℝ≥0∞))) := fun t => measurable_const.indicator (G_meas_issue A f p t)
  have hfun : (fun ω => queryCount (A.choose ω) f p) = fun ω => ∑' t : ℕ,
      Set.indicator {ω | ∃ S, issuedQuery (A.choose ω) f t = some S ∧ p S} (fun _ => (1 : ℝ≥0∞)) ω :=
    funext (G_queryCount_eq A f p)
  have hmeas : Measurable (fun ω => queryCount (A.choose ω) f p) := by
    rw [hfun]; exact Measurable.ennreal_tsum hm
  calc q * A.law {ω | q ≤ queryCount (A.choose ω) f p}
      ≤ ∫⁻ ω, queryCount (A.choose ω) f p ∂A.law := mul_meas_ge_le_lintegral₀ hmeas.aemeasurable q
    _ = expectedCount A f p := by
      rw [hfun, lintegral_tsum (fun t => (hm t).aemeasurable)]
      unfold expectedCount
      congr 1; funext t
      rw [lintegral_indicator_const (G_meas_issue A f p t), one_mul]
theorem G_sum_le {n : ℕ} (A : EmptyMinAlgorithm n) (f : Finset (Fin n) → ℝ)
    (g : Finset (Fin n) → ℕ) (s : Finset ℕ) :
    ∑ i ∈ s, expectedCount A f (fun S => g S = i) ≤ expectedCount A f (fun _ => True) := by
  classical
  letI : MeasurableSpace A.Seed := A.seedMeasurable
  unfold expectedCount
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine ENNReal.tsum_le_tsum fun t => ?_
  rw [← measure_biUnion_finset]
  · apply measure_mono
    intro ω hω
    simp only [Set.mem_iUnion, Set.mem_setOf_eq] at hω ⊢
    obtain ⟨i, _, S, h1, _⟩ := hω
    exact ⟨S, h1, trivial⟩
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro ω ⟨S, h1, h2⟩ ⟨S', h1', h2'⟩
    rw [h1] at h1'; cases h1'
    exact hij (h2.symm.trans h2')
  · intro i _; exact G_meas_issue A f _ t
end SQ
end SFMQueryLower.EmptyMin
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.deprecated false
open scoped ENNReal
open MeasureTheory
namespace SFMQueryLower.EmptyMin
namespace SQ
theorem G_stop_dist {n k : ℕ} (π : OrderedPartition n k) : stopLayer π (distinguishedSet π) = 0 := by
  unfold stopLayer
  apply le_antisymm _ (Nat.zero_le _)
  apply Finset.sup_le
  intro j _
  rw [if_pos]
  refine ⟨?_, ?_⟩
  · unfold distinguishedSet
    rw [Finset.disjoint_biUnion_left]
    intro j' _
    exact π.2.2.1 (j', false) (j, true) (by simp)
  · intro x hx
    unfold distinguishedSet
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hx⟩
theorem G_exists_equal (k : ℕ) (hk : 1 ≤ k) : Nonempty (EqualPartition k) := by
  classical
  have hc : Fintype.card (Fin k × (Bool × Fin k)) = 2 * k ^ 2 := by
    simp [Fintype.card_prod]; ring
  let e := Fintype.equivFinOfCardEq hc
  let B : Fin k → Bool → Finset (Fin (2 * k ^ 2)) := fun j b =>
    Finset.univ.image (fun z : Fin k => e (j, b, z))
  have hinj : ∀ j b, Function.Injective (fun z : Fin k => e (j, b, z)) := by
    intro j b z z' h
    have := e.injective h
    simpa using this
  have hcard : ∀ j b, (B j b).card = k := by
    intro j b
    simp only [B]
    rw [Finset.card_image_of_injective _ (hinj j b)]
    simp
  have hP : IsOrderedPartition B := by
    refine ⟨?_, ?_, ?_⟩
    · intro j b
      rw [← Finset.card_pos, hcard]; omega
    · rintro ⟨j, b⟩ ⟨j', b'⟩ hne
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [B, Finset.mem_image, Finset.mem_univ, true_and] at hx hx'
      obtain ⟨z, rfl⟩ := hx
      obtain ⟨z', hz'⟩ := hx'
      have := e.injective hz'
      simp only [Prod.mk.injEq] at this
      exact hne (by simp [this.1, this.2.1])
    · intro x
      refine ⟨(e.symm x).1, (e.symm x).2.1, ?_⟩
      simp only [B, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨(e.symm x).2.2, by simp⟩
  exact ⟨⟨⟨B, hP⟩, fun j => ⟨hcard j false, hcard j true⟩⟩⟩
open Classical in
theorem G_meas_Z {n : ℕ} (A : EmptyMinAlgorithm n) (f : Finset (Fin n) → ℝ)
    (P P' : Finset (Fin n) → Prop) (q : ℕ) :
    @MeasurableSet A.Seed A.seedMeasurable
      {ω | ∃ s S, issuedQuery (A.choose ω) f s = some S ∧ P S ∧
        ((Finset.range s).filter (fun s' => ∃ S', issuedQuery (A.choose ω) f s' = some S' ∧
          P' S')).card < q} := by
  classical
  letI : MeasurableSpace A.Seed := A.seedMeasurable
  have : {ω | ∃ s S, issuedQuery (A.choose ω) f s = some S ∧ P S ∧
        ((Finset.range s).filter (fun s' => ∃ S', issuedQuery (A.choose ω) f s' = some S' ∧
          P' S')).card < q} =
      ⋃ s : ℕ, ({ω | ∃ S, issuedQuery (A.choose ω) f s = some S ∧ P S} ∩
        (fun ω => ∑ s' ∈ Finset.range s,
          Set.indicator {ω | ∃ S', issuedQuery (A.choose ω) f s' = some S' ∧ P' S'}
            (fun _ => (1 : ℕ)) ω) ⁻¹' {x | x < q}) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
    have hsum : ∀ s, ∑ s' ∈ Finset.range s,
          Set.indicator {ω | ∃ S', issuedQuery (A.choose ω) f s' = some S' ∧ P' S'}
            (fun _ => (1 : ℕ)) ω =
        ((Finset.range s).filter (fun s' => ∃ S', issuedQuery (A.choose ω) f s' = some S' ∧
          P' S')).card := by
      intro s
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl (fun _ _ => by simp [Set.indicator])
    simp only [hsum]
    constructor
    · rintro ⟨s, S, h1, h2, h3⟩; exact ⟨s, ⟨S, h1, h2⟩, h3⟩
    · rintro ⟨s, ⟨S, h1, h2⟩, h3⟩; exact ⟨s, S, h1, h2, h3⟩
  rw [this]
  refine MeasurableSet.iUnion fun s => (G_meas_issue A f P s).inter ?_
  have hm : Measurable (fun ω => ∑ s' ∈ Finset.range s,
          Set.indicator {ω | ∃ S', issuedQuery (A.choose ω) f s' = some S' ∧ P' S'}
            (fun _ => (1 : ℕ)) ω) :=
    Finset.measurable_sum _ fun s' _ => measurable_const.indicator (G_meas_issue A f P' s')
  exact hm (MeasurableSet.of_discrete)
end SQ
end SFMQueryLower.EmptyMin
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.deprecated false
open scoped ENNReal
open MeasureTheory
namespace SFMQueryLower.EmptyMin
namespace SQ
theorem G_uavg_mono {α : Type} [Fintype α] {f g : α → ℝ≥0∞} (h : ∀ x, f x ≤ g x) :
    uniformAverage f ≤ uniformAverage g := by
  unfold uniformAverage
  exact ENNReal.div_le_div_right (Finset.sum_le_sum fun x _ => h x) _
open Classical in
theorem G_pointwise {n k : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k)
    (ρ : Finset (Fin n) → Finset (Fin (2 * k ^ 2)))
    (A0 : OracleStrategy (Finset (Fin n)) ℝ Bool) (q : ℕ) (hq : q = layerBudget k)
    (hpass : ∀ o : Fin k → Bool → Finset (Fin (2 * k ^ 2)),
      passingProbability (k := k) (simStrategy A0 (fun S => outF i o (ρ S))
        (fun S => trF i (2 * k * i) o (ρ S)) (fun S r => ansF i o (ρ S) r)) ≤ 1 / 6) :
    uniformAverage (fun π : EqualPartition k =>
      if (∃ s S, issuedQuery A0 (fun S => hardFunction π.val true (ρ S)) s = some S ∧
          stopLayer π.val (ρ S) < i ∧
          ((Finset.range s).filter (fun s' => ∃ S', issuedQuery A0
            (fun S => hardFunction π.val true (ρ S)) s' = some S' ∧
            stopLayer π.val (ρ S') = i)).card < q) then (1 : ℝ≥0∞) else 0) ≤ 1 / 6 := by
  let G : (Fin k → Bool → Finset (Fin (2 * k ^ 2))) →
      Finset (Fin (2 * k * i)) × Finset (Fin (2 * k * i)) → ℝ≥0∞ := fun o P =>
    if h : Disjoint P.1 P.2 ∧ P.1.card = k ∧ P.2.card = k then
      (if PassesWithin (simStrategy A0 (fun S => outF i o (ρ S))
        (fun S => trF i (2 * k * i) o (ρ S)) (fun S r => ansF i o (ρ S) r)) ⟨P, h⟩ q
        then 1 else 0)
    else 0
  refine le_trans (G_uavg_mono (g := fun π : EqualPartition k =>
    G (outerData π.val i) (pairOf π i)) ?_) ?_
  · intro π
    split_ifs with hZ
    · have hv := pairOf_valid π i hi1 hik
      simp only [G, dif_pos hv]
      rw [if_pos]
      let X : LayerPair (2 * k * i) k := ⟨pairOf π i, hv⟩
      have hspec := outer_spec π i hi1 hik X rfl
      apply sim_passes A0 (fun S => hardFunction π.val true (ρ S))
      · intro S v hv'
        exact (hspec (ρ S)).1 v hv'
      · intro S h1 h2
        exact (hspec (ρ S)).2.1 h1 h2
      · obtain ⟨s, S, h1, h2, h3⟩ := hZ
        refine ⟨s, S, h1, ((hspec (ρ S)).2.2.2.1 h2).1, ((hspec (ρ S)).2.2.2.1 h2).2, ?_⟩
        refine lt_of_le_of_lt (le_of_eq ?_) h3
        congr 1
        apply Finset.filter_congr
        intro s' _
        refine exists_congr fun S' => and_congr Iff.rfl ?_
        exact ((hspec (ρ S')).2.2.1).symm
    · exact bot_le
  · apply avg_le i hi1 hik G (1 / 6)
    intro o
    refine le_trans (le_of_eq ?_) (hpass o)
    unfold passingProbability
    congr 1
    funext X
    simp only [G, dif_pos X.2]
    subst hq
    rfl
end SQ
end SFMQueryLower.EmptyMin
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.deprecated false
open scoped ENNReal
open MeasureTheory
namespace SFMQueryLower.EmptyMin
namespace SQ
theorem G_small_K : ∃ K : ℕ, 2 ≤ K ∧ ∀ k : ℕ, K ≤ k → ∀ m : ℕ, k ^ 2 ≤ m →
    ∀ B : OracleStrategy (Finset (Fin m)) (Fin 3) Bool,
      passingProbability (k := k) B ≤ 1 / 6 := by
  obtain ⟨a, ha, K0, hK0, h31⟩ := lemma_3_1
  refine ⟨max K0 ⌈(3 / a) ^ 2⌉₊, le_trans hK0 (le_max_left _ _), ?_⟩
  intro k hk m hm B
  refine le_trans (h31 k (le_trans (le_max_left _ _) hk) m hm B) ?_
  have hk1 : ((3 / a) ^ 2 : ℝ) ≤ k := by
    have := le_trans (le_max_right _ _) hk
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
  have hsq : 3 / a ≤ Real.sqrt k := by
    rw [show (3 / a) = Real.sqrt ((3 / a) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hk1
  have h3 : 3 ≤ a * Real.sqrt k := by
    have := mul_le_mul_of_nonneg_left hsq ha.le
    rwa [mul_div_cancel₀ _ ha.ne'] at this
  have hp : (2 : ℝ) ^ (-a * Real.sqrt k) ≤ 1 / 6 := by
    calc (2 : ℝ) ^ (-a * Real.sqrt k) ≤ (2 : ℝ) ^ (-3 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num); linarith
      _ ≤ 1 / 6 := by
          rw [Real.rpow_neg (by norm_num)]
          norm_num
  calc ENNReal.ofReal ((2 : ℝ) ^ (-a * Real.sqrt k)) ≤ ENNReal.ofReal (1 / 6) :=
        ENNReal.ofReal_le_ofReal hp
    _ = 1 / 6 := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
theorem G_arith (N Z L : ℝ≥0∞) (hN : N ≠ ⊤) (h1 : N / 3 ≤ Z + L) (hZ : Z ≤ N / 6) :
    N / 6 ≤ L := by
  have h2 : N / 3 = N / 6 + N / 6 := by
    rw [← ENNReal.add_div]
    rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    ring
  rw [h2] at h1
  have h3 : N / 6 + N / 6 ≤ N / 6 + L := le_trans h1 (add_le_add_left hZ L)
  exact (ENNReal.add_le_add_iff_left (ENNReal.div_ne_top hN (by norm_num))).1 h3
open Classical in
theorem G32 : ∃ K : ℕ, 2 ≤ K ∧ ∀ k : ℕ, K ≤ k → ∀ n : ℕ,
    ∀ ρ : Finset (Fin n) → Finset (Fin (2 * k ^ 2)), ρ ∅ = ∅ → (∀ U, ∃ S, ρ S = U) →
    ∀ A : EmptyMinAlgorithm n,
      (∀ π : EqualPartition k, ∀ b, CorrectOn A (1 / 3) (fun S => hardFunction π.val b (ρ S))) →
    ∀ i, 1 ≤ i → k ≤ 2 * i → i ≤ k →
      (layerBudget k : ℝ≥0∞) / 6 ≤ uniformAverage (fun π : EqualPartition k =>
        expectedCount A (fun S => hardFunction π.val true (ρ S))
          (fun S => stopLayer π.val (ρ S) = i)) := by
  obtain ⟨K, hK2, hK⟩ := G_small_K
  refine ⟨K, hK2, ?_⟩
  intro k hk n ρ hρ0 hρs A hA i hi1 hki hik
  letI : MeasurableSpace A.Seed := A.seedMeasurable
  haveI : IsProbabilityMeasure A.law := A.probability
  set q := layerBudget k with hq
  have hk1 : 1 ≤ k := le_trans hi1 hik
  have hn2 : 2 ≤ 2 * k ^ 2 := by nlinarith
  let F : EqualPartition k → Finset (Fin n) → ℝ := fun π S => hardFunction π.val true (ρ S)
  let Qs : EqualPartition k → Set A.Seed := fun π =>
    {ω | ∃ t S, issuedQuery (A.choose ω) (F π) t = some S ∧ ρ S = distinguishedSet π.val}
  let Zs : EqualPartition k → Set A.Seed := fun π =>
    {ω | ∃ s S, issuedQuery (A.choose ω) (F π) s = some S ∧ stopLayer π.val (ρ S) < i ∧
        ((Finset.range s).filter (fun s' => ∃ S', issuedQuery (A.choose ω) (F π) s' = some S' ∧
          stopLayer π.val (ρ S') = i)).card < q}
  let Ls : EqualPartition k → Set A.Seed := fun π =>
    {ω | (q : ℝ≥0∞) ≤ queryCount (A.choose ω) (F π) (fun S => stopLayer π.val (ρ S) = i)}
  have hQ : ∀ π, (1 / 3 : ℝ≥0∞) ≤ A.law (Qs π) := by
    intro π
    apply cor24g A (fun S => hardFunction π.val false (ρ S)) (F π)
      (fun S => ρ S = distinguishedSet π.val)
    · intro S hS; exact A_hard_eq_off hn2 π.val (ρ S) hS
    · intro S
      show hardFunction π.val true (ρ ∅) ≤ hardFunction π.val true (ρ S)
      rw [hρ0]; exact (A_hard_emptymin hn2 π.val true).2 rfl (ρ S)
    · intro hEM
      have : EmptyMinimizes (hardFunction π.val false) := by
        intro U
        obtain ⟨S, rfl⟩ := hρs U
        have := hEM S
        simp only [hρ0] at this
        exact this
      exact absurd ((A_hard_emptymin hn2 π.val false).1 this) (by simp)
    · exact hA π false
    · exact hA π true
  have hsplit : ∀ π, A.law (Qs π) ≤ A.law (Zs π) + A.law (Ls π) := by
    intro π
    refine le_trans (measure_mono ?_) (measure_union_le _ _)
    intro ω hω
    obtain ⟨t, S, h1, h2⟩ := hω
    by_cases hc : ((Finset.range t).filter (fun s' => ∃ S', issuedQuery (A.choose ω) (F π) s' =
        some S' ∧ stopLayer π.val (ρ S') = i)).card < q
    · left
      refine ⟨t, S, h1, ?_, hc⟩
      rw [h2, G_stop_dist]; exact hi1
    · right
      show (q : ℝ≥0∞) ≤ queryCount (A.choose ω) (F π) (fun S => stopLayer π.val (ρ S) = i)
      push Not at hc
      unfold queryCount
      refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.range t))
      refine le_trans (le_of_le_of_eq (Nat.cast_le.2 hc) (Finset.natCast_card_filter _ _)) ?_
      exact le_of_eq (Finset.sum_congr rfl fun _ _ => by congr 1)
  have hZsum : ∑ π, A.law (Zs π) ≤ (Fintype.card (EqualPartition k) : ℝ≥0∞) / 6 := by
    have hmeas : ∀ π, MeasurableSet (Zs π) := fun π => by
      convert G_meas_Z A (F π) (fun S => stopLayer π.val (ρ S) < i)
        (fun S => stopLayer π.val (ρ S) = i) q
    calc ∑ π, A.law (Zs π) = ∑ π, ∫⁻ ω, (Zs π).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂A.law := by
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [lintegral_indicator_const (hmeas π), one_mul]
      _ = ∫⁻ ω, ∑ π, (Zs π).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂A.law := by
          rw [lintegral_finsetSum]
          intro π _; exact measurable_const.indicator (hmeas π)
      _ ≤ ∫⁻ _, (Fintype.card (EqualPartition k) : ℝ≥0∞) / 6 ∂A.law := by
          refine lintegral_mono fun ω => ?_
          have hpw := G_pointwise i hi1 hik ρ (A.choose ω) q hq (fun o =>
            hK k hk (2 * k * i) (by nlinarith) _)
          unfold uniformAverage at hpw
          have hc0 : (Fintype.card (EqualPartition k) : ℝ≥0∞) ≠ 0 := by
            have := G_exists_equal k hk1
            exact_mod_cast Fintype.card_ne_zero
          have hcT : (Fintype.card (EqualPartition k) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
          rw [ENNReal.div_le_iff hc0 hcT] at hpw
          calc ∑ π, (Zs π).indicator (fun _ => (1 : ℝ≥0∞)) ω
              = ∑ π : EqualPartition k, (if (∃ s S, issuedQuery (A.choose ω) (F π) s = some S ∧
                  stopLayer π.val (ρ S) < i ∧
                  ((Finset.range s).filter (fun s' => ∃ S', issuedQuery (A.choose ω) (F π) s' =
                    some S' ∧ stopLayer π.val (ρ S') = i)).card < q) then (1 : ℝ≥0∞) else 0) := by
                refine Finset.sum_congr rfl fun π _ => ?_
                simp only [Set.indicator, Zs, Set.mem_setOf_eq]
            _ ≤ 1 / 6 * (Fintype.card (EqualPartition k) : ℝ≥0∞) := hpw
            _ = (Fintype.card (EqualPartition k) : ℝ≥0∞) / 6 := by
                rw [mul_comm]; exact mul_one_div _ _
      _ = (Fintype.card (EqualPartition k) : ℝ≥0∞) / 6 := by
          rw [lintegral_const, measure_univ, mul_one]
  set N := (Fintype.card (EqualPartition k) : ℝ≥0∞) with hN
  have hc0 : N ≠ 0 := by
    have := G_exists_equal k hk1
    rw [hN]; exact_mod_cast Fintype.card_ne_zero
  have hcT : N ≠ ⊤ := ENNReal.natCast_ne_top _
  have hLsum : N / 6 ≤ ∑ π, A.law (Ls π) := by
    have h1 : N / 3 ≤ ∑ π, A.law (Zs π) + ∑ π, A.law (Ls π) := by
      calc N / 3 = ∑ _π : EqualPartition k, (1 / 3 : ℝ≥0∞) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN, div_eq_mul_inv, one_div]
        _ ≤ ∑ π, (A.law (Zs π) + A.law (Ls π)) :=
            Finset.sum_le_sum fun π _ => le_trans (hQ π) (hsplit π)
        _ = _ := Finset.sum_add_distrib
    exact G_arith _ _ _ hcT h1 hZsum
  have hE : ∀ π, (q : ℝ≥0∞) * A.law (Ls π) ≤
      expectedCount A (F π) (fun S => stopLayer π.val (ρ S) = i) := fun π =>
    G_markov A (F π) _ q
  unfold uniformAverage
  rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hcT)]
  calc (q : ℝ≥0∞) / 6 * N = q * (N / 6) := by
        rw [mul_comm, mul_div_assoc', mul_comm, ← mul_div_assoc]
    _ ≤ q * ∑ π, A.law (Ls π) := mul_le_mul_right hLsum _
    _ = ∑ π, (q : ℝ≥0∞) * A.law (Ls π) := Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum fun π _ => hE π
end SQ
end SFMQueryLower.EmptyMin
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.deprecated false
open scoped ENNReal
open MeasureTheory
namespace SFMQueryLower.EmptyMin
namespace SQ
theorem G_log_ge_one (x : ℝ) (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_three]
theorem G_floor_ge (x : ℝ) : x - 1 ≤ (⌊x⌋₊ : ℝ) := by
  have := Nat.lt_floor_add_one x
  linarith
theorem G_num (n r : ℕ) (hr : 16 ≤ r) (hn : n ≤ 8 * (r + 1) ^ 2) :
    (1 / 1000 : ℝ) * n * Real.log n ≤
      ((r + 1 : ℕ) : ℝ) * (layerBudget (2 * r) : ℝ) / 6 := by
  have hr' : (16 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog1 : 1 ≤ Real.log r := G_log_ge_one r (by linarith)
  have hq : (2 * r : ℝ) * Real.log (2 * r) / 4 - 1 ≤ (layerBudget (2 * r) : ℝ) := by
    unfold layerBudget; push_cast; exact G_floor_ge _
  have hl2 : Real.log r ≤ Real.log (2 * r) := Real.log_le_log (by linarith) (by linarith)
  have hq2 : (r : ℝ) * Real.log r / 4 ≤ (layerBudget (2 * r) : ℝ) := by
    have : (r : ℝ) * Real.log r ≤ (r : ℝ) * Real.log (2 * r) :=
      mul_le_mul_of_nonneg_left hl2 (by linarith)
    nlinarith
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp only [Nat.cast_zero, mul_zero, zero_mul]; positivity
  have hnR : (n : ℝ) ≤ 8 * ((r : ℝ) + 1) ^ 2 := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
  have hcube : (n : ℝ) ≤ (r : ℝ) ^ 3 := by nlinarith
  have hlogn : Real.log n ≤ 3 * Real.log r := by
    calc Real.log n ≤ Real.log ((r : ℝ) ^ 3) := Real.log_le_log (by linarith) hcube
      _ = 3 * Real.log r := by rw [Real.log_pow]; push_cast; ring
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  push_cast
  have h1 : (1 / 1000 : ℝ) * n * Real.log n ≤ (1 / 1000) * (8 * ((r : ℝ) + 1) ^ 2) * (3 * Real.log r) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hnR (by norm_num)) hlogn hlogn0 (by positivity)
  have h2 : ((r : ℝ) + 1) * ((r : ℝ) * Real.log r / 4) / 6 ≤ ((r : ℝ) + 1) * (layerBudget (2 * r) : ℝ) / 6 := by
    have := mul_le_mul_of_nonneg_left hq2 (by positivity : (0 : ℝ) ≤ (r : ℝ) + 1)
    linarith
  refine le_trans h1 (le_trans ?_ h2)
  have hL : 0 ≤ Real.log r := by linarith
  have : (1 / 1000 : ℝ) * (8 * ((r : ℝ) + 1) ^ 2) * (3 * Real.log r) =
      ((r : ℝ) + 1) * Real.log r * (24 * ((r : ℝ) + 1) / 1000) := by ring
  rw [this]
  have : ((r : ℝ) + 1) * ((r : ℝ) * Real.log r / 4) / 6 = ((r : ℝ) + 1) * Real.log r * ((r : ℝ) / 24) := by ring
  rw [this]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith
theorem G_op : ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    ∀ A : EmptyMinAlgorithm n, SolvesEmptyMin A (1 / 3) →
      ∃ f : Finset (Fin n) → ℝ, NonmonotoneSubmod.Shared.Submodular f ∧
        ENNReal.ofReal ((1 / 1000 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) ≤ expectedQueries A f := by
  classical
  obtain ⟨K, hK2, hK⟩ := G32
  set R0 := max K 16 with hR0
  refine ⟨8 * R0 ^ 2, by nlinarith [le_max_right K 16], ?_⟩
  intro n hn A hA
  set r := Nat.sqrt (n / 8) with hr
  set k := 2 * r with hk
  have hrR : R0 ≤ r := by
    rw [hr, Nat.le_sqrt]
    have : R0 * R0 ≤ n / 8 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]; nlinarith
    exact this
  have hr16 : 16 ≤ r := le_trans (le_max_right _ _) hrR
  have hkK : K ≤ k := by have := le_trans (le_max_left K 16) hrR; omega
  have hm : 2 * k ^ 2 ≤ n := by
    have h1 := Nat.sqrt_le' (n / 8)
    rw [← hr] at h1
    have h2 : 8 * (n / 8) ≤ n := Nat.mul_div_le n 8
    rw [hk]; nlinarith
  have hnr : n ≤ 8 * (r + 1) ^ 2 := by
    have h1 := Nat.lt_succ_sqrt' (n / 8)
    rw [← hr] at h1
    have h2 : n < 8 * (n / 8 + 1) := by omega
    nlinarith
  let ρ : Finset (Fin n) → Finset (Fin (2 * k ^ 2)) := fun S =>
    Finset.univ.filter (fun x => Fin.castLE hm x ∈ S)
  have hρ0 : ρ ∅ = ∅ := by ext x; simp [ρ]
  have hρs : ∀ U, ∃ S, ρ S = U := by
    intro U
    refine ⟨U.map (Fin.castLEEmb hm), ?_⟩
    ext x; simp [ρ]
  have hρu : ∀ S T, ρ (S ∪ T) = ρ S ∪ ρ T := by
    intro S T; ext x; simp [ρ]
  have hρi : ∀ S T, ρ (S ∩ T) = ρ S ∩ ρ T := by
    intro S T; ext x; simp [ρ]
  have hn2 : 2 ≤ 2 * k ^ 2 := by nlinarith
  have hsub : ∀ (π : EqualPartition k) (b : Bool),
      NonmonotoneSubmod.Shared.Submodular (fun S => hardFunction π.val b (ρ S)) := by
    intro π b S T
    show hardFunction π.val b (ρ (S ∪ T)) + hardFunction π.val b (ρ (S ∩ T)) ≤
      hardFunction π.val b (ρ S) + hardFunction π.val b (ρ T)
    rw [hρu, hρi]
    exact A_hard_submodular hn2 π.val b (ρ S) (ρ T)
  have hcorr : ∀ (π : EqualPartition k) (b : Bool),
      CorrectOn A (1 / 3) (fun S => hardFunction π.val b (ρ S)) := fun π b => hA _ (hsub π b)
  have hlayer : ∀ i ∈ Finset.Icc r k, (layerBudget k : ℝ≥0∞) / 6 ≤
      uniformAverage (fun π : EqualPartition k =>
        expectedCount A (fun S => hardFunction π.val true (ρ S))
          (fun S => stopLayer π.val (ρ S) = i)) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact hK k hkK n ρ hρ0 hρs A hcorr i (by omega) (by omega) hi.2
  have hsum : ∑ i ∈ Finset.Icc r k, (layerBudget k : ℝ≥0∞) / 6 ≤
      uniformAverage (fun π : EqualPartition k =>
        expectedQueries A (fun S => hardFunction π.val true (ρ S))) := by
    refine le_trans (Finset.sum_le_sum hlayer) ?_
    simp only [uniformAverage, div_eq_mul_inv, ← Finset.sum_mul]
    rw [Finset.sum_comm]
    refine mul_le_mul_left (Finset.sum_le_sum fun π _ => ?_) _
    exact G_sum_le A _ (fun S => stopLayer π.val (ρ S)) _
  have hcard : (Finset.Icc r k).card = r + 1 := by rw [Nat.card_Icc]; omega
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum
  have hne : Nonempty (EqualPartition k) := G_exists_equal k (by omega)
  have hN0 : (Fintype.card (EqualPartition k) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hNT : (Fintype.card (EqualPartition k) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  obtain ⟨π, -, hπ⟩ := ENNReal.exists_le_of_sum_le (s := Finset.univ) Finset.univ_nonempty
    (f := fun _ : EqualPartition k => uniformAverage (fun π : EqualPartition k =>
        expectedQueries A (fun S => hardFunction π.val true (ρ S))))
    (g := fun π : EqualPartition k => expectedQueries A (fun S => hardFunction π.val true (ρ S))) (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      unfold uniformAverage
      rw [ENNReal.mul_div_cancel hN0 hNT])
  refine ⟨fun S => hardFunction π.val true (ρ S), hsub π true, ?_⟩
  refine le_trans ?_ (le_trans hsum hπ)
  have hnum := G_num n r hr16 hnr
  refine le_trans (ENNReal.ofReal_le_ofReal hnum) (le_of_eq ?_)
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, mul_div_assoc]
theorem G_main :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ n : ℕ, N ≤ n →
        ENNReal.ofReal (c * (n : ℝ) * Real.log (n : ℝ)) ≤ randomizedComplexity n (1 / 3) ∧
        ∀ A : EmptyMinAlgorithm n, SolvesEmptyMin A (1 / 3) →
          ∃ f : Finset (Fin n) → ℝ, NonmonotoneSubmod.Shared.Submodular f ∧
            ENNReal.ofReal (c * (n : ℝ) * Real.log (n : ℝ)) ≤ expectedQueries A f := by
  obtain ⟨N, hN2, hop⟩ := G_op
  refine ⟨1 / 1000, by norm_num, N, hN2, fun n hn => ⟨?_, hop n hn⟩⟩
  unfold randomizedComplexity
  apply le_sInf
  rintro q ⟨A, hA, rfl⟩
  obtain ⟨f, hf, hle⟩ := hop n hn A hA
  exact le_trans hle (le_iSup_of_le ⟨f, hf⟩ le_rfl)
end SQ
end SFMQueryLower.EmptyMin
set_option autoImplicit false
open scoped ENNReal
namespace SFMQueryLower.EmptyMin
namespace SQ
theorem G_num32 (k : ℕ) (hk : 8 ≤ k) :
    (1 / 216 : ℝ) * Real.sqrt (2 * (k : ℝ) ^ 2) * Real.log (2 * (k : ℝ) ^ 2) ≤
      (layerBudget k : ℝ) / 6 := by
  have hk' : (8 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog1 : 1 ≤ Real.log k := G_log_ge_one k (by linarith)
  have hq : (k : ℝ) * Real.log k / 4 - 1 ≤ (layerBudget k : ℝ) := by
    unfold layerBudget; exact G_floor_ge _
  have hs : Real.sqrt (2 * (k : ℝ) ^ 2) ≤ 3 / 2 * k := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hl : Real.log (2 * (k : ℝ) ^ 2) ≤ 3 * Real.log k := by
    calc Real.log (2 * (k : ℝ) ^ 2) ≤ Real.log ((k : ℝ) ^ 3) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ = 3 * Real.log k := by rw [Real.log_pow]; push_cast; ring
  have hl0 : 0 ≤ Real.log (2 * (k : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
  calc (1 / 216 : ℝ) * Real.sqrt (2 * (k : ℝ) ^ 2) * Real.log (2 * (k : ℝ) ^ 2)
      ≤ (1 / 216 : ℝ) * (3 / 2 * k) * (3 * Real.log k) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) hl hl0 (by positivity)
    _ ≤ (layerBudget k : ℝ) / 6 := by nlinarith
theorem G_lemma_3_2 :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, 2 ≤ K ∧
      ∀ k : ℕ, K ≤ k → Even k →
      ∀ A : EmptyMinAlgorithm (2 * k ^ 2),
        (∀ π : EqualPartition k, ∀ b : Bool,
          CorrectOn A (1 / 3) (hardFunction π.val b)) →
        ∀ i : ℕ, k / 2 ≤ i → i ≤ k →
          ENNReal.ofReal (c * Real.sqrt (2 * (k : ℝ) ^ 2) *
            Real.log (2 * (k : ℝ) ^ 2)) ≤ averagedStoppingCount k A i := by
  obtain ⟨K, hK2, hK⟩ := G32
  refine ⟨1 / 216, by norm_num, max K 8, le_trans hK2 (le_max_left _ _), ?_⟩
  intro k hk hev A hA i hi1 hi2
  have hk8 : 8 ≤ k := le_trans (le_max_right _ _) hk
  obtain ⟨t, ht⟩ := hev
  have h := hK k (le_trans (le_max_left _ _) hk) (2 * k ^ 2) (fun S => S) rfl (fun U => ⟨U, rfl⟩)
    A hA i (by omega) (by omega) hi2
  refine le_trans ?_ h
  refine le_trans (ENNReal.ofReal_le_ofReal (G_num32 k hk8)) (le_of_eq ?_)
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
end SQ
end SFMQueryLower.EmptyMin
open SFMQueryLower.EmptyMin in
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, 2 ≤ K ∧
      ∀ k : ℕ, K ≤ k → Even k →
      ∀ A : EmptyMinAlgorithm (2 * k ^ 2),
        (∀ π : EqualPartition k, ∀ b : Bool,
          CorrectOn A (1 / 3) (hardFunction π.val b)) →
        ∀ i : ℕ, k / 2 ≤ i → i ≤ k →
          ENNReal.ofReal (c * Real.sqrt (2 * (k : ℝ) ^ 2) *
            Real.log (2 * (k : ℝ) ^ 2)) ≤ averagedStoppingCount k A i :=
  SFMQueryLower.EmptyMin.SQ.G_lemma_3_2
