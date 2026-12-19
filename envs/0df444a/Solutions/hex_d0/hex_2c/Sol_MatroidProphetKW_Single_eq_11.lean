-- Prove2me | solution 1 for MatroidProphetKW.Single.eq_11
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-19T06:05:28.070198+00:00
-- url     : https://prove2.me/submissions/1652db8b-77b3-4c3a-adc5-df8aff4163ed

import Mathlib
import Definitions.hex_fb.hex_02.Def_MatroidProphetKW_Single_Setting
import Definitions.hex_b2.hex_4b.Def_MatroidProphetKW_Single_Online

set_option autoImplicit false

open Set

/-- One independent extension simultaneously saturates every member of a nested
finite list of subsets. The fixed independent set is contained in every set. -/
theorem nested_base_traces {α : Type*} (M : Matroid α) (A U : Set α)
    (hA : M.Indep A) (hAU : A ⊆ U) (hUE : U ⊆ M.E)
    (L : List (Set α)) (hL : L.Pairwise (fun X Y => Y ⊆ X))
    (hSub : ∀ X ∈ L, X ⊆ U) (hInc : ∀ X ∈ L, A ⊆ X) :
    ∃ I, M.IsBasis I U ∧ A ⊆ I ∧ ∀ X ∈ L, M.IsBasis (I ∩ X) X := by
  induction L generalizing U with
  | nil =>
    obtain ⟨I,hIB,hAI⟩ := hA.subset_isBasis_of_subset hAU hUE
    exact ⟨I,hIB,hAI,by simp⟩
  | cons X L ih =>
    have hXU : X ⊆ U := hSub X (by simp)
    have hAX : A ⊆ X := hInc X (by simp)
    obtain ⟨J,hJ,hAJ,hJtrace⟩ := ih X hAX (hXU.trans hUE)
      (List.pairwise_cons.mp hL).2 (List.pairwise_cons.mp hL).1
      (fun Y hY => hInc Y (by simp [hY]))
    obtain ⟨I,hI,hJI⟩ := hJ.indep.subset_isBasis_of_subset (hJ.subset.trans hXU) hUE
    refine ⟨I,hI,hAJ.trans hJI,?_⟩
    intro Y hY
    have hZ : ∃ Z, M.IsBasis Z Y ∧ Z ⊆ I := by
      rcases List.mem_cons.mp hY with rfl | hY
      · exact ⟨J,hJ,hJI⟩
      · exact ⟨J ∩ Y,hJtrace Y hY,inter_subset_left.trans hJI⟩
    obtain ⟨Z,hZY,hZI⟩ := hZ
    rw [hZY.inter_eq_of_subset_indep hZI hI.indep]
    exact hZY

/-- The rank cost of requiring one element increases as the ambient set grows.
Expressed by an additive inequality to avoid subtraction on extended naturals. -/
theorem nested_rank_marginal {α : Type*} (M : Matroid α)
    {S T : Set α} (hST : S ⊆ T) {x : α} (hxE : x ∈ M.E) :
    M.eRk S + M.eRk (insert x T) ≤ M.eRk (insert x S) + M.eRk T := by
  have eqof {X : Set α} (hx : x ∈ M.closure X) :
      M.eRk (insert x X) = M.eRk X := by
    rw [← M.eRk_closure_eq (insert x X), ← M.eRk_closure_eq X]
    exact congrArg M.eRk (Matroid.closure_insert_eq_of_mem_closure hx)
  by_cases hxS : x ∈ M.closure S
  · have hxT := M.closure_subset_closure hST hxS
    rw [eqof hxS, eqof hxT]
  · rw [M.eRk_insert_eq_add_one ⟨hxE,hxS⟩]
    by_cases hxT : x ∈ M.closure T
    · rw [eqof hxT]
      exact add_le_add (le_add_of_nonneg_right (zero_le : (0 : ℕ∞) ≤ 1)) le_rfl
    · rw [M.eRk_insert_eq_add_one ⟨hxE,hxT⟩]
      exact le_of_eq (by ac_rfl)




noncomputable def layerValue (L : List (ℝ × ℝ)) (w : ℝ) : ℝ :=
  (L.map fun p => if p.1 ≤ w then p.2 else 0).sum

theorem layerValue_congr (L : List (ℝ × ℝ)) (a b : ℝ)
    (h : ∀ p ∈ L, (p.1 ≤ a) ↔ (p.1 ≤ b)) : layerValue L a = layerValue L b := by
  unfold layerValue
  congr 1
  apply List.map_congr_left
  intro p hp
  by_cases ha : p.1 ≤ a
  · simp [ha,(h p hp).mp ha]
  · have hn : ¬p.1 ≤ b := fun hb => ha ((h p hp).mpr hb)
    simp [ha,hn]

/-- Nonnegative weights on a finite support are positive linear combinations
of descending threshold indicators, with one common list of thresholds. -/
theorem exists_layerValue (S : Finset ℝ) (hS : ∀ x ∈ S, 0 ≤ x) (h0 : 0 ∈ S) :
    ∃ L : List (ℝ × ℝ),
      L.Pairwise (fun p q => q.1 ≤ p.1) ∧
      (∀ p ∈ L, p.1 ∈ S ∧ 0 ≤ p.2) ∧
      ∀ x ∈ S, layerValue L x = x := by
  classical
  generalize hn : S.card = n
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    let b := S.max' ⟨0,h0⟩
    have hb : b ∈ S := S.max'_mem _
    have hb0 : 0 ≤ b := hS b hb
    have hle (x : ℝ) (hx : x ∈ S) : x ≤ b := S.le_max' x hx
    by_cases hz : b = 0
    · refine ⟨[],by simp,by simp,?_⟩
      intro x hx
      have h : x = 0 := (by simpa [hz] using hle x hx : x ≤ 0).antisymm (hS x hx)
      simp [h,layerValue]
    let T := S.erase b
    have h0T : 0 ∈ T := Finset.mem_erase.mpr ⟨Ne.symm hz,h0⟩
    have ht : T.card < n := hn ▸ Finset.card_erase_lt_of_mem hb
    obtain ⟨L,hOrd,hL,hVal⟩ := ih T.card ht T
      (fun x hx => hS x (Finset.mem_of_mem_erase hx)) h0T rfl
    let a := T.max' ⟨0,h0T⟩
    have ha : a ∈ T := T.max'_mem _
    have hab : a ≤ b := hle a (Finset.mem_of_mem_erase ha)
    have less (x : ℝ) (hx : x ∈ T) : x < b :=
      lt_of_le_of_ne (hle x (Finset.mem_of_mem_erase hx)) (Finset.mem_erase.mp hx).1
    refine ⟨(b,b-a)::L, List.pairwise_cons.mpr ⟨?_,hOrd⟩,?_,?_⟩
    · intro p hp
      exact (less _ (hL p hp).1).le
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hb,sub_nonneg.mpr hab⟩
      · exact ⟨Finset.mem_of_mem_erase (hL p hp).1,(hL p hp).2⟩
    · intro x hx
      by_cases hxb : x = b
      · subst x
        have he : layerValue L b = layerValue L a :=
          layerValue_congr L b a (fun p hp =>
            iff_of_true (less _ (hL p hp).1).le (T.le_max' _ (hL p hp).1))
        change (if b ≤ b then b-a else 0) + layerValue L b = b
        rw [if_pos le_rfl,he,hVal a ha]
        linarith
      · have hxT : x ∈ T := Finset.mem_erase.mpr ⟨hxb,hx⟩
        change (if b ≤ x then b-a else 0) + layerValue L x = x
        rw [if_neg (not_le.mpr (less x hxT)),zero_add,hVal x hxT]



open MatroidProphetKW.Single
open Set
open scoped BigOperators

private noncomputable def tailSet {α : Type*} (B : Finset α) (w : α → ℝ) (t : ℝ) :=
  B.filter (fun x => t ≤ w x)

private noncomputable def layerRank {α : Type*} [DecidableEq α]
    (M : Matroid α) (A T : Finset α) : ℝ :=
  ((M.eRk (↑(A ∪ T) : Set α)).toNat : ℝ) - A.card

private theorem sum_layerValue {α : Type*} [DecidableEq α] (R : Finset α)
    (w : α → ℝ) (L : List (ℝ × ℝ)) :
    (∑ x ∈ R, layerValue L (w x)) =
      (L.map fun p => p.2 * (((R.filter (fun x => p.1 ≤ w x)).card : ℕ) : ℝ)).sum := by
  induction L with
  | nil => simp [layerValue]
  | cons p L ih =>
    simp only [layerValue, List.map_cons, List.sum_cons] at ih ⊢
    rw [Finset.sum_add_distrib,ih,← Finset.sum_filter]
    simp [mul_comm]

private theorem list_sum_le_local {β : Type*} (L : List β) (f g : β → ℝ)
    (h : ∀ p ∈ L, f p ≤ g p) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h p (by simp)) (ih (fun q hq => h q (by simp [hq])))

private theorem tailCard_bound {α : Type*} [DecidableEq α]
    (M : Matroid α) (A R T : Finset α) (hAR : Disjoint A R)
    (hI : M.Indep (↑(A ∪ R) : Set α)) :
    ((R ∩ T).card : ℝ) ≤ layerRank M A T := by
  have hD : Disjoint A (R ∩ T) := Finset.disjoint_of_subset_right Finset.inter_subset_left hAR
  have hI' : M.Indep (↑(A ∪ (R ∩ T)) : Set α) := hI.subset (by
    intro x hx
    simp only [Finset.mem_coe,Finset.mem_union,Finset.mem_inter] at hx ⊢
    exact hx.imp id And.left)
  have hSub : (↑(A ∪ (R ∩ T)) : Set α) ⊆ ↑(A ∪ T) := by
    intro x hx
    simp only [Finset.mem_coe,Finset.mem_union,Finset.mem_inter] at hx ⊢
    exact hx.imp id And.right
  have hr := hI'.encard_le_eRk_of_subset hSub
  rw [Set.encard_coe_eq_coe_finsetCard,Finset.card_union_of_disjoint hD] at hr
  have hfin : M.eRk (↑(A ∪ T) : Set α) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Set.encard_coe_eq_coe_finsetCard]) (M.eRk_le_encard _)
  have hn := ENat.toNat_le_toNat hr hfin
  simp only [ENat.toNat_natCast] at hn
  have hc : ((A.card : ℝ) + ((R ∩ T).card : ℝ)) ≤ ((M.eRk (↑(A ∪ T) : Set α)).toNat : ℝ) := by exact_mod_cast hn
  unfold layerRank
  linarith

private theorem tailCard_eq {α : Type*} [DecidableEq α]
    (M : Matroid α) (A R T : Finset α) (hAR : Disjoint A R)
    (hB : M.IsBasis (↑(A ∪ (R ∩ T)) : Set α) (↑(A ∪ T) : Set α)) :
    ((R ∩ T).card : ℝ) = layerRank M A T := by
  have hD : Disjoint A (R ∩ T) := Finset.disjoint_of_subset_right Finset.inter_subset_left hAR
  have hr := hB.encard_eq_eRk
  rw [Set.encard_coe_eq_coe_finsetCard,Finset.card_union_of_disjoint hD] at hr
  unfold layerRank
  rw [← hr,ENat.toNat_natCast,Nat.cast_add]
  ring

private theorem maxBase_isBase_local {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matroid α) (w : α → ℝ) : M.IsBase (↑(maxBase M w) : Set α) := by
  classical
  have hm := (Finset.exists_max_image (bases M) (wt w) (bases_nonempty M)).choose_spec.1
  simpa [bases, maxBase] using hm

private theorem remainder_nonempty_local {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matroid α) (w : α → ℝ) (A : Finset α) (hA : M.Indep (↑A : Set α)) :
    (remCands M A w).Nonempty := by
  classical
  obtain ⟨D, hD, hAD, hDAB⟩ := hA.exists_isBase_subset_union_isBase (maxBase_isBase_local M w)
  let F := (Set.toFinite D).toFinset
  have hF : (↑F : Set α) = D := Set.Finite.coe_toFinset _
  have hAF : A ⊆ F := by
    intro x hx
    change x ∈ (↑F : Set α)
    rw [hF]
    exact hAD hx
  have hrest : F \ A ⊆ maxBase M w \ A := by
    intro x hx
    obtain ⟨hxF,hxA⟩ := Finset.mem_sdiff.mp hx
    have hxD : x ∈ D := by rw [← hF]; exact hxF
    exact Finset.mem_sdiff.mpr ⟨(hDAB hxD).resolve_left hxA,hxA⟩
  have hUnion : A ∪ (F \ A) = F := by
    ext x
    by_cases hx : x ∈ A
    · simp [hx,hAF hx]
    · simp [hx]
  refine ⟨F \ A, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hrest, by rwa [hUnion,hF]⟩

private theorem remainder_opt_local {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matroid α) (w : α → ℝ) (A : Finset α) (hA : M.Indep (↑A : Set α)) :
    Rset M A w ∈ remCands M A w ∧
      ∀ T ∈ remCands M A w, wt w T ≤ wt w (Rset M A w) := by
  classical
  have h := remainder_nonempty_local M w A hA
  unfold Rset
  rw [dif_pos h]
  exact (Finset.exists_max_image (remCands M A w) (wt w) h).choose_spec


private theorem remainder_layer_rank {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matroid α) (w : α → ℝ) (A : Finset α) (hA : M.Indep (↑A : Set α))
    (L : List (ℝ × ℝ)) (hOrd : L.Pairwise (fun p q => q.1 ≤ p.1))
    (hCoe : ∀ p ∈ L, 0 ≤ p.2) (hVal : ∀ x, layerValue L (w x) = w x) :
    wt w (Rset M A w) =
      (L.map fun p => p.2 * layerRank M A (tailSet (maxBase M w) w p.1)).sum := by
  classical
  let B := maxBase M w
  let X (p : ℝ × ℝ) : Set α := ↑(A ∪ tailSet B w p.1)
  have hXmono {p q : ℝ × ℝ} (hpq : q.1 ≤ p.1) : X p ⊆ X q := by
    intro x hx
    simp only [X,Finset.mem_coe,Finset.mem_union,tailSet,Finset.mem_filter] at hx ⊢
    exact hx.imp id (fun h => ⟨h.1,hpq.trans h.2⟩)
  -- Larger scalar thresholds have smaller sets; reverse the descending list.
  let P := L.reverse
  have hP : P.Pairwise (fun p q => p.1 ≤ q.1) := List.pairwise_reverse.mpr hOrd
  have hAUB : (↑A : Set α) ⊆ ↑(A ∪ B) := fun _ hx => Finset.mem_union_left B hx
  have hUBE : (↑(A ∪ B) : Set α) ⊆ M.E := by
    rw [Finset.coe_union]
    exact union_subset hA.subset_ground (maxBase_isBase_local M w).subset_ground
  have hChain : (P.map X).Pairwise (fun X Y => Y ⊆ X) :=
    List.pairwise_map.mpr (hP.imp (fun hp => hXmono hp))
  have hXSub : ∀ Y ∈ P.map X, Y ⊆ (↑(A ∪ B) : Set α) := by
    intro Y hY
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hY
    intro x hx
    simp only [X,Finset.mem_coe,Finset.mem_union,tailSet,Finset.mem_filter] at hx ⊢
    exact hx.imp id And.left
  have hXInc : ∀ Y ∈ P.map X, (↑A : Set α) ⊆ Y := by
    intro Y hY
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hY
    exact fun _ hx => Finset.mem_union_left _ hx
  obtain ⟨I,hIB,hAI,htrace⟩ := nested_base_traces M (↑A : Set α) (↑(A ∪ B) : Set α)
    hA hAUB hUBE (P.map X) hChain hXSub hXInc
  have hBase : M.IsBase I := hIB.isBase_of_spanning
    ((maxBase_isBase_local M w).spanning_of_superset
      (fun _ hx => Finset.mem_union_right A hx) hUBE)
  let F := (Set.toFinite I).toFinset
  let R := F \ A
  have hF : (↑F : Set α) = I := Set.Finite.coe_toFinset _
  have hAF : A ⊆ F := by
    intro x hx
    change x ∈ (↑F : Set α)
    rw [hF]
    exact hAI hx
  have hRS : R ⊆ B \ A := by
    intro x hx
    obtain ⟨hxF,hxA⟩ := Finset.mem_sdiff.mp hx
    have hxI : x ∈ I := by rw [← hF]; exact hxF
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp (hIB.subset hxI)).resolve_left hxA,hxA⟩
  have hAR : Disjoint A R :=
    Finset.disjoint_left.mpr (fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1)
  have hUnion : A ∪ R = F := by
    ext x
    by_cases hx : x ∈ A
    · simp [R,hx,hAF hx]
    · simp [R,hx]
  have hCand : R ∈ remCands M A w := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hRS, by rwa [hUnion,hF]⟩
  have heq (p : ℝ × ℝ) (hp : p ∈ L) :
      M.IsBasis (↑(A ∪ (R ∩ tailSet B w p.1)) : Set α) (X p) := by
    have ht := htrace (X p) (List.mem_map.mpr ⟨p,by simpa [P] using hp,rfl⟩)
    have hForm : (↑(A ∪ (R ∩ tailSet B w p.1)) : Set α) = I ∩ X p := by
      rw [← hF]
      ext z
      simp only [Finset.coe_union,Finset.coe_inter,Set.mem_union,Set.mem_inter_iff,
        Finset.mem_coe,Finset.mem_union,X,R,Finset.mem_sdiff]
      constructor
      · rintro (ha | ⟨⟨hf,_⟩,ht⟩)
        · exact ⟨hAF ha,Or.inl ha⟩
        · exact ⟨hf,Or.inr ht⟩
      · rintro ⟨hf,ha | ht⟩
        · exact Or.inl ha
        · by_cases ha : z ∈ A
          · exact Or.inl ha
          · exact Or.inr ⟨⟨hf,ha⟩,ht⟩
    rwa [hForm]
  have hW (D : Finset α) (hD : D ⊆ B) :
      wt w D = (L.map fun p => p.2 * ((D ∩ tailSet B w p.1).card : ℝ)).sum := by
    unfold wt
    calc
      _ = ∑ x ∈ D, layerValue L (w x) := Finset.sum_congr rfl (fun x _ => (hVal x).symm)
      _ = (L.map fun p => p.2 * (((D.filter (fun x => p.1 ≤ w x)).card : ℕ) : ℝ)).sum :=
        sum_layerValue D w L
      _ = _ := by
        congr 1
        apply List.map_congr_left
        intro p _
        have he : D.filter (fun x => p.1 ≤ w x) = D ∩ tailSet B w p.1 := by
          ext x
          simp only [Finset.mem_filter,Finset.mem_inter,tailSet]
          exact ⟨fun ⟨hx,ht⟩ => ⟨hx,hD hx,ht⟩, fun ⟨hx,_,ht⟩ => ⟨hx,ht⟩⟩
        rw [he]
  have hRV : wt w R = (L.map fun p => p.2 * layerRank M A (tailSet B w p.1)).sum := by
    rw [hW R (fun _ hx => (Finset.mem_sdiff.mp (hRS hx)).1)]
    congr 1
    apply List.map_congr_left
    intro p hp
    rw [tailCard_eq M A R (tailSet B w p.1) hAR (heq p hp)]
  refine le_antisymm ?_ ?_
  · have hR' := (remainder_opt_local M w A hA).1
    let D := Rset M A w
    have hDS : D ⊆ B \ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hR').1
    have hAD : Disjoint A D :=
      Finset.disjoint_left.mpr (fun _ h1 h2 => (Finset.mem_sdiff.mp (hDS h2)).2 h1)
    have hDB : M.Indep (↑(A ∪ D) : Set α) := (Finset.mem_filter.mp hR').2.indep
    rw [hW D (fun _ hx => (Finset.mem_sdiff.mp (hDS hx)).1)]
    apply list_sum_le_local
    intro p hp
    exact mul_le_mul_of_nonneg_left (tailCard_bound M A D _ hAD hDB) (hCoe p hp)
  · rw [← hRV]
    exact (remainder_opt_local M w A hA).2 _ hCand

private theorem layerRank_loss_mono {α : Type*} [DecidableEq α]
    (M : Matroid α) {A C T : Finset α} (hAC : A ⊆ C)
    {x : α} (hx : x ∉ C) (hxE : x ∈ M.E) :
    layerRank M A T - layerRank M (insert x A) T ≤
      layerRank M C T - layerRank M (insert x C) T := by
  let S : Set α := ↑(A ∪ T)
  let U : Set α := ↑(C ∪ T)
  have hSU : S ⊆ U := by
    intro y hy
    simp only [S,U,Finset.mem_coe,Finset.mem_union] at hy ⊢
    exact hy.imp (fun h => hAC h) id
  have hiA : (↑(insert x A ∪ T) : Set α) = insert x S := by
    ext y
    simp [S,Finset.mem_insert,Finset.mem_union,or_assoc]
  have hiC : (↑(insert x C ∪ T) : Set α) = insert x U := by
    ext y
    simp [U,Finset.mem_insert,Finset.mem_union,or_assoc]
  have hr := nested_rank_marginal M hSU hxE
  rw [← hiA,← hiC] at hr
  have hfin (B : Finset α) : M.eRk (↑B : Set α) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Set.encard_coe_eq_coe_finsetCard]) (M.eRk_le_encard _)
  have hright : M.eRk (↑(insert x A ∪ T) : Set α) + M.eRk U ≠ ⊤ :=
    (ENat.add_lt_top.mpr
      ⟨lt_top_iff_ne_top.mpr (hfin _),lt_top_iff_ne_top.mpr (hfin (C ∪ T))⟩).ne
  have hn := ENat.toNat_le_toNat hr hright
  rw [ENat.toNat_add (hfin (A ∪ T)) (hfin (insert x C ∪ T)),
    ENat.toNat_add (hfin (insert x A ∪ T)) (hfin (C ∪ T))] at hn
  have hn' :
      ((M.eRk S).toNat : ℝ) + ((M.eRk (↑(insert x C ∪ T) : Set α)).toNat : ℝ) ≤
      ((M.eRk (↑(insert x A ∪ T) : Set α)).toNat : ℝ) + ((M.eRk U).toNat : ℝ) := by exact_mod_cast hn
  unfold layerRank
  rw [Finset.card_insert_of_notMem (fun h => hx (hAC h)), Finset.card_insert_of_notMem hx]
  simp only [Nat.cast_add,Nat.cast_one]
  change ((M.eRk S).toNat : ℝ) - A.card -
      (((M.eRk (↑(insert x A ∪ T) : Set α)).toNat : ℝ) - ((A.card : ℝ)+1)) ≤
    ((M.eRk U).toNat : ℝ) - C.card -
      (((M.eRk (↑(insert x C ∪ T) : Set α)).toNat : ℝ) - ((C.card : ℝ)+1))
  linarith

private theorem list_map_sum_sub_local {β : Type*} (L : List β) (f g : β → ℝ) :
    (L.map f).sum - (L.map g).sum = (L.map fun p => f p - g p).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [add_sub_add_comm,ih]

open MatroidProphetKW.Single

theorem solution {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matroid α) (hE : M.E = Set.univ) (w' : α → ℝ) (hw' : ∀ x, 0 ≤ w' x)
    (l : List α) (_hl : IsOrder l) (A V : Finset α) (hdisj : Disjoint A V)
    (hAV : M.Indep (↑(A ∪ V) : Set α)) :
    ∑ x ∈ V, (wt w' (Rset M (A.filter (fun y => l.idxOf y < l.idxOf x)) w')
        - wt w' (Rset M (insert x (A.filter (fun y => l.idxOf y < l.idxOf x))) w'))
      ≤ ∑ x ∈ V, (wt w' (Rset M A w') - wt w' (Rset M (insert x A) w')) := by
  classical
  let S := insert (0 : ℝ) (Finset.univ.image w')
  obtain ⟨L,hOrd,hL,hVal⟩ := exists_layerValue S (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact le_rfl
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz
      exact hw' y) (by simp [S])
  have hv (y : α) : layerValue L (w' y) = w' y :=
    hVal _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ y)))
  have hOpt (D : Finset α) (hD : M.Indep (↑D : Set α)) :=
    remainder_layer_rank M w' D hD L hOrd (fun p hp => (hL p hp).2) hv
  apply Finset.sum_le_sum
  intro x hx
  let P := A.filter (fun y => l.idxOf y < l.idxOf x)
  have hPA : P ⊆ A := Finset.filter_subset _ _
  have hxA : x ∉ A := fun ha => Finset.disjoint_left.mp hdisj ha hx
  have hA : M.Indep (↑A : Set α) := hAV.subset (fun _ hy => Finset.mem_union_left V hy)
  have hP : M.Indep (↑P : Set α) := hA.subset (fun _ hy => hPA hy)
  have hxAi : M.Indep (↑(insert x A) : Set α) := hAV.subset (by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Finset.mem_union_right A hx
    · exact Finset.mem_union_left V hy)
  have hxPi : M.Indep (↑(insert x P) : Set α) := hxAi.subset (by
    intro y hy
    apply Finset.mem_insert.mpr
    exact (Finset.mem_insert.mp hy).imp id (fun h => hPA h))
  change wt w' (Rset M P w') - wt w' (Rset M (insert x P) w') ≤
    wt w' (Rset M A w') - wt w' (Rset M (insert x A) w')
  rw [hOpt P hP,hOpt (insert x P) hxPi,hOpt A hA,hOpt (insert x A) hxAi,
    list_map_sum_sub_local,list_map_sum_sub_local]
  apply list_sum_le_local
  intro p hp
  rw [← mul_sub,← mul_sub]
  exact mul_le_mul_of_nonneg_left (layerRank_loss_mono M hPA hxA (by simp [hE])) (hL p hp).2
