-- Prove2me | solution 1 for KKBinPacking.LinearGrouping.linGroup_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:04:38.9712+00:00
-- url     : https://prove2.me/submissions/b55887d1-6ca9-40b1-8375-d26744db43d0

import Definitions.hex_f4.hex_24.Def_KKBinPacking_LinearGrouping_Algorithm1
import Theorems.hex_61.hex_70.Thm_KKBinPacking_LinearGrouping_opt_le_two_size_add_one
open KKBinPacking.LinearGrouping KKBinPacking.Shared

namespace KKAux

/-! ### `toChunks` recursion -/

theorem toChunks_go_eq {α : Type*} (k : ℕ) (xs : List α) (a : Array α) (b : Array (List α))
    (ha0 : 0 < a.size) (hak : a.size ≤ k) :
    List.toChunks.go k xs a b =
      b.toList ++ (a.toList ++ xs.take (k - a.size)) :: List.toChunks k (xs.drop (k - a.size)) := by
  induction xs generalizing a b with
  | nil => simp [List.toChunks.go, List.toChunks]
  | cons x xs ih =>
    rw [List.toChunks.go]
    split
    · rename_i hh
      have hae : a.size = k := by simpa using hh
      have h1 := ih ((Array.mkEmpty k).push x) (b.push a.toList) (by simp) (by
        simp; omega)
      rw [h1]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have h2 := ih #[x] #[] (by simp) (by simp)
      simp only [hae, Nat.sub_self, List.take_zero, List.drop_zero, List.append_nil]
      have h3 : List.toChunks (k' + 1) (x :: xs) = List.toChunks.go (k' + 1) xs #[x] #[] := by
        simp [List.toChunks]
      rw [h3, h2]
      simp
    · rename_i hh
      have hlt : a.size < k := by
        have : a.size ≠ k := by simpa using hh
        omega
      have h1 := ih (a.push x) b (by simp) (by simp; omega)
      rw [h1]
      have e1 : k - (a.push x).size = k - a.size - 1 := by simp; omega
      rw [e1]
      obtain ⟨j, hj⟩ : ∃ j, k - a.size = j + 1 := ⟨k - a.size - 1, by omega⟩
      rw [hj]
      simp

theorem toChunks_cons {α : Type*} (k : ℕ) (hk : 0 < k) (x : α) (xs : List α) :
    List.toChunks k (x :: xs) = ((x :: xs).take k) :: List.toChunks k ((x :: xs).drop k) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h3 : List.toChunks (k' + 1) (x :: xs) = List.toChunks.go (k' + 1) xs #[x] #[] := by
    simp [List.toChunks]
  rw [h3, toChunks_go_eq _ _ _ _ (by simp) (by simp)]
  simp

theorem toChunks_of_ne_nil {α : Type*} (k : ℕ) (hk : 0 < k) (l : List α) (hl : l ≠ []) :
    List.toChunks k l = (l.take k) :: List.toChunks k (l.drop k) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs => exact toChunks_cons k hk x xs

theorem toChunks_nil {α : Type*} (k : ℕ) : List.toChunks k ([] : List α) = [] := by
  cases k <;> simp [List.toChunks]

theorem toChunks_of_length_le {α : Type*} (k : ℕ) (hk : 0 < k) (l : List α) (hl : l.length ≤ k) :
    List.toChunks k l = if l = [] then [] else [l] := by
  by_cases h : l = []
  · subst h; simp [toChunks_nil]
  · rw [toChunks_of_ne_nil k hk l h, List.take_of_length_le hl, List.drop_of_length_le hl, toChunks_nil]
    simp [h]

/-- The first group. -/
theorem linGroup_snd_eq (k : ℕ) (hk : 0 < k) (I : Multiset ℝ) :
    (linGroup k I).2 = (((I.sort (· ≥ ·)).take k : List ℝ) : Multiset ℝ) := by
  unfold linGroup linGroups
  by_cases h : I.sort (· ≥ ·) = []
  · rw [h]; simp [toChunks_nil]
  · rw [toChunks_of_ne_nil k hk _ h]; simp

theorem card_linGroup_snd_le (k : ℕ) (hk : 0 < k) (I : Multiset ℝ) :
    Multiset.card (linGroup k I).2 ≤ k := by
  rw [linGroup_snd_eq k hk]
  simp

theorem linGroup_snd_le (k : ℕ) (hk : 0 < k) (I : Multiset ℝ) : (linGroup k I).2 ≤ I := by
  rw [linGroup_snd_eq k hk]
  calc (((I.sort (· ≥ ·)).take k : List ℝ) : Multiset ℝ) ≤ ((I.sort (· ≥ ·) : List ℝ) : Multiset ℝ) :=
        Multiset.coe_le.mpr (List.take_sublist _ _).subperm
    _ = I := Multiset.sort_eq _ _

/-- The rest groups of a list, rounded. -/
noncomputable def restK (k : ℕ) (l : List ℝ) : Multiset ℝ :=
  (((List.toChunks k l).drop 1).map roundUpGroup).sum

theorem restK_eq (k : ℕ) (hk : 0 < k) (l : List ℝ) :
    restK k l = if l.drop k = [] then 0 else
      roundUpGroup ((l.drop k).take k) + restK k (l.drop k) := by
  unfold restK
  by_cases h : l = []
  · subst h; simp [toChunks_nil]
  rw [toChunks_of_ne_nil k hk l h]
  by_cases h2 : l.drop k = []
  · rw [h2]; simp [toChunks_nil]
  · rw [if_neg h2, toChunks_of_ne_nil k hk _ h2]
    simp

theorem restK_instLE (k : ℕ) (hk : 0 < k) :
    ∀ (l : List ℝ), l.Pairwise (· ≥ ·) →
      ∃ J₀ : Multiset ℝ, J₀ ≤ (l : Multiset ℝ) ∧ Multiset.Rel (· ≤ ·) (restK k l) J₀ := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  intro hs
  rw [restK_eq k hk]
  by_cases h2 : l.drop k = []
  · rw [if_pos h2]; exact ⟨0, Multiset.zero_le _, Multiset.Rel.zero⟩
  rw [if_neg h2]
  have hlen : (l.drop k).length < l.length := by
    have : l ≠ [] := by intro h; subst h; simp at h2
    simp only [List.length_drop]
    have : 0 < l.length := List.length_pos_iff.mpr this
    omega
  have hs2 : (l.drop k).Pairwise (· ≥ ·) := hs.sublist (List.drop_sublist _ _)
  obtain ⟨J₁, hJ₁, hR₁⟩ := ih _ (hn ▸ hlen) (l.drop k) rfl hs2
  set G := (l.drop k).take k with hG
  have hGlen : G.length ≤ k := by simp [hG]
  -- match the replicate with the first G.length elements of l
  have hklen : k ≤ l.length := by
    by_contra hc
    exact h2 (List.drop_eq_nil_of_le (by omega))
  refine ⟨(((l.take G.length) : List ℝ) : Multiset ℝ) + J₁, ?_, ?_⟩
  · have hle1 : (((l.take G.length) : List ℝ) : Multiset ℝ) ≤ ((l.take k : List ℝ) : Multiset ℝ) :=
      Multiset.coe_le.mpr (List.take_sublist_take_left hGlen).subperm
    calc (((l.take G.length) : List ℝ) : Multiset ℝ) + J₁
        ≤ ((l.take k : List ℝ) : Multiset ℝ) + ((l.drop k : List ℝ) : Multiset ℝ) := add_le_add hle1 hJ₁
      _ = (l : Multiset ℝ) := by rw [Multiset.coe_add, List.take_append_drop]
  · refine Multiset.Rel.add ?_ hR₁
    unfold roundUpGroup
    rw [Multiset.rel_replicate_left]
    refine ⟨by simp; omega, ?_⟩
    intro y hy
    have hy' : y ∈ l.take k := List.take_sublist_take_left hGlen |>.subset (by simpa using hy)
    have hhead : G.headD 0 ∈ l.drop k := by
      obtain ⟨z, zs, hz⟩ : ∃ z zs, l.drop k = z :: zs := List.exists_cons_of_ne_nil h2
      obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [hG, hz, hk']
      simp
    have hp := hs
    rw [← List.take_append_drop k l, List.pairwise_append] at hp
    exact hp.2.2 y hy' _ hhead

/-! ### OPT monotonicity -/

theorem packing_exists' (I : Multiset ℝ) (hI : ∀ x ∈ I, x ≤ 1) : ∃ P, IsPacking I P := by
  refine ⟨I.map (fun a => ({a} : Multiset ℝ)), ?_, ?_⟩
  · induction I using Multiset.induction_on with
    | empty => simp
    | cons a I ih =>
      simpa [Multiset.map_cons, Multiset.join_cons] using
        congrArg (fun J => a ::ₘ J) (ih (fun b hb => hI b (by simp [hb])))
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
    simpa using hI a ha

theorem opt_attained' (I : Multiset ℝ) (hI : ∀ x ∈ I, x ≤ 1) :
    ∃ P, IsPacking I P ∧ Multiset.card P = OPT I := by
  obtain ⟨P, hP⟩ := packing_exists' I hI
  have hn : Set.Nonempty {B : ℕ | ∃ P : Multiset (Multiset ℝ), IsPacking I P ∧ Multiset.card P = B} :=
    ⟨Multiset.card P, P, hP, rfl⟩
  exact Nat.sInf_mem hn

theorem opt_attained (I : Multiset ℝ) (hI : IsInstance I) :
    ∃ P, IsPacking I P ∧ Multiset.card P = OPT I := by
  obtain ⟨P, hP⟩ := packing_exists' I (fun x hx => (hI x hx).2.le)
  have hn : Set.Nonempty {B : ℕ | ∃ P : Multiset (Multiset ℝ), IsPacking I P ∧ Multiset.card P = B} :=
    ⟨Multiset.card P, P, hP, rfl⟩
  exact Nat.sInf_mem hn

theorem opt_le_card (I : Multiset ℝ) (P : Multiset (Multiset ℝ)) (hP : IsPacking I P) :
    OPT I ≤ Multiset.card P :=
  Nat.sInf_le ⟨P, hP, rfl⟩

theorem exists_restrict (P : Multiset (Multiset ℝ)) :
    ∀ J₀ : Multiset ℝ, J₀ ≤ P.join → ∃ P' : Multiset (Multiset ℝ),
      Multiset.Rel (· ≤ ·) P' P ∧ P'.join = J₀ := by
  induction P using Multiset.induction_on with
  | empty =>
    intro J₀ h
    refine ⟨0, Multiset.Rel.zero, ?_⟩
    simp at h; simp [h]
  | cons b P ih =>
    intro J₀ h
    rw [Multiset.join_cons] at h
    obtain ⟨P₁, hR, hj⟩ := ih (J₀ - b) (Multiset.sub_le_iff_le_add'.mpr h)
    refine ⟨(J₀ ∩ b) ::ₘ P₁, Multiset.Rel.cons (Multiset.inter_le_right) hR, ?_⟩
    rw [Multiset.join_cons, hj, add_comm, Multiset.sub_add_inter]

theorem exists_shrink (P' : Multiset (Multiset ℝ)) :
    ∀ A : Multiset ℝ, Multiset.Rel (· ≤ ·) A P'.join → ∃ P'' : Multiset (Multiset ℝ),
      Multiset.Rel (fun b b' => Multiset.Rel (· ≤ ·) b b') P'' P' ∧ P''.join = A := by
  induction P' using Multiset.induction_on with
  | empty =>
    intro A h
    simp only [Multiset.join_zero, Multiset.rel_zero_right] at h
    exact ⟨0, Multiset.Rel.zero, by simp [h]⟩
  | cons b P ih =>
    intro A h
    rw [Multiset.join_cons, Multiset.rel_add_right] at h
    obtain ⟨a₀, a₁, h0, h1, rfl⟩ := h
    obtain ⟨P₁, hR, hj⟩ := ih a₁ h1
    exact ⟨a₀ ::ₘ P₁, Multiset.Rel.cons h0 hR, by rw [Multiset.join_cons, hj]⟩

theorem sum_le_of_rel {b b' : Multiset ℝ} (h : Multiset.Rel (· ≤ ·) b b') : b.sum ≤ b'.sum := by
  induction h with
  | zero => simp
  | cons hab _ ih => simp only [Multiset.sum_cons]; linarith

theorem sum_le_of_le {b b' : Multiset ℝ} (h : b ≤ b') (hnn : ∀ x ∈ b', 0 ≤ x) : b.sum ≤ b'.sum := by
  obtain ⟨c, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [Multiset.sum_add]
  have : 0 ≤ c.sum := Multiset.sum_nonneg (fun x hx => hnn x (by simp [hx]))
  linarith

theorem opt_mono (I J : Multiset ℝ) (hJ : IsInstance J) (h : InstLE I J) : OPT I ≤ OPT J := by
  obtain ⟨J₀, hJ₀, hR⟩ := h
  obtain ⟨P, hP, hc⟩ := opt_attained J hJ
  obtain ⟨P', hP', hj'⟩ := exists_restrict P J₀ (hP.1 ▸ hJ₀)
  obtain ⟨P'', hP'', hj''⟩ := exists_shrink P' I (hj' ▸ hR)
  have hpack : IsPacking I P'' := by
    refine ⟨hj'', fun b hb => ?_⟩
    obtain ⟨b', hb', hbb'⟩ := Multiset.exists_mem_of_rel_of_mem hP'' hb
    obtain ⟨b'', hb'', hb'b''⟩ := Multiset.exists_mem_of_rel_of_mem hP' hb'
    have hnn : ∀ x ∈ b'', 0 ≤ x := fun x hx =>
      (hJ x (by rw [← hP.1]; exact Multiset.mem_join.mpr ⟨b'', hb'', hx⟩)).1.le
    calc b.sum ≤ b'.sum := sum_le_of_rel hbb'
      _ ≤ b''.sum := sum_le_of_le hb'b'' hnn
      _ ≤ 1 := hP.2 b'' hb''
  have h1 := opt_le_card I P'' hpack
  rw [Multiset.card_eq_card_of_rel hP'', Multiset.card_eq_card_of_rel hP', hc] at h1
  exact h1

theorem instLE_filter (I : Multiset ℝ) (p : ℝ → Prop) [DecidablePred p] : InstLE (I.filter p) I :=
  ⟨I.filter p, Multiset.filter_le _ _, Multiset.rel_refl_of_refl_on (fun x _ => le_refl x)⟩

/-! ### LIN ≤ OPT -/

theorem count_join (t : ℝ) (P : Multiset (Multiset ℝ)) :
    P.join.count t = (P.map (Multiset.count t)).sum := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons b P ih => simp [Multiset.join_cons, ih]

theorem lpCost_nonneg_of_feasible (I : Multiset ℝ) (x : Multiset ℝ →₀ ℝ) (hx : IsLPFeasible I x) :
    0 ≤ lpCost x := Finset.sum_nonneg (fun c _ => hx.2.1 c)

theorem lin_le_lpCost (I : Multiset ℝ) (x : Multiset ℝ →₀ ℝ) (hx : IsLPFeasible I x) :
    LIN I ≤ lpCost x :=
  csInf_le ⟨0, fun _ ⟨y, hy, hz⟩ => hz ▸ lpCost_nonneg_of_feasible I y hy⟩ ⟨x, hx, rfl⟩

theorem exists_feasible_of_packing (I : Multiset ℝ) (P : Multiset (Multiset ℝ)) (hP : IsPacking I P) :
    ∃ x : Multiset ℝ →₀ ℝ, IsLPFeasible I x ∧ lpCost x ≤ (Multiset.card P : ℝ) := by
  classical
  set P' := P.filter (· ≠ 0) with hP'
  set x : Multiset ℝ →₀ ℝ := Finsupp.mapRange (fun n : ℕ => (n : ℝ)) (by simp)
    (Multiset.toFinsupp P') with hx
  have hxa : ∀ c, x c = (P'.count c : ℝ) := fun c => by simp [hx]
  have hsupp : x.support = P'.toFinset := by
    rw [hx, Finsupp.support_mapRange_of_injective (by simp) _ Nat.cast_injective]
    rfl
  have hjoin : P'.join = P.join := by
    rw [hP']
    conv_rhs => rw [← Multiset.filter_add_not (· ≠ 0) P]
    rw [Multiset.join_add]
    have : (P.filter (fun b => ¬ b ≠ 0)).join = 0 := by
      rw [Multiset.join, Multiset.sum_eq_zero]
      intro b hb
      simpa using (Multiset.mem_filter.mp hb).2
    rw [this, add_zero]
  have hfeas : IsLPFeasible I x := by
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      rw [hsupp, Multiset.mem_toFinset, hP', Multiset.mem_filter] at hc
      refine ⟨hc.2, fun t ht => ?_, hP.2 c hc.1⟩
      rw [← hP.1]; exact Multiset.mem_join.mpr ⟨c, hc.1, ht⟩
    · intro c; rw [hxa]; positivity
    · intro t _
      apply le_of_eq
      rw [hsupp]
      simp_rw [hxa]
      have := Finset.sum_multiset_map_count P' (fun c => (c.count t : ℝ))
      simp only [nsmul_eq_mul] at this
      rw [← this, ← hP.1, ← hjoin, count_join]
      simp
  have hcost : lpCost x = (Multiset.card P' : ℝ) := by
    unfold lpCost
    rw [hsupp]; simp_rw [hxa]
    exact_mod_cast Multiset.toFinset_sum_count_eq P'
  refine ⟨x, hfeas, ?_⟩
  calc lpCost x = (Multiset.card P' : ℝ) := hcost
    _ ≤ (Multiset.card P : ℝ) := by exact_mod_cast Multiset.card_le_card (Multiset.filter_le _ _)

theorem lin_le_card (I : Multiset ℝ) (P : Multiset (Multiset ℝ)) (hP : IsPacking I P) :
    LIN I ≤ (Multiset.card P : ℝ) := by
  obtain ⟨x, hx, hc⟩ := exists_feasible_of_packing I P hP
  exact (lin_le_lpCost I x hx).trans hc

theorem lin_le_opt (I : Multiset ℝ) (hI : ∀ x ∈ I, x ≤ 1) : LIN I ≤ (OPT I : ℝ) := by
  obtain ⟨P, hP, hc⟩ := opt_attained' I hI
  rw [← hc]; exact lin_le_card I P hP

/-! ### ALGORITHM 1: step (vii) -/

theorem alg1J_instance (ε : ℝ) (I : Multiset ℝ) (hI : IsInstance I) : IsInstance (alg1J ε I) :=
  fun x hx => hI x (Multiset.mem_of_mem_filter hx)

theorem alg1K_eq (ε : ℝ) (I : Multiset ℝ) :
    alg1K ε I = restK (alg1k ε I) ((alg1J ε I).sort (· ≥ ·)) := rfl

theorem alg1J_eq_zero_of_k_eq_zero (ε : ℝ) (hε : 0 < ε) (I : Multiset ℝ) (hk : alg1k ε I = 0) :
    alg1J ε I = 0 := by
  unfold alg1k at hk
  rw [Nat.ceil_eq_zero] at hk
  have h1 : ((numPieces (alg1J ε I) : ℕ) : ℝ) ≤ 0 := by
    by_contra hc
    push Not at hc
    have : 0 < (numPieces (alg1J ε I) : ℝ) * ε ^ 2 := by positivity
    linarith
  have h2 : numPieces (alg1J ε I) = 0 := by exact_mod_cast le_antisymm h1 (Nat.cast_nonneg _)
  exact Multiset.card_eq_zero.mp h2

theorem alg1K_instLE (ε : ℝ) (hε : 0 < ε) (I : Multiset ℝ) : InstLE (alg1K ε I) (alg1J ε I) := by
  by_cases hk : alg1k ε I = 0
  · have hJ := alg1J_eq_zero_of_k_eq_zero ε hε I hk
    have hK : alg1K ε I = 0 := by
      rw [alg1K_eq, hJ]; simp [restK, toChunks_nil]
    rw [hK, hJ]; exact ⟨0, le_refl _, Multiset.Rel.zero⟩
  · obtain ⟨J₀, hJ₀, hR⟩ := restK_instLE (alg1k ε I) (Nat.pos_of_ne_zero hk)
      ((alg1J ε I).sort (· ≥ ·)) (Multiset.pairwise_sort _ _)
    rw [Multiset.sort_eq] at hJ₀
    exact ⟨J₀, hJ₀, hR⟩

theorem alg1K_le_one (ε : ℝ) (hε : 0 < ε) (I : Multiset ℝ) (hI : IsInstance I) :
    ∀ x ∈ alg1K ε I, x ≤ 1 := by
  intro x hx
  obtain ⟨J₀, hJ₀, hR⟩ := alg1K_instLE ε hε I
  obtain ⟨y, hy, hxy⟩ := Multiset.exists_mem_of_rel_of_mem hR hx
  exact hxy.trans (alg1J_instance ε I hI y (Multiset.mem_of_le hJ₀ hy)).2.le

theorem opt_K_le (ε : ℝ) (hε : 0 < ε) (I : Multiset ℝ) (hI : IsInstance I) :
    OPT (alg1K ε I) ≤ OPT I :=
  (opt_mono _ _ (alg1J_instance ε I hI) (alg1K_instLE ε hε I)).trans
    (opt_mono _ _ hI (instLE_filter _ _))

theorem alg1_lpCost_le (ε : ℝ) (hε : 0 < ε) (I : Multiset ℝ) (hI : IsInstance I)
    (tr : Alg1Trace ε I) :
    lpCost tr.x ≤ (OPT I : ℝ) + 1 := by
  have h1 := tr.x_cost
  have h2 := lin_le_opt _ (alg1K_le_one ε hε I hI)
  have h3 : (OPT (alg1K ε I) : ℝ) ≤ OPT I := by exact_mod_cast opt_K_le ε hε I hI
  linarith

end KKAux


namespace KKAuxD

/-- coverage sums can be taken over any superset of the support -/
theorem sum_support_eq (z : Multiset ℝ →₀ ℝ) (s : Finset (Multiset ℝ)) (hs : z.support ⊆ s)
    (f : Multiset ℝ → ℝ) : ∑ c ∈ z.support, z c * f c = ∑ c ∈ s, z c * f c := by
  apply Finset.sum_subset hs
  intro c _ hc
  rw [Finsupp.notMem_support_iff.mp hc, zero_mul]

theorem lpCost_eq_sum (z : Multiset ℝ →₀ ℝ) (s : Finset (Multiset ℝ)) (hs : z.support ⊆ s) :
    lpCost z = ∑ c ∈ s, z c := by
  have := sum_support_eq z s hs (fun _ => 1)
  simpa [lpCost] using this

/-- If the support is larger than the number of types, the columns are dependent. -/
theorem exists_dependence (I : Multiset ℝ) (x : Multiset ℝ →₀ ℝ)
    (hlt : numSizes I < x.support.card) :
    ∃ G : Multiset ℝ → ℝ, (∀ c, c ∉ x.support → G c = 0) ∧ (∃ c ∈ x.support, G c ≠ 0) ∧
      ∀ t ∈ I.toFinset, ∑ c ∈ x.support, G c * (c.count t : ℝ) = 0 := by
  classical
  let v : x.support → (I.toFinset → ℝ) := fun c t => (c.1.count t.1 : ℝ)
  have hnli : ¬ LinearIndependent ℝ v := by
    intro hli
    have h := hli.fintype_card_le_finrank
    simp only [Fintype.card_coe, Module.finrank_fintype_fun_eq_card] at h
    unfold numSizes at hlt
    omega
  rw [Fintype.not_linearIndependent_iff] at hnli
  obtain ⟨g, hg, i, hi⟩ := hnli
  refine ⟨fun c => if h : c ∈ x.support then g ⟨c, h⟩ else 0, ?_, ?_, ?_⟩
  · intro c hc; simp [hc]
  · exact ⟨i.1, i.2, by simpa using hi⟩
  · intro t ht
    have h1 := congrFun hg ⟨t, ht⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at h1
    rw [← Finset.sum_coe_sort x.support]
    convert h1 using 2 with c
    simp

theorem feasible_shift (I : Multiset ℝ) (x : Multiset ℝ →₀ ℝ) (hx : IsLPFeasible I x)
    (G : Multiset ℝ → ℝ) (hG0 : ∀ c, c ∉ x.support → G c = 0)
    (hGdep : ∀ t ∈ I.toFinset, ∑ c ∈ x.support, G c * (c.count t : ℝ) = 0)
    (δ : ℝ) (hnn : ∀ c ∈ x.support, 0 ≤ x c + δ * G c) :
    ∃ y : Multiset ℝ →₀ ℝ, (∀ c, y c = x c + δ * G c) ∧ y.support ⊆ x.support ∧
      IsLPFeasible I y ∧ lpCost y = lpCost x + δ * ∑ c ∈ x.support, G c := by
  classical
  have hf : ∀ c, x c + δ * G c ≠ 0 → c ∈ x.support := by
    intro c hc
    by_contra h
    apply hc
    rw [Finsupp.notMem_support_iff.mp h, hG0 c h]; ring
  let y : Multiset ℝ →₀ ℝ := Finsupp.onFinset x.support (fun c => x c + δ * G c) hf
  have hy : ∀ c, y c = x c + δ * G c := fun c => Finsupp.onFinset_apply
  have hys : y.support ⊆ x.support := Finsupp.support_onFinset_subset
  refine ⟨y, hy, hys, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro c hc; exact hx.1 c (hys hc)
  · intro c
    by_cases hc : c ∈ x.support
    · rw [hy]; exact hnn c hc
    · rw [hy, Finsupp.notMem_support_iff.mp hc, hG0 c hc]; ring_nf; rfl
  · intro t ht
    rw [sum_support_eq y x.support hys]
    simp_rw [hy, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hGdep t ht]
    simpa using hx.2.2 t ht
  · rw [lpCost_eq_sum y x.support hys, lpCost_eq_sum x x.support le_rfl]
    simp_rw [hy, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem pos_of_mem_support (I : Multiset ℝ) (x : Multiset ℝ →₀ ℝ) (hx : IsLPFeasible I x)
    (c : Multiset ℝ) (hc : c ∈ x.support) : 0 < x c :=
  lt_of_le_of_ne (hx.2.1 c) (Ne.symm (Finsupp.mem_support_iff.mp hc))

/-- A basic feasible solution has at most `m(I)` nonzero coordinates. -/
theorem card_support_le_of_basic (I : Multiset ℝ) (x : Multiset ℝ →₀ ℝ)
    (hx : IsBasicFeasible I x) : x.support.card ≤ numSizes I := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨G, hG0, ⟨i, hi, hGi⟩, hGdep⟩ := exists_dependence I x hlt
  -- choose δ > 0 with δ |G c| ≤ x c on the support
  obtain ⟨c₀, hc₀, hmin⟩ := Finset.exists_min_image x.support (fun c => x c / (|G c| + 1)) ⟨i, hi⟩
  set δ := x c₀ / (|G c₀| + 1) with hδ
  have hδpos : 0 < δ := by
    have := pos_of_mem_support I x hx.1 c₀ hc₀
    positivity
  have hδle : ∀ c ∈ x.support, δ * |G c| ≤ x c := by
    intro c hc
    have h1 : δ ≤ x c / (|G c| + 1) := hmin c hc
    have h2 : 0 < |G c| + 1 := by positivity
    have h3 : δ * (|G c| + 1) ≤ x c := by rwa [le_div_iff₀ h2] at h1
    nlinarith [hδpos, abs_nonneg (G c)]
  have hnn1 : ∀ c ∈ x.support, 0 ≤ x c + δ * G c := by
    intro c hc; have := hδle c hc
    have : -|G c| ≤ G c := neg_abs_le _
    nlinarith
  have hnn2 : ∀ c ∈ x.support, 0 ≤ x c + (-δ) * G c := by
    intro c hc; have := hδle c hc
    have : G c ≤ |G c| := le_abs_self _
    nlinarith
  obtain ⟨y1, hy1, -, hf1, -⟩ := feasible_shift I x hx.1 G hG0 hGdep δ hnn1
  obtain ⟨y2, hy2, -, hf2, -⟩ := feasible_shift I x hx.1 G hG0 hGdep (-δ) hnn2
  let z : Multiset ℝ →₀ ℝ := y1 - x
  have hz1 : x + z = y1 := by simp [z]
  have hz2 : x - z = y2 := by
    ext c; simp [z, hy1, hy2]; ring
  have := hx.2 z (hz1 ▸ hf1) (hz2 ▸ hf2)
  have h := congrArg (fun f => f i) this
  simp [z, hy1] at h
  rcases h with h | h
  · linarith
  · exact hGi h

theorem exists_pos_dependence (I : Multiset ℝ) (x : Multiset ℝ →₀ ℝ)
    (hlt : numSizes I < x.support.card) :
    ∃ G : Multiset ℝ → ℝ, (∀ c, c ∉ x.support → G c = 0) ∧ (∃ c ∈ x.support, 0 < G c) ∧
      (∀ t ∈ I.toFinset, ∑ c ∈ x.support, G c * (c.count t : ℝ) = 0) ∧
      0 ≤ ∑ c ∈ x.support, G c := by
  obtain ⟨G₀, hG0, ⟨i, hi, hGi⟩, hGdep⟩ := exists_dependence I x hlt
  have key : ∀ G : Multiset ℝ → ℝ, G i ≠ 0 → 0 ≤ ∑ c ∈ x.support, G c → ∃ c ∈ x.support, 0 < G c := by
    intro G hGi hs
    by_contra hc
    push Not at hc
    have h1 : ∑ c ∈ x.support, G c = 0 := le_antisymm (Finset.sum_nonpos hc) hs
    have := (Finset.sum_eq_zero_iff_of_nonpos hc).mp h1 i hi
    exact hGi this
  by_cases hs : 0 ≤ ∑ c ∈ x.support, G₀ c
  · exact ⟨G₀, hG0, key G₀ hGi hs, hGdep, hs⟩
  · push Not at hs
    refine ⟨fun c => - G₀ c, fun c hc => by simp [hG0 c hc], key _ (by simpa using hGi) ?_, ?_, ?_⟩
    · rw [Finset.sum_neg_distrib]; linarith
    · intro t ht
      have := hGdep t ht
      simp only [neg_mul, Finset.sum_neg_distrib, this, neg_zero]
    · rw [Finset.sum_neg_distrib]; linarith

/-- Every feasible solution can be replaced by one of no larger cost with at most `m(I)`
nonzero coordinates. -/
theorem reduce_support (I : Multiset ℝ) : ∀ n : ℕ, ∀ x : Multiset ℝ →₀ ℝ,
    x.support.card = n → IsLPFeasible I x →
    ∃ x' : Multiset ℝ →₀ ℝ, IsLPFeasible I x' ∧ lpCost x' ≤ lpCost x ∧
      x'.support.card ≤ numSizes I := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hn hx
  by_cases hle : x.support.card ≤ numSizes I
  · exact ⟨x, hx, le_rfl, hle⟩
  push Not at hle
  obtain ⟨G, hG0, ⟨i, hi, hGi⟩, hGdep, hsum⟩ := exists_pos_dependence I x hle
  obtain ⟨c₀, hc₀, hmin⟩ := Finset.exists_min_image (x.support.filter (fun c => 0 < G c))
    (fun c => x c / G c) ⟨i, Finset.mem_filter.mpr ⟨hi, hGi⟩⟩
  rw [Finset.mem_filter] at hc₀
  set δ := x c₀ / G c₀ with hδ
  have hδ0 : 0 ≤ δ := div_nonneg (hx.2.1 c₀) hc₀.2.le
  have hnn : ∀ c ∈ x.support, 0 ≤ x c + (-δ) * G c := by
    intro c hc
    by_cases hg : 0 < G c
    · have h1 : δ ≤ x c / G c := hmin c (Finset.mem_filter.mpr ⟨hc, hg⟩)
      rw [le_div_iff₀ hg] at h1
      linarith
    · push Not at hg
      have := hx.2.1 c
      nlinarith
  obtain ⟨y, hy, hys, hyf, hyc⟩ := feasible_shift I x hx G hG0 hGdep (-δ) hnn
  have hy0 : y c₀ = 0 := by
    rw [hy, hδ, neg_mul, div_mul_cancel₀ _ hc₀.2.ne']; ring
  have hsub : y.support ⊂ x.support := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hys, fun h => ?_⟩
    have : c₀ ∈ y.support := h ▸ hc₀.1
    exact (Finsupp.mem_support_iff.mp this) hy0
  have hlt : y.support.card < n := hn ▸ Finset.card_lt_card hsub
  obtain ⟨x', hx', hc', hs'⟩ := ih _ hlt y rfl hyf
  refine ⟨x', hx', ?_, hs'⟩
  rw [hyc] at hc'
  nlinarith

end KKAuxD

namespace KKAuxD
open KKAux

theorem repl_sum_card (s : Finset (Multiset ℝ)) (n : Multiset ℝ → ℕ) :
    Multiset.card (∑ c ∈ s, Multiset.replicate (n c) c) = ∑ c ∈ s, n c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.card_add, ih]; simp

theorem repl_sum_count (s : Finset (Multiset ℝ)) (n : Multiset ℝ → ℕ) (t : ℝ) :
    ((∑ c ∈ s, Multiset.replicate (n c) c).join.count t : ℝ) =
      ∑ c ∈ s, (n c : ℝ) * (c.count t : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.join_add, Multiset.count_add,
      Nat.cast_add, ih]
    congr 1
    rw [count_join]
    simp

theorem repl_sum_mem (s : Finset (Multiset ℝ)) (n : Multiset ℝ → ℕ) (b : Multiset ℝ)
    (hb : b ∈ ∑ c ∈ s, Multiset.replicate (n c) c) : b ∈ s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hb
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.mem_add] at hb
    rcases hb with hb | hb
    · rw [Multiset.eq_of_mem_replicate hb]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (ih hb)

/-- An over-packing (bins of load ≤ 1 with nonnegative pieces whose union contains `I`) can be
trimmed to a packing of `I` with the same number of bins. -/
theorem packing_of_overpacking (I : Multiset ℝ) (Q : Multiset (Multiset ℝ))
    (hQ : ∀ b ∈ Q, b.sum ≤ 1) (hnn : ∀ b ∈ Q, ∀ y ∈ b, 0 ≤ y) (hle : I ≤ Q.join) :
    ∃ P, IsPacking I P ∧ Multiset.card P = Multiset.card Q := by
  obtain ⟨P, hR, hj⟩ := exists_restrict Q I hle
  refine ⟨P, ⟨hj, fun b hb => ?_⟩, Multiset.card_eq_card_of_rel hR⟩
  obtain ⟨b', hb', hbb'⟩ := Multiset.exists_mem_of_rel_of_mem hR hb
  exact (sum_le_of_le hbb' (hnn b' hb')).trans (hQ b' hb')

theorem config_sum_eq (I : Multiset ℝ) (c : Multiset ℝ) (hc : ∀ t ∈ c, t ∈ I) :
    c.sum = ∑ t ∈ I.toFinset, t * (c.count t : ℝ) := by
  classical
  rw [Finset.sum_multiset_count_of_subset c I.toFinset (fun t ht => by
    simp only [Multiset.mem_toFinset] at ht ⊢; exact hc t ht)]
  simp [nsmul_eq_mul, mul_comm]

/-- Rounding a feasible solution with at most `m(I)` nonzero coordinates. -/
theorem round_packing (I : Multiset ℝ) (hI : IsInstance I) (x : Multiset ℝ →₀ ℝ)
    (hx : IsLPFeasible I x) (hs : x.support.card ≤ numSizes I) :
    ∃ P, IsPacking I P ∧
      (Multiset.card P : ℝ) ≤ lpCost x + ((numSizes I : ℝ) + 1) / 2 := by
  classical
  set F := x.support with hF
  have hconf : ∀ c ∈ F, IsConfiguration I c := hx.1
  have hnnF : ∀ b ∈ F, ∀ y ∈ b, 0 ≤ y := fun b hb y hy => (hI y ((hconf b hb).2.1 y hy)).1.le
  set A : ℝ := ∑ c ∈ F, (⌊x c⌋₊ : ℝ) with hA
  set Fr : ℝ := ∑ c ∈ F, (x c - ⌊x c⌋₊) with hFr
  have hcost : lpCost x = A + Fr := by
    unfold lpCost; rw [hA, hFr, ← Finset.sum_add_distrib]; simp [hF]
  have hfrac_nn : ∀ c, 0 ≤ x c - ⌊x c⌋₊ := fun c => sub_nonneg.mpr (Nat.floor_le (hx.2.1 c))
  have hFr_nn : 0 ≤ Fr := Finset.sum_nonneg (fun c _ => hfrac_nn c)
  have hm : (F.card : ℝ) ≤ numSizes I := by exact_mod_cast hs
  by_cases hcase : (numSizes I : ℝ) - 1 ≤ 2 * Fr
  · -- round every coordinate up
    set Qc := ∑ c ∈ F, Multiset.replicate ⌈x c⌉₊ c with hQc
    have hle : I ≤ Qc.join := by
      rw [Multiset.le_iff_count]
      intro t
      by_cases ht : t ∈ I.toFinset
      · have h1 := hx.2.2 t ht
        have h2 : ((Qc.join.count t : ℕ) : ℝ) = ∑ c ∈ F, (⌈x c⌉₊ : ℝ) * (c.count t : ℝ) :=
          repl_sum_count F _ t
        have h3 : ∑ c ∈ F, x c * (c.count t : ℝ) ≤ ∑ c ∈ F, (⌈x c⌉₊ : ℝ) * (c.count t : ℝ) :=
          Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _))
        exact_mod_cast (h1.trans (h3.trans h2.symm.le))
      · rw [Multiset.count_eq_zero_of_notMem (by simpa using ht)]; exact Nat.zero_le _
    obtain ⟨P, hP, hcard⟩ := packing_of_overpacking I Qc
      (fun b hb => (hconf b (repl_sum_mem F _ b hb)).2.2)
      (fun b hb => hnnF b (repl_sum_mem F _ b hb)) hle
    refine ⟨P, hP, ?_⟩
    rw [hcard, hQc, repl_sum_card]
    have h4 : ((∑ c ∈ F, ⌈x c⌉₊ : ℕ) : ℝ) ≤ A + F.card := by
      push_cast
      rw [hA, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun c _ => by
        have := Nat.ceil_le_floor_add_one (x c)
        exact_mod_cast this)
    rw [hcost]; linarith
  · push Not at hcase
    -- round down, pack the rest with Lemma 1
    set Qf := ∑ c ∈ F, Multiset.replicate ⌊x c⌋₊ c with hQf
    set I' := I - Qf.join with hI'
    have hI'le : I' ≤ I := tsub_le_self
    have hI'inst : IsInstance I' := fun y hy => hI y (Multiset.mem_of_le hI'le hy)
    obtain ⟨P₂, hP₂, hc₂⟩ := opt_attained I' hI'inst
    have hL1 := opt_le_two_size_add_one I' hI'inst
    -- SIZE I' ≤ Fr
    have hsize : SIZE I' ≤ Fr := by
      have e1 : SIZE I' = ∑ t ∈ I.toFinset, t * (I'.count t : ℝ) := by
        unfold SIZE
        rw [Finset.sum_multiset_count_of_subset I' I.toFinset (fun t ht => by
          simp only [Multiset.mem_toFinset] at ht ⊢; exact Multiset.mem_of_le hI'le ht)]
        simp [nsmul_eq_mul, mul_comm]
      have hcnt : ∀ t ∈ I.toFinset, (I'.count t : ℝ) ≤
          ∑ c ∈ F, (x c - ⌊x c⌋₊) * (c.count t : ℝ) := by
        intro t ht
        rw [hI', Multiset.count_sub]
        have h1 := hx.2.2 t ht
        have h2 : ((Qf.join.count t : ℕ) : ℝ) = ∑ c ∈ F, (⌊x c⌋₊ : ℝ) * (c.count t : ℝ) :=
          repl_sum_count F _ t
        have h3 : ∑ c ∈ F, (x c - ⌊x c⌋₊) * (c.count t : ℝ) =
            ∑ c ∈ F, x c * (c.count t : ℝ) - ∑ c ∈ F, (⌊x c⌋₊ : ℝ) * (c.count t : ℝ) := by
          rw [← Finset.sum_sub_distrib]; congr 1; ext c; ring
        have h4 : 0 ≤ ∑ c ∈ F, (x c - ⌊x c⌋₊) * (c.count t : ℝ) :=
          Finset.sum_nonneg (fun c _ => mul_nonneg (hfrac_nn c) (Nat.cast_nonneg _))
        by_cases hb : I.count t ≤ Qf.join.count t
        · rw [Nat.sub_eq_zero_of_le hb]; simpa using h4
        · push Not at hb
          rw [Nat.cast_sub hb.le, h3, h2]
          linarith
      rw [e1]
      calc ∑ t ∈ I.toFinset, t * (I'.count t : ℝ)
          ≤ ∑ t ∈ I.toFinset, t * ∑ c ∈ F, (x c - ⌊x c⌋₊) * (c.count t : ℝ) :=
            Finset.sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (hcnt t ht)
              (hI t (by simpa using ht)).1.le)
        _ = ∑ c ∈ F, (x c - ⌊x c⌋₊) * ∑ t ∈ I.toFinset, t * (c.count t : ℝ) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            congr 1; ext c; congr 1; ext t; ring
        _ = ∑ c ∈ F, (x c - ⌊x c⌋₊) * c.sum := by
            exact Finset.sum_congr rfl (fun c hc => by rw [config_sum_eq I c (hconf c hc).2.1])
        _ ≤ ∑ c ∈ F, (x c - ⌊x c⌋₊) * 1 :=
            Finset.sum_le_sum (fun c hc => mul_le_mul_of_nonneg_left (hconf c hc).2.2 (hfrac_nn c))
        _ = Fr := by simp [hFr]
    have hle : I ≤ (Qf + P₂).join := by
      rw [Multiset.join_add, hP₂.1]
      exact le_add_tsub
    have hnnP₂ : ∀ b ∈ P₂, ∀ y ∈ b, 0 ≤ y := fun b hb y hy =>
      (hI'inst y (by rw [← hP₂.1]; exact Multiset.mem_join.mpr ⟨b, hb, hy⟩)).1.le
    obtain ⟨P, hP, hcard⟩ := packing_of_overpacking I (Qf + P₂)
      (fun b hb => by
        rcases Multiset.mem_add.mp hb with hb | hb
        · exact (hconf b (repl_sum_mem F _ b hb)).2.2
        · exact hP₂.2 b hb)
      (fun b hb => by
        rcases Multiset.mem_add.mp hb with hb | hb
        · exact hnnF b (repl_sum_mem F _ b hb)
        · exact hnnP₂ b hb) hle
    refine ⟨P, hP, ?_⟩
    rw [hcard, Multiset.card_add, hQf, repl_sum_card, hc₂]
    push_cast
    rw [← hA, hcost]
    linarith

end KKAuxD

namespace KKAuxD
open KKAux

theorem lp_nonempty (I : Multiset ℝ) (hI : IsInstance I) :
    {z : ℝ | ∃ x : Multiset ℝ →₀ ℝ, IsLPFeasible I x ∧ lpCost x = z}.Nonempty := by
  obtain ⟨P, hP⟩ := packing_exists' I (fun y hy => (hI y hy).2.le)
  obtain ⟨x, hx, -⟩ := exists_feasible_of_packing I P hP
  exact ⟨_, x, hx, rfl⟩

theorem size_le_lpCost (I : Multiset ℝ) (hI : IsInstance I) (x : Multiset ℝ →₀ ℝ)
    (hx : IsLPFeasible I x) : SIZE I ≤ lpCost x := by
  classical
  have e1 : SIZE I = ∑ t ∈ I.toFinset, t * (I.count t : ℝ) := by
    unfold SIZE
    rw [Finset.sum_multiset_count I]
    simp [nsmul_eq_mul, mul_comm]
  rw [e1]
  calc ∑ t ∈ I.toFinset, t * (I.count t : ℝ)
      ≤ ∑ t ∈ I.toFinset, t * ∑ c ∈ x.support, x c * (c.count t : ℝ) :=
        Finset.sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (hx.2.2 t ht)
          (hI t (by simpa using ht)).1.le)
    _ = ∑ c ∈ x.support, x c * ∑ t ∈ I.toFinset, t * (c.count t : ℝ) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        congr 1; ext c; congr 1; ext t; ring
    _ = ∑ c ∈ x.support, x c * c.sum :=
        Finset.sum_congr rfl (fun c hc => by rw [config_sum_eq I c (hx.1 c hc).2.1])
    _ ≤ ∑ c ∈ x.support, x c * 1 :=
        Finset.sum_le_sum (fun c hc => mul_le_mul_of_nonneg_left (hx.1 c hc).2.2 (hx.2.1 c))
    _ = lpCost x := by simp [lpCost]

theorem opt_le_lpCost_add (I : Multiset ℝ) (hI : IsInstance I) (x : Multiset ℝ →₀ ℝ)
    (hx : IsLPFeasible I x) : (OPT I : ℝ) ≤ lpCost x + ((numSizes I : ℝ) + 1) / 2 := by
  obtain ⟨x', hx', hc', hs'⟩ := reduce_support I _ x rfl hx
  obtain ⟨P, hP, hcard⟩ := round_packing I hI x' hx' hs'
  have := opt_le_card I P hP
  have h2 : (OPT I : ℝ) ≤ Multiset.card P := by exact_mod_cast this
  linarith

theorem lemma2 (I : Multiset ℝ) (hI : IsInstance I) :
    SIZE I ≤ LIN I ∧ LIN I ≤ (OPT I : ℝ) ∧
      (OPT I : ℝ) ≤ LIN I + ((numSizes I : ℝ) + 1) / 2 := by
  refine ⟨?_, lin_le_opt I (fun y hy => (hI y hy).2.le), ?_⟩
  · exact le_csInf (lp_nonempty I hI) (fun z ⟨x, hx, hz⟩ => hz ▸ size_le_lpCost I hI x hx)
  · have : (OPT I : ℝ) - ((numSizes I : ℝ) + 1) / 2 ≤ LIN I :=
      le_csInf (lp_nonempty I hI) (fun z ⟨x, hx, hz⟩ => by
        have := opt_le_lpCost_add I hI x hx; rw [← hz]; linarith)
    linarith

theorem corollary1 (I : Multiset ℝ) (hI : IsInstance I)
    (x : Multiset ℝ →₀ ℝ) (hx : IsBasicFeasible I x) :
    ∃ P : Multiset (Multiset ℝ), IsPacking I P ∧
      (Multiset.card P : ℝ) ≤ lpCost x + ((numSizes I : ℝ) + 1) / 2 :=
  round_packing I hI x hx.1 (card_support_le_of_basic I x hx)

end KKAuxD

namespace KKAuxE
open KKAux KKAuxD

/-- linear functional `z ↦ ∑_c z_c f(c)` -/
noncomputable def lsum (z : Multiset ℝ →₀ ℝ) (f : Multiset ℝ → ℝ) : ℝ := z.sum (fun c v => v * f c)

theorem lsum_eq (z : Multiset ℝ →₀ ℝ) (f : Multiset ℝ → ℝ) :
    ∑ c ∈ z.support, z c * f c = lsum z f := rfl

theorem lpCost_eq_lsum (z : Multiset ℝ →₀ ℝ) : lpCost z = lsum z (fun _ => 1) := by
  simp [lpCost, lsum, Finsupp.sum]

theorem lsum_add (z₁ z₂ : Multiset ℝ →₀ ℝ) (f : Multiset ℝ → ℝ) :
    lsum (z₁ + z₂) f = lsum z₁ f + lsum z₂ f := by
  unfold lsum
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

theorem lsum_smul (r : ℝ) (z : Multiset ℝ →₀ ℝ) (f : Multiset ℝ → ℝ) :
    lsum (r • z) f = r * lsum z f := by
  unfold lsum
  rw [Finsupp.sum_smul_index (fun _ => by simp), Finsupp.mul_sum]
  congr 1; ext c v; ring

theorem lsum_mapDomain (φ : Multiset ℝ → Multiset ℝ) (z : Multiset ℝ →₀ ℝ) (f : Multiset ℝ → ℝ) :
    lsum (Finsupp.mapDomain φ z) f = lsum z (fun c => f (φ c)) := by
  unfold lsum
  exact Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)

theorem mapDomain_nonneg (φ : Multiset ℝ → Multiset ℝ) (z : Multiset ℝ →₀ ℝ) (hz : ∀ c, 0 ≤ z c)
    (c : Multiset ℝ) : 0 ≤ Finsupp.mapDomain φ z c := by
  unfold Finsupp.mapDomain
  rw [Finsupp.sum_apply]
  apply Finset.sum_nonneg
  intro c' _
  simp only [Finsupp.single_apply]
  split_ifs
  · exact hz c'
  · exact le_refl 0

theorem lsum_nonneg (z : Multiset ℝ →₀ ℝ) (hz : ∀ c, 0 ≤ z c) (f : Multiset ℝ → ℝ)
    (hf : ∀ c, 0 ≤ f c) : 0 ≤ lsum z f :=
  Finset.sum_nonneg (fun c _ => mul_nonneg (hz c) (hf c))

/-! ### replacing all copies of `b` by `a` in a configuration -/

noncomputable def repl (a b : ℝ) (c : Multiset ℝ) : Multiset ℝ :=
  c.map (fun u => if u = b then a else u)

theorem count_repl (a b : ℝ) (hab : a ≠ b) (c : Multiset ℝ) (t : ℝ) :
    (repl a b c).count t =
      if t = a then c.count a + c.count b else if t = b then 0 else c.count t := by
  unfold repl
  induction c using Multiset.induction_on with
  | empty => split_ifs <;> simp
  | cons u c ih =>
    rw [Multiset.map_cons, Multiset.count_cons, ih, Multiset.count_cons, Multiset.count_cons,
      Multiset.count_cons]
    by_cases hu : u = b
    · subst hu
      by_cases ht : t = a
      · subst ht; simp [hab]; omega
      · by_cases htb : t = u
        · subst htb; simp [Ne.symm hab, ht]
        · simp [ht, htb]
    · by_cases ht : t = a
      · subst ht
        by_cases hua : u = t
        · subst hua; simp [hu, Ne.symm hu]; omega
        · simp [hu, Ne.symm hua, hua, Ne.symm hu]
      · by_cases htb : t = b
        · subst htb; simp [hu, ht, Ne.symm hu]
        · simp [hu, ht, htb, Ne.symm hu]

theorem lin_replace (M : Multiset ℝ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hN : IsInstance (b ::ₘ M)) :
    LIN (a ::ₘ M) ≤ LIN (b ::ₘ M) := by
  classical
  rcases eq_or_lt_of_le hab with h | hlt
  · rw [h]
  have hne : a ≠ b := hlt.ne
  set N := b ::ₘ M with hN'
  set N' := a ::ₘ M with hN''
  apply le_csInf (lp_nonempty N hN)
  rintro z ⟨x, hx, rfl⟩
  set β : ℕ := N.count b with hβ
  have hβ1 : 1 ≤ β := by rw [hβ, hN', Multiset.count_cons_self]; omega
  have hβpos : (0 : ℝ) < β := by exact_mod_cast hβ1
  set r : ℝ := 1 / β with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by rw [hr, div_le_one hβpos]; exact_mod_cast hβ1
  set y : Multiset ℝ →₀ ℝ := (1 - r) • x + r • Finsupp.mapDomain (repl a b) x with hy
  have hcov : ∀ f : Multiset ℝ → ℝ,
      lsum y f = (1 - r) * lsum x f + r * lsum x (fun c => f (repl a b c)) := by
    intro f; rw [hy, lsum_add, lsum_smul, lsum_smul, lsum_mapDomain]
  have hxnn := hx.2.1
  have hcovx : ∀ t, 0 ≤ lsum x (fun c => (c.count t : ℝ)) :=
    fun t => lsum_nonneg x hxnn _ (fun _ => Nat.cast_nonneg _)
  have hfeas : IsLPFeasible N' y := by
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      have hsub := Finsupp.support_add hc
      rcases Finset.mem_union.mp hsub with h1 | h1
      · -- c in the support of (1-r) • x : then r < 1, so β ≥ 2
        have h1' := Finsupp.support_smul h1
        have hr1' : r < 1 := by
          by_contra hcon
          have : r = 1 := le_antisymm hr1 (not_lt.mp hcon)
          rw [Finsupp.mem_support_iff, Finsupp.smul_apply, this, sub_self, zero_smul] at h1
          exact h1 rfl
        have hβ2 : 2 ≤ β := by
          by_contra hcon
          have : β = 1 := by omega
          apply (lt_irrefl (1 : ℝ)); calc (1 : ℝ) = r := by rw [hr, this]; simp
            _ < 1 := hr1'
        obtain ⟨hc0, hcm, hcs⟩ := hx.1 c h1'
        refine ⟨hc0, fun t ht => ?_, hcs⟩
        have htN := hcm t ht
        rw [hN', Multiset.mem_cons] at htN
        rw [hN'', Multiset.mem_cons]
        right
        rcases htN with rfl | htM
        · have : 1 ≤ M.count t := by
            have := hβ2; rw [hβ, hN', Multiset.count_cons_self] at this; omega
          exact Multiset.count_pos.mp this
        · exact htM
      · have h1' := Finsupp.support_smul h1
        have h2 := Finsupp.mapDomain_support h1'
        obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp h2
        obtain ⟨hc0, hcm, hcs⟩ := hx.1 c' hc'
        refine ⟨by simpa [repl] using hc0, fun t ht => ?_, ?_⟩
        · unfold repl at ht
          obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp ht
          rw [hN'', Multiset.mem_cons]
          by_cases hub : u = b
          · left; simp [hub]
          · right
            have := hcm u hu
            rw [hN', Multiset.mem_cons] at this
            simp only [hub, if_false]
            rcases this with h | h
            · exact absurd h hub
            · exact h
        · refine le_trans ?_ hcs
          unfold repl
          calc (c'.map (fun u => if u = b then a else u)).sum ≤ (c'.map id).sum :=
                Multiset.sum_map_le_sum_map _ _ (fun u _ => by split_ifs with h <;> simp [h, hab])
            _ = c'.sum := by simp
    · intro c
      rw [hy, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
      have := mapDomain_nonneg (repl a b) x hxnn c
      have := hxnn c
      nlinarith
    · intro t ht
      rw [lsum_eq, hcov]
      have hxb : (β : ℝ) ≤ lsum x (fun c => (c.count b : ℝ)) := by
        rw [← lsum_eq]; exact hx.2.2 b (by simp [hN'])
      have hxt : ∀ t, ((N.count t : ℕ) : ℝ) ≤ lsum x (fun c => (c.count t : ℝ)) := by
        intro t
        by_cases htN : t ∈ N.toFinset
        · rw [← lsum_eq]; exact hx.2.2 t htN
        · rw [Multiset.count_eq_zero_of_notMem (by simpa using htN)]; simpa using hcovx t
      have hrβ : r * β = 1 := by rw [hr]; field_simp
      by_cases hta : t = a
      · subst hta
        have e : lsum x (fun c => ((repl t b c).count t : ℝ)) =
            lsum x (fun c => (c.count t : ℝ)) + lsum x (fun c => (c.count b : ℝ)) := by
          unfold lsum; rw [← Finsupp.sum_add]; congr 1; ext c v
          dsimp only
          rw [count_repl t b hne c t, if_pos rfl]; push_cast; ring
        rw [e]
        have h1 := hxt t
        have hcnt : N'.count t = N.count t + 1 := by
          rw [hN'', hN', Multiset.count_cons_self, Multiset.count_cons_of_ne hne]
        rw [hcnt]; push_cast
        nlinarith
      · by_cases htb : t = b
        · subst htb
          have e : lsum x (fun c => ((repl a t c).count t : ℝ)) = 0 := by
            unfold lsum; simp [count_repl a t hne, Ne.symm hne]
          rw [e]
          have hcnt : (N'.count t : ℝ) = β - 1 := by
            rw [hN'', Multiset.count_cons_of_ne (Ne.symm hne), hβ, hN', Multiset.count_cons_self]
            push_cast; ring
          rw [hcnt]
          have : (1 - r) * β ≤ (1 - r) * lsum x (fun c => (c.count t : ℝ)) :=
            mul_le_mul_of_nonneg_left hxb (by linarith)
          nlinarith
        · have e : lsum x (fun c => ((repl a b c).count t : ℝ)) = lsum x (fun c => (c.count t : ℝ)) := by
            unfold lsum; congr 1; ext c v; dsimp only; rw [count_repl a b hne c t, if_neg hta, if_neg htb]
          rw [e]
          have hcnt : N'.count t = N.count t := by
            rw [hN'', hN', Multiset.count_cons_of_ne hta, Multiset.count_cons_of_ne htb]
          rw [hcnt]
          have := hxt t
          linarith
  have hcost : lpCost y = lpCost x := by
    rw [lpCost_eq_lsum, lpCost_eq_lsum, hcov]
    ring
  calc LIN N' ≤ lpCost y := lin_le_lpCost N' y hfeas
    _ = lpCost x := hcost

/-! ### LIN under sub-multisets -/

theorem lin_sub (J₀ J : Multiset ℝ) (h : J₀ ≤ J) (hJ : IsInstance J) : LIN J₀ ≤ LIN J := by
  classical
  apply le_csInf (lp_nonempty J hJ)
  rintro z ⟨x, hx, rfl⟩
  set ψ : Multiset ℝ → Multiset ℝ := fun c => c.filter (· ∈ J₀) with hψ
  set w := Finsupp.mapDomain ψ x with hw
  set y := Finsupp.erase 0 w with hy
  have hwnn : ∀ c, 0 ≤ w c := mapDomain_nonneg ψ x hx.2.1
  have hyw : ∀ c, c ≠ 0 → y c = w c := fun c hc => Finsupp.erase_ne hc
  have hy0 : y 0 = 0 := Finsupp.erase_same
  have hys : y.support ⊆ w.support := by rw [hy, Finsupp.support_erase]; exact Finset.erase_subset _ _
  have hfeas : IsLPFeasible J₀ y := by
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      have hc0 : c ≠ 0 := by
        intro h0; rw [h0] at hc; exact (Finsupp.mem_support_iff.mp hc) hy0
      have h2 := Finsupp.mapDomain_support (hys hc)
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨-, hcm, hcs⟩ := hx.1 c' hc'
      refine ⟨hc0, fun t ht => (Multiset.mem_filter.mp ht).2, ?_⟩
      exact (sum_le_of_le (Multiset.filter_le _ _) (fun u hu => (hJ u (hcm u hu)).1.le)).trans hcs
    · intro c
      by_cases hc : c = 0
      · rw [hc, hy0]
      · rw [hyw c hc]; exact hwnn c
    · intro t ht
      have e1 : ∑ c ∈ y.support, y c * (c.count t : ℝ) = lsum w (fun c => (c.count t : ℝ)) := by
        rw [sum_support_eq y w.support hys, lsum]
        unfold Finsupp.sum
        apply Finset.sum_congr rfl
        intro c _
        by_cases hc : c = 0
        · rw [hc]; simp
        · rw [hyw c hc]
      rw [e1, hw, lsum_mapDomain]
      have e2 : lsum x (fun c => ((ψ c).count t : ℝ)) = lsum x (fun c => (c.count t : ℝ)) := by
        unfold lsum; congr 1; ext c v; dsimp only
        rw [hψ, Multiset.count_filter_of_pos (Multiset.mem_toFinset.mp ht)]
      rw [e2, ← lsum_eq]
      have htJ : t ∈ J.toFinset := Multiset.mem_toFinset.mpr (Multiset.mem_of_le h (Multiset.mem_toFinset.mp ht))
      have := hx.2.2 t htJ
      have hc : J₀.count t ≤ J.count t := Multiset.count_le_of_le t h
      have : (J₀.count t : ℝ) ≤ J.count t := by exact_mod_cast hc
      linarith
  have hcost : lpCost y ≤ lpCost x := by
    have e : lpCost x = lpCost w := by
      rw [lpCost_eq_lsum, lpCost_eq_lsum, hw, lsum_mapDomain]
    rw [e, lpCost_eq_sum y w.support hys, lpCost_eq_sum w w.support le_rfl]
    apply Finset.sum_le_sum
    intro c _
    by_cases hc : c = 0
    · rw [hc, hy0]; exact hwnn 0
    · rw [hyw c hc]
  exact (lin_le_lpCost J₀ y hfeas).trans hcost

/-! ### LIN under piecewise decrease -/

theorem lin_rel (I J₀ : Multiset ℝ) (h : Multiset.Rel (· ≤ ·) I J₀) (hIpos : ∀ x ∈ I, 0 < x) :
    ∀ K : Multiset ℝ, IsInstance (K + J₀) → LIN (K + I) ≤ LIN (K + J₀) := by
  induction h with
  | zero => intro K _; simp
  | @cons a b I₁ J₁ hab hrel ih =>
    intro K hK
    have ha : 0 < a := hIpos a (Multiset.mem_cons_self _ _)
    have e1 : K + a ::ₘ I₁ = (a ::ₘ K) + I₁ := by rw [Multiset.add_cons, Multiset.cons_add]
    have e2 : (a ::ₘ K) + J₁ = a ::ₘ (K + J₁) := by rw [Multiset.cons_add]
    have e3 : K + b ::ₘ J₁ = b ::ₘ (K + J₁) := by rw [Multiset.add_cons]
    rw [e3] at hK
    have hK' : IsInstance ((a ::ₘ K) + J₁) := by
      rw [e2]
      intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact ⟨ha, lt_of_le_of_lt hab (hK b (Multiset.mem_cons_self _ _)).2⟩
      · exact hK y (Multiset.mem_cons_of_mem hy)
    have h1 := ih (fun x hx => hIpos x (Multiset.mem_cons_of_mem hx)) (a ::ₘ K) hK'
    rw [e1, e3]
    rw [e2] at h1
    exact h1.trans (lin_replace (K + J₁) a b ha hab hK)

theorem lin_mono (I J : Multiset ℝ) (hI : IsInstance I) (hJ : IsInstance J) (h : InstLE I J) :
    LIN I ≤ LIN J := by
  obtain ⟨J₀, hJ₀, hR⟩ := h
  have hJ₀i : IsInstance J₀ := fun y hy => hJ y (Multiset.mem_of_le hJ₀ hy)
  have h1 := lin_rel I J₀ hR (fun x hx => (hI x hx).1) 0 (by simpa using hJ₀i)
  simp only [zero_add] at h1
  exact h1.trans (lin_sub J₀ J hJ₀ hJ)

theorem size_mono (I J : Multiset ℝ) (hJ : IsInstance J) (h : InstLE I J) : SIZE I ≤ SIZE J := by
  obtain ⟨J₀, hJ₀, hR⟩ := h
  exact (sum_le_of_rel hR).trans (sum_le_of_le hJ₀ (fun y hy => (hJ y hy).1.le))

theorem instLE_monotone (I J : Multiset ℝ) (hI : IsInstance I) (hJ : IsInstance J)
    (hIJ : InstLE I J) :
    OPT I ≤ OPT J ∧ LIN I ≤ LIN J ∧ SIZE I ≤ SIZE J :=
  ⟨opt_mono I J hJ hIJ, lin_mono I J hI hJ hIJ, size_mono I J hJ hIJ⟩

end KKAuxE

namespace KKAuxF
open KKAux KKAuxD KKAuxE

theorem restK_mem (k : ℕ) (hk : 0 < k) :
    ∀ (l : List ℝ), ∀ x ∈ restK k l, x ∈ l := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  intro x hx
  rw [restK_eq k hk] at hx
  by_cases h2 : l.drop k = []
  · rw [if_pos h2] at hx; simp at hx
  rw [if_neg h2] at hx
  have hlen : (l.drop k).length < n := by
    have : l ≠ [] := by intro h; subst h; simp at h2
    have : 0 < l.length := List.length_pos_iff.mpr this
    simp only [List.length_drop]; omega
  rcases Multiset.mem_add.mp hx with hx | hx
  · unfold roundUpGroup at hx
    rw [Multiset.eq_of_mem_replicate hx]
    obtain ⟨z, zs, hz⟩ : ∃ z zs, l.drop k = z :: zs := List.exists_cons_of_ne_nil h2
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have : ((l.drop k).take k).headD 0 = z := by rw [hz, hk']; simp
    rw [this]
    exact (List.drop_sublist k l).subset (by rw [hz]; simp)
  · exact (List.drop_sublist k l).subset (ih _ hlen (l.drop k) rfl x hx)

theorem drop_rel_restK (k : ℕ) (hk : 0 < k) :
    ∀ (l : List ℝ), l.Pairwise (· ≥ ·) →
      Multiset.Rel (· ≤ ·) (((l.drop k) : List ℝ) : Multiset ℝ) (restK k l) := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  intro hs
  rw [restK_eq k hk]
  by_cases h2 : l.drop k = []
  · rw [if_pos h2, h2]; exact Multiset.Rel.zero
  rw [if_neg h2]
  have hlen : (l.drop k).length < n := by
    have : l ≠ [] := by intro h; subst h; simp at h2
    have : 0 < l.length := List.length_pos_iff.mpr this
    simp only [List.length_drop]; omega
  have hs2 : (l.drop k).Pairwise (· ≥ ·) := hs.sublist (List.drop_sublist _ _)
  have h1 := ih _ hlen (l.drop k) rfl hs2
  have e : (((l.drop k) : List ℝ) : Multiset ℝ) =
      (((l.drop k).take k : List ℝ) : Multiset ℝ) + (((l.drop k).drop k : List ℝ) : Multiset ℝ) := by
    rw [Multiset.coe_add, List.take_append_drop]
  rw [e]
  refine Multiset.Rel.add ?_ h1
  unfold roundUpGroup
  rw [Multiset.rel_replicate_right]
  refine ⟨by simp, ?_⟩
  intro y hy
  obtain ⟨z, zs, hz⟩ : ∃ z zs, l.drop k = z :: zs := List.exists_cons_of_ne_nil h2
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hhd : ((l.drop k).take k).headD 0 = z := by rw [hz, hk']; simp
  rw [hhd]
  have hy' : y ∈ l.drop k := (List.take_sublist _ _).subset (by simpa using hy)
  rw [hz] at hy' hs2
  rcases List.mem_cons.mp hy' with rfl | hy'
  · exact le_refl _
  · exact (List.pairwise_cons.mp hs2).1 y hy'

theorem opt_add_le (A B : Multiset ℝ) (hA : IsInstance A) (hB : IsInstance B) :
    OPT (A + B) ≤ OPT A + Multiset.card B := by
  obtain ⟨P, hP, hc⟩ := opt_attained A hA
  have hpack : IsPacking (A + B) (P + B.map (fun a => ({a} : Multiset ℝ))) := by
    obtain ⟨-, hj2⟩ := (⟨packing_exists' B (fun y hy => (hB y hy).2.le)⟩ : Nonempty _)
    refine ⟨?_, ?_⟩
    · rw [Multiset.join_add, hP.1]
      congr 1
      induction B using Multiset.induction_on with
      | empty => simp
      | cons a B ih => simp [Multiset.map_cons, Multiset.join_cons, ih (fun y hy => hB y (by simp [hy]))]
    · intro b hb
      rcases Multiset.mem_add.mp hb with hb | hb
      · exact hP.2 b hb
      · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
        simpa using (hB a ha).2.le
  have := opt_le_card _ _ hpack
  simpa [hc] using this

theorem lsum_single (c : Multiset ℝ) (v : ℝ) (f : Multiset ℝ → ℝ) :
    lsum (Finsupp.single c v) f = v * f c := by
  unfold lsum; exact Finsupp.sum_single_index (by simp)

theorem lsum_finset_sum (s : Finset ℝ) (g : ℝ → Multiset ℝ →₀ ℝ) (f : Multiset ℝ → ℝ) :
    lsum (∑ t ∈ s, g t) f = ∑ t ∈ s, lsum (g t) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lsum]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lsum_add, ih]

theorem lin_add_le (A B : Multiset ℝ) (hA : IsInstance A) (hB : IsInstance B) :
    LIN (A + B) ≤ LIN A + Multiset.card B := by
  classical
  have hAB : IsInstance (A + B) := fun y hy => by
    rcases Multiset.mem_add.mp hy with h | h
    · exact hA y h
    · exact hB y h
  set z : Multiset ℝ →₀ ℝ := ∑ t ∈ B.toFinset, Finsupp.single ({t} : Multiset ℝ) (B.count t : ℝ) with hz
  have hzl : ∀ f, lsum z f = ∑ t ∈ B.toFinset, (B.count t : ℝ) * f {t} := by
    intro f; rw [hz, lsum_finset_sum]; simp_rw [lsum_single]
  have hzsupp : z.support ⊆ B.toFinset.image (fun t => ({t} : Multiset ℝ)) := by
    intro c hc
    rw [hz] at hc
    have := Finsupp.support_finsetSum hc
    simp only [Finset.mem_biUnion] at this
    obtain ⟨t, ht, hc'⟩ := this
    have := Finsupp.support_single_subset hc'
    rw [Finset.mem_singleton] at this
    exact Finset.mem_image.mpr ⟨t, ht, this.symm⟩
  have hznn : ∀ c, 0 ≤ z c := by
    intro c; rw [hz, Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg (fun t _ => by
      rw [Finsupp.single_apply]; split_ifs <;> simp)
  have key : ∀ x, IsLPFeasible A x → LIN (A + B) - Multiset.card B ≤ lpCost x := by
    intro x hx
    set y := x + z with hy
    have hfeas : IsLPFeasible (A + B) y := by
      refine ⟨?_, ?_, ?_⟩
      · intro c hc
        rcases Finset.mem_union.mp (Finsupp.support_add hc) with h | h
        · obtain ⟨h0, hm, hs⟩ := hx.1 c h
          exact ⟨h0, fun t ht => Multiset.mem_add.mpr (Or.inl (hm t ht)), hs⟩
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (hzsupp h)
          refine ⟨by simp, fun u hu => ?_, ?_⟩
          · rw [Multiset.mem_singleton] at hu; subst hu
            exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_toFinset.mp ht))
          · simpa using (hB t (Multiset.mem_toFinset.mp ht)).2.le
      · intro c; rw [hy, Finsupp.add_apply]; have := hx.2.1 c; have := hznn c; linarith
      · intro t ht
        rw [lsum_eq, hy, lsum_add, hzl]
        have e : ∑ u ∈ B.toFinset, (B.count u : ℝ) * (({u} : Multiset ℝ).count t : ℝ) = B.count t := by
          by_cases htB : t ∈ B.toFinset
          · rw [Finset.sum_eq_single t]
            · simp
            · intro u _ hut; simp [Multiset.count_singleton, Ne.symm hut]
            · intro h; exact absurd htB h
          · rw [Finset.sum_eq_zero]
            · rw [Multiset.count_eq_zero_of_notMem (by simpa using htB)]; simp
            · intro u hu
              have : t ≠ u := fun h => htB (h ▸ hu)
              simp [Multiset.count_singleton, this]
        rw [e, Multiset.count_add]
        push_cast
        have hA' : (A.count t : ℝ) ≤ lsum x (fun c => (c.count t : ℝ)) := by
          by_cases htA : t ∈ A.toFinset
          · rw [← lsum_eq]; exact hx.2.2 t htA
          · rw [Multiset.count_eq_zero_of_notMem (by simpa using htA)]
            simpa using lsum_nonneg x hx.2.1 _ (fun _ => Nat.cast_nonneg _)
        linarith
    have hcost : lpCost y = lpCost x + Multiset.card B := by
      rw [lpCost_eq_lsum, lpCost_eq_lsum, hy, lsum_add, hzl]
      simp only [mul_one]
      congr 1
      exact_mod_cast Multiset.toFinset_sum_count_eq B
    have := lin_le_lpCost (A + B) y hfeas
    linarith
  have : LIN (A + B) - Multiset.card B ≤ LIN A :=
    le_csInf (lp_nonempty A hA) (fun w ⟨x, hx, hw⟩ => hw ▸ key x hx)
  linarith

theorem linGroup_bounds (I : Multiset ℝ) (hI : IsInstance I) (k : ℕ) (hk : 0 < k) :
    OPT (linGroup k I).1 ≤ OPT I ∧ OPT I ≤ OPT (linGroup k I).1 + k ∧
      LIN (linGroup k I).1 ≤ LIN I ∧ LIN I ≤ LIN (linGroup k I).1 + k ∧
      SIZE (linGroup k I).1 ≤ SIZE I ∧ SIZE I ≤ SIZE (linGroup k I).1 + k := by
  set l := I.sort (· ≥ ·) with hl
  have hs : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  have hK : (linGroup k I).1 = restK k l := rfl
  have hG : (linGroup k I).2 = ((l.take k : List ℝ) : Multiset ℝ) := linGroup_snd_eq k hk I
  have hIl : (l : Multiset ℝ) = I := Multiset.sort_eq _ _
  set K := (linGroup k I).1 with hKdef
  set G := (linGroup k I).2 with hGdef
  have hKmem : ∀ x ∈ K, x ∈ I := fun x hx => by
    rw [← hIl]; exact Multiset.mem_coe.mpr (restK_mem k hk l x (hK ▸ hx))
  have hKi : IsInstance K := fun x hx => hI x (hKmem x hx)
  have hGi : IsInstance G := fun x hx => hI x (Multiset.mem_of_le (linGroup_snd_le k hk I) hx)
  have hGc : Multiset.card G ≤ k := card_linGroup_snd_le k hk I
  have hGKi : IsInstance (K + G) := fun y hy => by
    rcases Multiset.mem_add.mp hy with h | h
    · exact hKi y h
    · exact hGi y h
  -- K ≤ I
  have hKI : InstLE K I := by
    obtain ⟨J₀, hJ₀, hR⟩ := restK_instLE k hk l hs
    rw [hIl] at hJ₀
    exact ⟨J₀, hJ₀, hR⟩
  -- I ≤ K + G
  have hIKG : InstLE I (K + G) := by
    refine ⟨K + G, le_refl _, ?_⟩
    rw [← hIl, hG, hK, ← List.take_append_drop k l, ← Multiset.coe_add, add_comm]
    rw [List.take_append_drop]
    exact Multiset.Rel.add (drop_rel_restK k hk l hs)
      (Multiset.rel_refl_of_refl_on (fun x _ => le_refl x))
  obtain ⟨o1, l1, s1⟩ := instLE_monotone K I hKi hI hKI
  obtain ⟨o2, l2, s2⟩ := instLE_monotone I (K + G) hI hGKi hIKG
  have o3 := opt_add_le K G hKi hGi
  have l3 := lin_add_le K G hKi hGi
  have s3 : SIZE (K + G) ≤ SIZE K + k := by
    unfold SIZE; rw [Multiset.sum_add]
    have : G.sum ≤ (Multiset.card G : ℝ) := by
      have := Multiset.sum_le_card_nsmul G 1 (fun x hx => (hGi x hx).2.le)
      simpa using this
    have : (Multiset.card G : ℝ) ≤ k := by exact_mod_cast hGc
    linarith
  refine ⟨o1, by omega, l1, ?_, s1, by linarith⟩
  have : (Multiset.card G : ℝ) ≤ k := by exact_mod_cast hGc
  linarith

end KKAuxF

theorem solution (I : Multiset ℝ) (hI : IsInstance I) (k : ℕ) (hk : 0 < k) :
    OPT (linGroup k I).1 ≤ OPT I ∧ OPT I ≤ OPT (linGroup k I).1 + k ∧
      LIN (linGroup k I).1 ≤ LIN I ∧ LIN I ≤ LIN (linGroup k I).1 + k ∧
      SIZE (linGroup k I).1 ≤ SIZE I ∧ SIZE I ≤ SIZE (linGroup k I).1 + k :=
  KKAuxF.linGroup_bounds I hI k hk
