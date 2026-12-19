-- Prove2me | solution 1 for MultidimBFM.lemma_7_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:19:26.19868+00:00
-- url     : https://prove2.me/submissions/72b51840-3799-4d8d-be88-bfbc72d7403b

import Mathlib
import Definitions.hex_d1.hex_6a.Def_MultidimBFM_PlayerRespecting
open MultidimBFM
open Finset Classical

set_option maxHeartbeats 1200000

variable {n k : ℕ} (o : Fin n → Fin k)

private theorem selfMember (S) : S ∈ prSubsets o S := mem_filter.mpr
  ⟨mem_powerset.mpr (Subset.refl _), Subset.refl _, fun _ => .inr rfl⟩

private theorem subPR {S T} (h : T ∈ prSubsets o S) : T ⊆ S :=
  mem_powerset.mp (mem_filter.mp h).1

private theorem transPR {S T U} (h : T ∈ prSubsets o S) (h' : U ∈ prSubsets o T) :
    U ∈ prSubsets o S := by
  have hsub := (subPR o h').trans (subPR o h)
  refine mem_filter.mpr ⟨mem_powerset.mpr hsub, hsub, fun i => ?_⟩
  rcases (mem_filter.mp h').2.2 i with h1 | h1
  · exact .inl h1
  · rw [h1]; exact (mem_filter.mp h).2.2 i

private noncomputable def deltaCover (S : Finset (Fin n)) (T : Finset (Fin n)) : ℝ :=
  if T = S then 1 else 0

private theorem deltaOK (S) : IsPFCFeasible o S (deltaCover S) := by
  refine ⟨fun T => by unfold deltaCover; split <;> norm_num, ?_, ?_⟩
  · intro T hT
    exact if_neg (show T ≠ S by rintro rfl; exact hT (selfMember o _))
  · intro e he
    simp [deltaCover, selfMember, he]

private noncomputable def costs (g : CostFn n) (S : Finset (Fin n)) :=
  (fun x : Finset (Fin n) → ℝ => ∑ T ∈ prSubsets o S, g T * x T) ''
    {x | IsPFCFeasible o S x}

private theorem costSelf (g : CostFn n) (S) : g S ∈ costs o g S := by
  exact ⟨deltaCover S, deltaOK o S, by simp [deltaCover, mul_ite, selfMember]⟩

private theorem costBound {g : CostFn n} (h : ∀ S, 0 ≤ g S) (S) : 0 ∈ lowerBounds (costs o g S) := by
  rintro _ ⟨x, hx, rfl⟩
  exact sum_nonneg fun T _ => mul_nonneg (h T) (hx.1 T)

private theorem optNN {g : CostFn n} (h : ∀ S, 0 ≤ g S) (S) : 0 ≤ pfcOpt o g S :=
  le_csInf ⟨_, costSelf o g S⟩ (costBound o h S)

private theorem optLe {g : CostFn n} (h : ∀ S, 0 ≤ g S) {S x} (hx : IsPFCFeasible o S x) :
    pfcOpt o g S ≤ ∑ T ∈ prSubsets o S, g T * x T :=
  csInf_le (show BddBelow (costs o g S) from ⟨0, costBound o h S⟩) ⟨x, hx, rfl⟩

private theorem optSelf {g : CostFn n} (h : ∀ S, 0 ≤ g S) (S) : pfcOpt o g S ≤ g S :=
  csInf_le (show BddBelow (costs o g S) from ⟨0, costBound o h S⟩) (costSelf o g S)

private theorem fullSum {S x} (hx : IsPFCFeasible o S x) (f : Finset (Fin n) → ℝ) :
    ∑ T ∈ prSubsets o S, f T * x T = ∑ T, f T * x T := by
  apply sum_subset (subset_univ _)
  intro T _ hT
  rw [hx.2.1 T hT, mul_zero]

private theorem fullCov {S x} (hx : IsPFCFeasible o S x) (e : Fin n) :
    (∑ T, (if e ∈ T then (1 : ℝ) else 0) * x T) = if e ∈ S then 1 else 0 := by
  rw [← fullSum o hx (fun T => if e ∈ T then 1 else 0)]
  by_cases he : e ∈ S
  · simpa only [ite_mul, one_mul, zero_mul, ← sum_filter, if_pos he] using hx.2.2 e he
  · rw [if_neg he]
    exact sum_eq_zero (fun T hT => by rw [if_neg (fun h => he (subPR o hT h)), zero_mul])

private theorem composeSum {S x} (hx : IsPFCFeasible o S x)
    (y : Finset (Fin n) → Finset (Fin n) → ℝ) (f : CostFn n) :
    (∑ U, f U * ∑ T, x T * y T U) = ∑ T ∈ prSubsets o S, x T * ∑ U, f U * y T U := by
  simp_rw [mul_sum]
  rw [sum_comm]
  symm
  refine sum_subset (subset_univ _) (fun T _ hT => ?_) |>.trans ?_
  · simp [hx.2.1 T hT]
  · apply sum_congr rfl; intro T _
    apply sum_congr rfl; intro U _
    ring

private theorem composeOK {S x} (hx : IsPFCFeasible o S x)
    {y : Finset (Fin n) → Finset (Fin n) → ℝ} (hy : ∀ T, IsPFCFeasible o T (y T)) :
    IsPFCFeasible o S (fun U => ∑ T, x T * y T U) := by
  refine ⟨fun U => sum_nonneg (fun T _ => mul_nonneg (hx.1 T) ((hy T).1 U)), ?_, ?_⟩
  · intro U hU
    apply sum_eq_zero
    intro T _
    by_cases hT : T ∈ prSubsets o S
    · rw [(hy T).2.1 U (fun hu => hU (transPR o hT hu)), mul_zero]
    · rw [hx.2.1 T hT, zero_mul]
  · intro e he
    have h1 : (∑ U, (if e ∈ U then (1 : ℝ) else 0) * ∑ T, x T * y T U) = 1 := by
      rw [composeSum o hx y (fun U => if e ∈ U then 1 else 0)]
      simp_rw [fullCov o (hy _)]
      simpa only [mul_ite, mul_one, mul_zero, ← sum_filter] using hx.2.2 e he
    have hz : ∀ U, U ∉ prSubsets o S → (∑ T, x T * y T U) = 0 := by
      intro U hU
      apply sum_eq_zero
      intro T _
      by_cases hT : T ∈ prSubsets o S
      · rw [(hy T).2.1 U (fun hu => hU (transPR o hT hu)), mul_zero]
      · rw [hx.2.1 T hT, zero_mul]
    have h2 := sum_subset (s₁ := prSubsets o S) (s₂ := univ)
      (f := fun U => (if e ∈ U then (1 : ℝ) else 0) * ∑ T, x T * y T U)
      (subset_univ _) (fun U _ hu => by rw [hz U hu, mul_zero])
    simpa only [ite_mul, one_mul, zero_mul, ← sum_filter] using h2.trans h1

private theorem optPR {g : CostFn n} (hg : ∀ S, 0 ≤ g S) : IsPRXOS o (gPrxos o g) := by
  intro S
  apply le_antisymm (optSelf o (optNN o hg) S)
  apply le_csInf (show (costs o (gPrxos o g) S).Nonempty from ⟨_, costSelf o _ _⟩)
  rintro _ ⟨x, hx, rfl⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  let z := ∑ T ∈ prSubsets o S, x T
  have hz : 0 ≤ z := sum_nonneg fun T _ => hx.1 T
  let δ := ε / (z + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hy (T) : ∃ y, IsPFCFeasible o T y ∧ (∑ U, g U * y U) < pfcOpt o g T + δ := by
    obtain ⟨_, ⟨y, hy, rfl⟩, he⟩ := exists_lt_of_csInf_lt
      (show (costs o g T).Nonempty from ⟨_, costSelf o _ _⟩)
      (show sInf (costs o g T) < pfcOpt o g T + δ from lt_add_of_pos_right _ hd)
    exact ⟨y, hy, by rw [← fullSum o hy]; exact he⟩
  choose y hy hy' using hy
  have hc := composeOK o hx hy
  have ho := optLe o hg hc
  rw [fullSum o hc, composeSum o hx y g] at ho
  refine ho.trans ?_
  calc
    _ ≤ ∑ T ∈ prSubsets o S, (gPrxos o g T * x T + x T * δ) := by
      apply sum_le_sum
      intro T _
      have h := mul_le_mul_of_nonneg_left (hy' T).le (hx.1 T)
      rw [mul_add, mul_comm (x T) (pfcOpt o g T)] at h
      exact h
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul]
      apply add_le_add_right
      change z * δ ≤ ε
      have h : δ * (z + 1) = ε := div_mul_cancel₀ _ (by positivity)
      nlinarith

private theorem marginal {g : CostFn n} (hg : ∀ S, 0 ≤ g S) (hpr : IsPRXOS o g) (S) :
    ∑ i, (g S - g (S \ G o i)) ≤ g S := by
  classical
  by_cases hk : k ≤ 1
  · calc
      _ ≤ ∑ _ : Fin k, g S := sum_le_sum fun i _ => sub_le_self _ (hg _)
      _ ≤ g S := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_of_le_one_left (hg _) (by exact_mod_cast hk)
  have hp : 0 < (k : ℝ) - 1 := by exact sub_pos.mpr (by exact_mod_cast lt_of_not_ge hk)
  let D := fun i => S \ G o i
  have hm (i) : D i ∈ prSubsets o S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, sdiff_subset, fun j => ?_⟩
    by_cases he : i = j
    · left; subst j; ext e; simp [D]
    · right; ext e
      simp only [D, mem_inter, mem_sdiff, G, mem_filter, mem_univ, true_and]
      grind
  let y := fun T => (∑ i, if T = D i then (1 : ℝ) else 0) / ((k : ℝ) - 1)
  have he (f : CostFn n) : (∑ T ∈ prSubsets o S, f T * y T) = (∑ i, f (D i)) / ((k : ℝ) - 1) := by
    simp only [y, ← mul_div_assoc, ← sum_div, mul_sum]
    rw [sum_comm]
    simp [mul_ite, hm]
  have hy : IsPFCFeasible o S y := by
    refine ⟨fun T => div_nonneg (sum_nonneg (fun i _ => by split <;> norm_num)) hp.le, ?_, ?_⟩
    · intro T ht
      have hne (i) : T ≠ D i := fun h => ht (h.symm ▸ hm i)
      simp [y, hne]
    · intro e hes
      have h := he (fun T => if e ∈ T then 1 else 0)
      simp only [ite_mul, one_mul, zero_mul, ← sum_filter, D, mem_sdiff, hes, true_and, G,
        mem_filter, mem_univ] at h
      rw [h]
      have hcard : (univ.filter (fun i => o e ≠ i)).card = k - 1 := by
        rw [show univ.filter (fun i => o e ≠ i) = univ.erase (o e) by
          ext; simp [ne_comm]]
        simp
      rw [sum_const, nsmul_eq_mul, mul_one, hcard, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      exact div_self hp.ne'
  have h := optLe o hg hy
  rw [hpr S, he] at h
  have H := (le_div_iff₀ hp).mp h
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold D at H
  linarith

private theorem greedy {g : CostFn n} (hg0 : g ∅ = 0) (hg : ∀ S, 0 ≤ g S)
    (hm : IsMonotone g) (hs : IsSubadditive g) {S x} (hx : IsPFCFeasible o S x) :
    g S ≤ (1 + Real.log k) * ∑ U ∈ prSubsets o S, g U * x U := by
  classical
  let F := prSubsets o S
  let c := ∑ U ∈ F, g U * x U
  have hc : 0 ≤ c := sum_nonneg fun U _ => mul_nonneg (hg U) (hx.1 U)
  have select (T : Finset (Fin n)) (ht : T ⊆ S) (ht' : T.Nonempty) :
      ∃ U ∈ F, (T.image o ∩ U.image o).Nonempty ∧
        g U * (T.image o).card ≤ ((T.image o ∩ U.image o).card : ℝ) * c := by
    let J := T.image o
    let m (U : Finset (Fin n)) := ((J ∩ U.image o).card : ℝ)
    have hp : 0 < (J.card : ℝ) := by exact_mod_cast card_pos.mpr (ht'.image o)
    have he : (J.card : ℝ) ≤ ∑ U ∈ F, m U * x U := by
      calc
        _ = ∑ _ ∈ J, (1 : ℝ) := by simp
        _ ≤ ∑ i ∈ J, ∑ U ∈ F, if i ∈ U.image o then x U else 0 := by
          apply sum_le_sum
          intro i hi
          obtain ⟨e, he, rfl⟩ := mem_image.mp hi
          rw [← sum_filter, ← hx.2.2 e (ht he)]
          apply sum_le_sum_of_subset_of_nonneg
          · intro U hu
            have hh := mem_filter.mp hu
            exact mem_filter.mpr ⟨hh.1, mem_image_of_mem _ hh.2⟩
          · exact fun U _ _ => hx.1 U
        _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl
          intro U _
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          have h : J.filter (fun i => i ∈ U.image o) = J ∩ U.image o := by ext; simp
          rw [h]
    have hw : ∃ U ∈ F, 0 < m U * x U := by
      by_contra! hnone
      exact (hp.trans_le he).not_ge (sum_nonpos hnone)
    by_contra! h
    have hle (U) (hu : U ∈ F) : m U * x U * c ≤ g U * x U * J.card := by
      by_cases hn : (J ∩ U.image o).Nonempty
      · have hh : m U * c < g U * J.card := h U hu hn
        nlinarith only [mul_le_mul_of_nonneg_right hh.le (hx.1 U)]
      · have hz : m U = 0 := by simp [m, not_nonempty_iff_eq_empty.mp hn]
        rw [hz, zero_mul, zero_mul]
        exact mul_nonneg (mul_nonneg (hg U) (hx.1 U)) hp.le
    obtain ⟨U, hu, hu'⟩ := hw
    have hn : (J ∩ U.image o).Nonempty := by
      by_contra he'
      simp [m, not_nonempty_iff_eq_empty.mp he'] at hu'
    have hxu := pos_of_mul_pos_right hu' (by unfold m; positivity)
    have hh : m U * c < g U * J.card := h U hu hn
    have hlt := sum_lt_sum hle ⟨U, hu, by nlinarith only [mul_lt_mul_of_pos_right hh hxu]⟩
    rw [← sum_mul, ← sum_mul] at hlt
    exact (not_lt_of_ge (by simpa only [mul_comm c _] using mul_le_mul_of_nonneg_right he hc :
      c * J.card ≤ (∑ U ∈ F, m U * x U) * c)) hlt
  have recBound (r : ℕ) (T : Finset (Fin n)) (ht : T ⊆ S) (hr : (T.image o).card = r) :
      g T ≤ (1 + Real.log r) * c := by
    induction r using Nat.strong_induction_on generalizing T with
    | h r ih =>
      by_cases hn : T.Nonempty
      · obtain ⟨U, hU, hhit, hcost⟩ := select T ht hn
        let R := T \ U
        let s := (R.image o).card
        let b := (T.image o ∩ U.image o).card
        have hb : 0 < b := card_pos.mpr hhit
        have hcard : s + b ≤ r := by
          have hsub : R.image o ⊆ T.image o \ (T.image o ∩ U.image o) := by
            intro i hi
            obtain ⟨e, he, rfl⟩ := mem_image.mp hi
            obtain ⟨heT, heU⟩ := mem_sdiff.mp he
            refine mem_sdiff.mpr ⟨mem_image_of_mem _ heT, ?_⟩
            intro hm'
            obtain ⟨u, hu, howner⟩ := mem_image.mp (mem_inter.mp hm').2
            have hu' : u ∈ U ∩ G o (o e) := mem_inter.mpr ⟨hu, mem_filter.mpr ⟨mem_univ _, howner⟩⟩
            rcases (mem_filter.mp hU).2.2 (o e) with hnone | hall
            · rw [hnone] at hu'; exact notMem_empty _ hu'
            · have he' : e ∈ S ∩ G o (o e) := mem_inter.mpr ⟨ht heT, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
              rw [← hall] at he'
              exact heU (mem_inter.mp he').1
          have hh := card_le_card hsub
          rw [card_sdiff_of_subset inter_subset_left, hr] at hh
          have hbr : b ≤ r := (card_le_card inter_subset_left).trans_eq hr
          unfold b at *
          omega
        have hrp : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
        have hcard' : (s : ℝ) + b ≤ r := by exact_mod_cast hcard
        rw [hr] at hcost
        have hcost' : g U ≤ ((r : ℝ) - s) / r * c := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hrp]
          exact hcost.trans (mul_le_mul_of_nonneg_right (by change (b : ℝ) ≤ _; linarith) hc)
        have hle : g T ≤ g U + g R := (hm T (U ∪ R) (by
          intro e he
          by_cases hu : e ∈ U
          · exact mem_union_left _ hu
          · exact mem_union_right _ (mem_sdiff.mpr ⟨he, hu⟩))).trans (hs U R)
        by_cases hs0 : s = 0
        · have hR : R = ∅ := by
            by_contra hne
            exact (card_pos.mpr ((nonempty_iff_ne_empty.mpr hne).image o)).ne' hs0
          rw [hR, hg0, add_zero] at hle
          rw [hs0, Nat.cast_zero, sub_zero, div_self hrp.ne', one_mul] at hcost'
          have hrl := Real.log_nonneg (show 1 ≤ (r : ℝ) by exact_mod_cast (by omega : 1 ≤ r))
          nlinarith
        · have hsp : 0 < (s : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs0
          have hh := Real.log_le_sub_one_of_pos (div_pos hsp hrp)
          rw [Real.log_div hsp.ne' hrp.ne'] at hh
          have hh' : ((r : ℝ) - s) / r + (1 + Real.log s) ≤ 1 + Real.log r := by
            rw [sub_div, div_self hrp.ne']; linarith
          have hrec := ih s (by omega) R (sdiff_subset.trans ht) rfl
          exact hle.trans ((add_le_add hcost' hrec).trans (by
            rw [← add_mul]; exact mul_le_mul_of_nonneg_right hh' hc))
      · have hzero := not_nonempty_iff_eq_empty.mp hn
        subst T
        simp at hr
        subst r
        simpa [hg0] using hc
  have hbound := recBound _ S (Subset.refl _) rfl
  by_cases hn : S.Nonempty
  · have hp : (0 : ℝ) < (S.image o).card := by exact_mod_cast card_pos.mpr (hn.image o)
    have hk : ((S.image o).card : ℝ) ≤ k := by exact_mod_cast (card_le_univ (S.image o)).trans_eq (Fintype.card_fin _)
    exact hbound.trans (mul_le_mul_of_nonneg_right (by linarith [Real.log_le_log hp hk]) hc)
  · rw [not_nonempty_iff_eq_empty.mp hn, hg0]
    exact mul_nonneg (by rcases k.eq_zero_or_pos with h | h
                         · simp [h]
                         · linarith [Real.log_nonneg (show 1 ≤ (k : ℝ) by exact_mod_cast h)])
      (sum_nonneg fun U _ => mul_nonneg (hg U) (hx.1 U))

private theorem intEq {g : CostFn n} (hg0 : g ∅ = 0) (hg : ∀ S, 0 ≤ g S)
    (hs : IsSubadditive g) (S) : pfcIntOpt o g S = g S := by
  classical
  let F := prSubsets o S
  have hm := selfMember o S
  rw [pfcIntOpt]
  apply IsLeast.csInf_eq
  constructor
  · let x : Finset (Fin n) → ℕ := fun T => if T = S then 1 else 0
    refine ⟨x, ⟨?_, ?_⟩, ?_⟩
    · intro T ht
      exact if_neg (show T ≠ S by rintro rfl; exact ht hm)
    · intro e he
      simp [x, hm, he]
    · simp [x, hm, mul_ite]
  · rintro _ ⟨x, hx, rfl⟩
    let D := F.filter (fun T => x T ≠ 0)
    have he : D.biUnion id = S := by
      ext e
      constructor
      · intro he
        obtain ⟨T,hT,he⟩ := mem_biUnion.mp he
        exact subPR o (mem_filter.mp hT).1 he
      · intro he
        have h := hx.2 e he
        by_contra hn
        have hzero : (∑ T ∈ F.filter (fun T => e ∈ T), (x T : ℝ)) = 0 := by
          apply sum_eq_zero
          intro T hT
          have ht := mem_filter.mp hT
          have h0 : x T = 0 := by
            by_contra hne
            exact hn (mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨ht.1, hne⟩, ht.2⟩)
          simp [h0]
        exact zero_ne_one (hzero.symm.trans h)
    have hsum (A : Finset (Finset (Fin n))) : g (A.biUnion id) ≤ ∑ T ∈ A, g T := by
      induction A using Finset.induction_on with
      | empty => simp [hg0]
      | @insert T A ht ih =>
        rw [biUnion_insert, sum_insert ht]
        exact (hs _ _).trans (by simpa only [id_eq] using add_le_add_right ih (g T))
    have hD := hsum D
    rw [he] at hD
    refine hD.trans (le_trans (b := ∑ T ∈ D, g T * (x T : ℝ)) ?_ ?_)
    · apply sum_le_sum
      intro T ht
      have h1 : (1 : ℝ) ≤ x T := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mem_filter.mp ht).2
      exact le_mul_of_one_le_right (hg _) h1
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun T _ _ => mul_nonneg (hg _) (by positivity))

private theorem positiveLog (k : ℕ) : 0 < 1 + Real.log k := by
  rcases k.eq_zero_or_pos with h | h
  · simp [h]
  · linarith [Real.log_nonneg (show 1 ≤ (k : ℝ) by exact_mod_cast h)]

private theorem lowerOpt {g : CostFn n} (hg0 : g ∅ = 0) (hg : ∀ S, 0 ≤ g S)
    (hm : IsMonotone g) (hs : IsSubadditive g) (S) :
    g S ≤ (1 + Real.log k) * pfcOpt o g S := by
  rw [mul_comm, ← div_le_iff₀ (positiveLog k)]
  apply le_csInf (show (costs o g S).Nonempty from ⟨_, costSelf o _ _⟩)
  rintro _ ⟨x, hx, rfl⟩
  rw [div_le_iff₀ (positiveLog k), mul_comm]
  exact greedy o hg0 hg hm hs hx

theorem solution {n k : ℕ} (owner : Fin n → Fin k) (g : Finset (Fin n) → ℝ) (hg0 : g ∅ = 0)
    (hgnn : ∀ S, 0 ≤ g S) (hmono : IsMonotone g) (hsub : IsSubadditive g) :
    (IsPRXOS owner (gPrxos owner g) ∧
      ∀ S, ∑ i, (gPrxos owner g S - gPrxos owner g (S \ G owner i)) ≤ gPrxos owner g S) ∧
    (∀ h : Finset (Fin n) → ℝ, (∀ S, 0 ≤ h S) → IsPRXOS owner h → (∀ S, h S ≤ g S) →
      ∀ S, h S ≤ gPrxos owner g S) ∧
    (∀ S, g S / pfcGamma owner g ≤ gPrxos owner g S ∧ gPrxos owner g S ≤ g S) ∧
    (∃ Cst : ℝ, 0 < Cst ∧ ∀ {n' k' : ℕ}, 0 < k' → ∀ (owner' : Fin n' → Fin k')
      (g' : Finset (Fin n') → ℝ), g' ∅ = 0 → (∀ S, 0 ≤ g' S) → IsMonotone g' →
      IsSubadditive g' → pfcGamma owner' g' ≤ Cst * (1 + Real.log k')) := by
  classical
  have hpr := optPR owner hgnn
  refine ⟨⟨hpr, marginal owner (optNN owner hgnn) hpr⟩, ?_, ?_, ?_⟩
  · intro h hn hp hle S
    apply le_csInf (show (costs owner g S).Nonempty from ⟨_, costSelf owner _ _⟩)
    rintro _ ⟨x, hx, rfl⟩
    exact (hp S).symm.trans_le ((optLe owner hn hx).trans (sum_le_sum fun T _ =>
      mul_le_mul_of_nonneg_right (hle T) (hx.1 T)))
  · intro S
    refine ⟨?_, optSelf owner hgnn S⟩
    have hle (T) : pfcGap owner g T ≤ pfcGamma owner g := by
      rw [pfcGamma, fmax, dif_pos univ_nonempty]
      exact le_sup' (pfcGap owner g) (mem_univ T)
    have hp : 0 < pfcGamma owner g := by
      have h := hle ∅
      have hz := le_antisymm ((optSelf owner hgnn ∅).trans_eq hg0) (optNN owner hgnn ∅)
      rw [pfcGap, if_pos hz] at h
      exact one_pos.trans_le h
    change g S / pfcGamma owner g ≤ pfcOpt owner g S
    rw [div_le_iff₀ hp]
    rcases (optNN owner hgnn S).eq_or_lt with hz | hpos
    · have h := lowerOpt owner hg0 hgnn hmono hsub S
      rw [← hz, mul_zero] at h
      rw [← hz, zero_mul]
      exact h
    · have h := hle S
      rw [pfcGap, if_neg hpos.ne', intEq owner hg0 hgnn hsub, div_le_iff₀ hpos] at h
      rwa [mul_comm]
  · refine ⟨1, one_pos, ?_⟩
    intro n' k' hk o g' h0 hnn hm hs
    rw [one_mul, pfcGamma, fmax, dif_pos univ_nonempty]
    apply sup'_le
    intro S _
    unfold pfcGap
    split
    · linarith [Real.log_nonneg (show 1 ≤ (k' : ℝ) by exact_mod_cast hk)]
    · rename_i hne
      rw [div_le_iff₀ (lt_of_le_of_ne (optNN o hnn S) (Ne.symm hne)), intEq o h0 hnn hs]
      exact lowerOpt o h0 hnn hm hs S
