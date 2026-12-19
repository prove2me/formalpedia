-- Prove2me | solution 1 for LogUtilityMarketMaker.proposition_4_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:08:36.128324+00:00
-- url     : https://prove2.me/submissions/1b05dbd0-b3d0-4c3f-8981-0bd5255b8057

import Mathlib
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_61.hex_ba.Def_LogUtilityMarketMaker_IntervalMarket
open LogUtilityMarketMaker QAlgorithms Finset

private lemma roots {N : ℕ} [NeZero N] {C0 : ℝ} (hC0 : 0 < C0) (q : Fin N → ℝ) :
    (∀ i, q i < cost C0 q) ∧ (∏ i, (cost C0 q - q i)) = C0^N := by
  let P (c : ℝ) := ∏ i, (c - q i)
  obtain ⟨i,_,hmax⟩ := exists_max_image univ q univ_nonempty
  have hm (j) := hmax j (mem_univ _)
  have hP : Continuous P := by unfold P; fun_prop
  have hp : 0 < C0^N := by positivity
  have hzero : P (q i) = 0 := prod_eq_zero (mem_univ i) (sub_self _)
  have hlarge : C0^N ≤ P (q i+C0) := by
    calc
      C0^N = ∏ _ : Fin N, C0 := by simp
      _ ≤ _ := prod_le_prod (fun _ _ => hC0.le) (fun j _ => by linarith [hm j])
  obtain ⟨c,hc,eq⟩ := intermediate_value_Icc (show q i ≤ q i+C0 by linarith)
    hP.continuousOn (show C0^N ∈ Set.Icc _ _ from ⟨hzero.le.trans hp.le,hlarge⟩)
  have hi : q i < c := hc.1.lt_of_ne (fun h => hp.ne (hzero.symm.trans ((congrArg P h).trans eq)))
  have bound (x) (hx : qmax q < x) : Real.log C0 ≤ utility q x ↔ C0^N ≤ P x := by
    have hh (j) : 0 < x-q j := sub_pos.mpr ((le_ciSup (Finite.bddAbove_range q) j).trans_lt hx)
    unfold utility P
    rw [← Real.log_le_log_iff hp (prod_pos (fun j _ => hh j)), Real.log_pow,
      Real.log_prod (fun j _ => (hh j).ne'), Fintype.card_fin, one_div,
      le_inv_mul_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N) : (0:ℝ) < N)]
  let S := {x : ℝ | qmax q < x ∧ Real.log C0 ≤ utility q x}
  have cm : c ∈ S := by
    have h := (ciSup_le hm).trans_lt hi
    exact ⟨h,(bound c h).mpr eq.ge⟩
  have low (x : ℝ) (hx : x ∈ S) : c ≤ x := by
    by_contra! lt
    have ht : P x < P c := prod_lt_prod_of_nonempty
      (fun j _ => sub_pos.mpr ((le_ciSup (Finite.bddAbove_range q) j).trans_lt hx.1))
      (fun _ _ => sub_lt_sub_right lt _) univ_nonempty
    rw [eq] at ht
    exact (not_lt_of_ge ((bound x hx.1).mp hx.2)) ht
  have he : cost C0 q = c := le_antisymm (csInf_le (s := S) ⟨c,low⟩ cm) (le_csInf ⟨c,cm⟩ low)
  rw [he]
  exact ⟨fun j => (hm j).trans_lt hi,eq⟩

private lemma compareCost {N : ℕ} [NeZero N] {C0 : ℝ} (hc : 0 < C0) (q r : Fin N → ℝ)
    (hle : ∀ j, q j ≤ r j) (hlt : ∃ j, q j < r j) : cost C0 q < cost C0 r := by
  obtain ⟨_,eq⟩ := roots hc q
  obtain ⟨pos,er⟩ := roots hc r
  by_contra! h
  obtain ⟨i,hi⟩ := hlt
  have lt : ∏ j, (cost C0 r - r j) < ∏ j, (cost C0 q - q j) := by
    apply prod_lt_prod (fun j _ => sub_pos.mpr (pos j))
    · exact fun j _ => sub_le_sub h (hle j)
    · exact ⟨i,mem_univ _,by linarith⟩
  rw [eq,er] at lt
  exact lt_irrefl _ lt

private lemma spike {N : ℕ} [NeZero N] (hn : 2 ≤ N) {C0 η : ℝ} (hc : 0 < C0) (hη : 0 < η)
    (q : Fin N → ℝ) (i : Fin N) (h : C0^N/η + 2 < q i) (hrest : ∀ j, j ≠ i → q j ≤ 1) :
    cost C0 q < q i + η := by
  obtain ⟨bound,eq⟩ := roots hc q
  have hg := bound i
  have hbig : 1 ≤ q i-1 := by linarith [show 0 < C0^N/η by positivity]
  have hmin : q i-1 ≤ ∏ j ∈ univ.erase i, (cost C0 q - q j) := by
    calc
      _ ≤ (q i-1)^(univ.erase i).card := by
        apply le_self_pow₀ hbig
        rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]; omega
      _ = ∏ _j ∈ univ.erase i, (q i-1) := by rw [prod_const]
      _ ≤ _ := prod_le_prod (fun _ _ => by linarith) (fun j hj => sub_le_sub hg.le (hrest j (ne_of_mem_erase hj)))
  by_contra! he
  have hh := (div_lt_iff₀ hη).mp (show C0^N/η < q i-1 by linarith)
  rw [← prod_erase_mul _ _ (mem_univ i)] at eq
  exact (not_lt_of_ge (show (q i-1)*η ≤ C0^N by
    rw [← eq]; exact mul_le_mul hmin (by linarith) hη.le (by linarith))) hh

private lemma ignores {N : ℕ} (T : DecisionTree (Fin N) ℕ ℝ) (x y : Fin N → ℕ)
    (h : ∀ i ∈ queriedSet T x, x i = y i) : T.eval x = T.eval y := by
  induction T with
  | leaf => rfl
  | node i next ih =>
    rw [queriedSet] at h
    have hi := h i (mem_insert_self _ _)
    rw [DecisionTree.eval, DecisionTree.eval, ← hi]
    exact ih _ (fun j hj => h j (mem_insert_of_mem hj))

private lemma constCost {N : ℕ} [NeZero N] {C0 : ℝ} (hc : 0 < C0) (z : ℝ) :
    cost C0 (fun _ : Fin N => z) = z + C0 := by
  obtain ⟨h,eq⟩ := roots hc (fun _ : Fin N => z)
  rw [prod_const,card_univ,Fintype.card_fin] at eq
  have he := (pow_left_inj₀ (sub_nonneg.mpr (h (0:Fin N)).le) hc.le (NeZero.ne N)).mp eq
  linarith

theorem solution (N : ℕ) (hN : 2 ≤ N) (C0 : ℝ) (hC0 : 0 < C0)
    (A : Interval N → QAlgorithms.DecisionTree (Fin N) ℕ ℝ)
    (hA : ∀ (J : Interval N) (q : Fin N → ℕ), (A J).eval q = intervalPrice C0 q J) :
    ∃ (J : Interval N) (q : Fin N → ℕ), queriedSet (A J) q = Finset.univ := by
  let _ : NeZero N := ⟨by omega⟩
  let j : Fin N := 0
  let J : Interval N := ⟨j,j,le_rfl⟩
  let x := fun _ : Fin N => (0:ℕ)
  let q := fun i : Fin N => (buyOneShare x J i:ℝ)
  have jq (i) : q i = if i=j then 1 else 0 := by
    simp [q,buyOneShare,J,x,le_antisymm_iff, and_comm]
  have pos : 0 < intervalPrice C0 x J := by
    have h := compareCost hC0 (fun _ : Fin N => 0) q (by intro i; rw [jq]; split <;> simp)
      ⟨j,by simp [jq]⟩
    simpa only [intervalPrice, x, Nat.cast_zero, sub_pos, q] using h
  have lt : intervalPrice C0 x J < 1 := by
    let j' : Fin N := ⟨1,by omega⟩
    have hj : j' ≠ j := by simp [j',j,Fin.ext_iff]
    have h := compareCost hC0 q (fun _ : Fin N => 1) (by intro i; rw [jq]; split <;> simp)
      ⟨j',by simp [jq,hj]⟩
    rw [constCost hC0] at h
    change cost C0 q - cost C0 (fun i => (x i:ℝ)) < 1
    simp only [x, Nat.cast_zero, constCost hC0]
    linarith
  refine ⟨J,x,?_⟩
  apply eq_univ_of_forall
  intro i
  by_contra hi
  let η := min (intervalPrice C0 x J) (1 - intervalPrice C0 x J)
  have hη : 0 < η := lt_min pos (by linarith)
  obtain ⟨m,hm⟩ := exists_nat_gt (C0^N/η+2)
  let y : Fin N → ℕ := fun k => if k=i then m else 0
  have he : intervalPrice C0 x J = intervalPrice C0 y J := by
    rw [← hA, ← hA]
    apply ignores
    intro k hk
    have : k ≠ i := by rintro rfl; contradiction
    simp [x,y,this]
  let u := fun k => (y k:ℝ)
  let v := fun k => (buyOneShare y J k:ℝ)
  have ui : u i = m := by simp [u,y]
  have vi (k) : v k = u k + (if k=j then 1 else 0) := by
    simp [v,u,buyOneShare,J,le_antisymm_iff,and_comm,apply_ite (Nat.cast : ℕ → ℝ)]
    split <;> simp
  have hu := (roots hC0 u).1 i
  have hv := (roots hC0 v).1 i
  have su := spike hN hC0 hη u i (by rwa [ui]) (by intro k hk; simp [u,y,hk])
  have sv := spike hN hC0 hη v i (by rw [vi,ui]; split <;> linarith) (by
    intro k hk; rw [vi]; simp [u,y,hk]; split <;> simp)
  change intervalPrice C0 x J = cost C0 v - cost C0 u at he
  have h1 : η ≤ intervalPrice C0 x J := min_le_left _ _
  have h2 : η ≤ 1-intervalPrice C0 x J := min_le_right _ _
  rw [vi] at hv sv
  by_cases hj : i = j
  · rw [if_pos hj] at hv; linarith
  · rw [if_neg hj] at sv; linarith
