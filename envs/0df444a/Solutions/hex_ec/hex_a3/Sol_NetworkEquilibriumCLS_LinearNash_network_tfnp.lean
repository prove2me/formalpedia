-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.network_tfnp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:15:40.78777+00:00
-- url     : https://prove2.me/submissions/0e404c27-d858-4142-9815-feb5a1d129aa

import Definitions.hex_f3.hex_71.Def_NetworkEquilibriumCLS_LinearNash_DagCheck
import Definitions.hex_98.hex_93.Def_NetworkEquilibriumCLS_LinearNash_Complexity
import Theorems.hex_98.hex_f0.Thm_NetworkEquilibriumCLS_checkLang_mem_P_of_clib
import Theorems.hex_c6.hex_29.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_pathOK_iff
import Theorems.hex_6c.hex_4a.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_sparse_nash_iff
import Theorems.hex_35.hex_3d.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_codec_network
import Theorems.hex_47.hex_20.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_nshape_iff
import Theorems.hex_3a.hex_d0.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_aparse_aprint

section NTcheck
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.DagCheck


theorem NT_foldl_min_le_init (l : List ℕ) (a : ℕ) : l.foldl min a ≤ a := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp only [List.foldl_cons]; exact le_trans (ih _) (min_le_left a x)

theorem NT_foldl_min_le (l : List ℕ) (a x : ℕ) (hx : x ∈ l) : l.foldl min a ≤ x := by
  induction l generalizing a with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans (NT_foldl_min_le_init l _) (min_le_right a x)
    · exact ih _ hx

theorem NT_foldl_min_mem (l : List ℕ) (a : ℕ) : l.foldl min a = a ∨ l.foldl min a ∈ l := by
  induction l generalizing a with
  | nil => simp
  | cons y l ih =>
    simp only [List.foldl_cons]
    rcases ih (min a y) with h | h
    · rw [h]; rcases min_choice a y with h' | h'
      · left; exact h'
      · right; rw [h']; simp
    · right; exact List.mem_cons_of_mem _ h

theorem NT_bfStep_getD (d : NData) (w : ℕ → ℕ) (r : List ℕ) (v : ℕ) (hv : v < nV d) :
    (bfStep d w r).getD v 0 = ((List.range (nE d)).map fun e =>
      if eH d e = v then r.getD (eT d e) 0 + w e else r.getD v 0).foldl min (r.getD v 0) := by
  rw [List.getD_eq_getElem _ _ (by simp [bfStep, hv])]
  simp [bfStep]

theorem NT_eT (G : Network) (e : Fin G.edges) : eT (dataOf G) e.val = (G.tail e).val := by
  simp only [eT]; rw [List.getD_eq_getElem _ _ (by simp [dataOf])]; simp [dataOf]

theorem NT_eH (G : Network) (e : Fin G.edges) : eH (dataOf G) e.val = (G.head e).val := by
  simp only [eH]; rw [List.getD_eq_getElem _ _ (by simp [dataOf])]; simp [dataOf]

theorem NT_nE (G : Network) : nE (dataOf G) = G.edges := by simp [nE, dataOf]

/-- One Bellman–Ford round: values never increase. -/
theorem NT_bfStep_le_self (G : Network) (w : ℕ → ℕ) (r : List ℕ) (v : Fin G.vertices) :
    (bfStep (dataOf G) w r).getD v.val 0 ≤ r.getD v.val 0 := by
  rw [NT_bfStep_getD _ _ _ _ v.isLt]; exact NT_foldl_min_le_init _ _

/-- One Bellman–Ford round relaxes every edge. -/
theorem NT_bfStep_edge (G : Network) (w : ℕ → ℕ) (r : List ℕ) (e : Fin G.edges) :
    (bfStep (dataOf G) w r).getD (G.head e).val 0 ≤ r.getD (G.tail e).val 0 + w e.val := by
  rw [NT_bfStep_getD _ _ _ _ (G.head e).isLt]
  apply NT_foldl_min_le
  simp only [List.mem_map, List.mem_range]
  refine ⟨e.val, by rw [NT_nE]; exact e.isLt, ?_⟩
  rw [NT_eH, NT_eT]; simp

theorem NT_isPath_iff (G : Network) (i : Fin G.players) (ps : List (Fin G.edges)) :
    IsPath G i ps ↔ (G.source i :: ps.map G.head).Nodup ∧
      (G.source i :: ps.map G.head).getLast? = some (G.sink i) ∧
      ∀ j : Fin ps.length, (G.source i :: ps.map G.head)[j.val]? = some (G.tail ps[j.val]) := by
  constructor
  · rintro ⟨vs, hnd, hlen, hhd, hlast, hj⟩
    have hvs : vs = G.source i :: ps.map G.head := by
      apply List.ext_getElem?
      intro n
      cases n with
      | zero => rw [List.head?_eq_getElem?] at hhd; simp [hhd]
      | succ n =>
        by_cases hn : n < ps.length
        · rw [(hj ⟨n, hn⟩).2]; simp [hn]
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    subst hvs
    exact ⟨hnd, hlast, fun j => (hj j).1⟩
  · rintro ⟨hnd, hlast, hj⟩
    refine ⟨_, hnd, by simp, by simp, hlast, fun j => ⟨hj j, ?_⟩⟩
    simp

theorem NT_bf_upper (G : Network) (w : ℕ → ℕ) (M : ℕ) (s : Fin G.vertices) (ps : List (Fin G.edges))
    (hj : ∀ j : Fin ps.length, (s :: ps.map G.head)[j.val]? = some (G.tail ps[j.val])) :
    ∀ n j (hjl : j ≤ ps.length), j ≤ n →
      ((bfStep (dataOf G) w)^[n] ((List.range (nV (dataOf G))).map fun v => if v = s.val then 0 else M)).getD
        ((s :: ps.map G.head)[j]'(by simp; omega)).val 0 ≤ ((ps.take j).map fun e => w e.val).sum := by
  intro n
  induction n with
  | zero =>
    intro j hjl hjn
    have : j = 0 := by omega
    subst this
    simp only [Function.iterate_zero, id, List.getElem_cons_zero, List.take_zero, List.map_nil,
      List.sum_nil, nonpos_iff_eq_zero]
    rw [List.getD_eq_getElem _ _ (by simp [nV, dataOf])]
    simp
  | succ n ih =>
    intro j hjl hjn
    rw [Function.iterate_succ_apply']
    cases j with
    | zero =>
      refine le_trans (NT_bfStep_le_self G w _ _) ?_
      exact ih 0 hjl (Nat.zero_le _)
    | succ l =>
      have hl : l < ps.length := by omega
      simp only [List.getElem_cons_succ, List.getElem_map]
      refine le_trans (NT_bfStep_edge G w _ ps[l]) ?_
      have ht := hj ⟨l, hl⟩
      simp only at ht
      rw [List.getElem?_eq_getElem (by simp; omega), Option.some.injEq] at ht
      have := ih l (by omega) (by omega)
      rw [ht] at this
      rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem hl]
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]
      omega

/-- A walk from `s` to `t` along edges, in recursive form. -/
def NTWalk (G : Network) : Fin G.vertices → Fin G.vertices → List (Fin G.edges) → Prop
  | s, t, [] => s = t
  | s, t, e :: es => G.tail e = s ∧ NTWalk G (G.head e) t es

theorem NT_walk_snoc (G : Network) : ∀ (ps : List (Fin G.edges)) (s t : Fin G.vertices),
    NTWalk G s t ps → ∀ e : Fin G.edges, G.tail e = t → NTWalk G s (G.head e) (ps ++ [e]) := by
  intro ps
  induction ps with
  | nil => intro s t h e he; simp only [NTWalk] at h; subst h; simp [NTWalk, he]
  | cons f ps ih => intro s t h e he; exact ⟨h.1, ih _ _ h.2 e he⟩

theorem NT_walk_drop (G : Network) : ∀ (es : List (Fin G.edges)) (u t : Fin G.vertices),
    NTWalk G u t es → ∀ k (hk : k ≤ es.length),
      NTWalk G ((u :: es.map G.head)[k]'(by simp; omega)) t (es.drop k) ∧
      (u :: es.map G.head).drop k = (u :: es.map G.head)[k]'(by simp; omega) :: (es.drop k).map G.head := by
  intro es
  induction es with
  | nil => intro u t h k hk; have : k = 0 := by simp at hk; omega
           subst this; exact ⟨h, rfl⟩
  | cons e es ih =>
    intro u t h k hk
    cases k with
    | zero => exact ⟨h, rfl⟩
    | succ k =>
      have := ih (G.head e) t h.2 k (by simp at hk; omega)
      simpa using this

theorem NT_walk_simplify (G : Network) (w : ℕ → ℕ) : ∀ (es : List (Fin G.edges)) (s t : Fin G.vertices),
    NTWalk G s t es → ∃ es', NTWalk G s t es' ∧ (s :: es'.map G.head).Nodup ∧
      (es'.map fun e => w e.val).sum ≤ (es.map fun e => w e.val).sum := by
  intro es
  induction es with
  | nil => intro s t h; exact ⟨[], h, by simp, le_rfl⟩
  | cons e es ih =>
    intro s t h
    obtain ⟨es'', hw, hnd, hsum⟩ := ih (G.head e) t h.2
    by_cases hs : s ∈ G.head e :: es''.map G.head
    · obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hs
      have hk' : k ≤ es''.length := by simp at hk; omega
      obtain ⟨hw', hd'⟩ := NT_walk_drop G es'' (G.head e) t hw k hk'
      refine ⟨es''.drop k, ?_, ?_, ?_⟩
      · rw [hkv] at hw'; exact hw'
      · rw [← hkv, ← hd']; exact hnd.sublist (List.drop_sublist _ _)
      · have : ((es''.drop k).map fun e => w e.val).sum ≤ (es''.map fun e => w e.val).sum := by
          exact ((List.drop_sublist _ _).map _).sum_le_sum (fun _ _ => Nat.zero_le _)
        simp only [List.map_cons, List.sum_cons]; omega
    · refine ⟨e :: es'', ⟨h.1, hw⟩, ?_, ?_⟩
      · simp only [List.map_cons]; exact List.nodup_cons.2 ⟨hs, hnd⟩
      · simp only [List.map_cons, List.sum_cons]; omega

theorem NT_walk_index (G : Network) : ∀ (es : List (Fin G.edges)) (s t : Fin G.vertices),
    NTWalk G s t es → (s :: es.map G.head).getLast? = some t ∧
      ∀ j : Fin es.length, (s :: es.map G.head)[j.val]? = some (G.tail es[j.val]) := by
  intro es
  induction es with
  | nil => intro s t h; simp only [NTWalk] at h; subst h; exact ⟨by simp, fun j => absurd j.isLt (by simp)⟩
  | cons e es ih =>
    intro s t h
    obtain ⟨h1, h2⟩ := ih (G.head e) t h.2
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, List.getLast?_cons_cons]; exact h1
    · rintro ⟨j, hj⟩
      cases j with
      | zero => simp [h.1]
      | succ j =>
        have := h2 ⟨j, by simp at hj; omega⟩
        simpa using this

theorem NT_bf_lower (G : Network) (w : ℕ → ℕ) (M : ℕ) (s : Fin G.vertices) :
    ∀ n (v : Fin G.vertices),
      ((bfStep (dataOf G) w)^[n] ((List.range (nV (dataOf G))).map fun v => if v = s.val then 0 else M)).getD
        v.val 0 < M →
      ∃ ps, NTWalk G s v ps ∧ (ps.map fun e => w e.val).sum ≤
      ((bfStep (dataOf G) w)^[n] ((List.range (nV (dataOf G))).map fun v => if v = s.val then 0 else M)).getD
        v.val 0 := by
  intro n
  induction n with
  | zero =>
    intro v hv
    simp only [Function.iterate_zero, id] at hv ⊢
    rw [List.getD_eq_getElem _ _ (by simp [nV, dataOf])] at hv ⊢
    simp only [List.getElem_map, List.getElem_range] at hv ⊢
    split_ifs at hv ⊢ with hvs
    · have : v = s := Fin.ext hvs
      subst this
      exact ⟨[], rfl, by simp⟩
    · exact absurd hv (lt_irrefl _)
  | succ n ih =>
    intro v hv
    set r := (bfStep (dataOf G) w)^[n] ((List.range (nV (dataOf G))).map fun v => if v = s.val then 0 else M)
    rw [Function.iterate_succ_apply'] at hv ⊢
    rw [NT_bfStep_getD _ _ _ _ v.isLt] at hv ⊢
    rcases NT_foldl_min_mem ((List.range (nE (dataOf G))).map fun e =>
      if eH (dataOf G) e = v.val then r.getD (eT (dataOf G) e) 0 + w e else r.getD v.val 0)
      (r.getD v.val 0) with h | h
    · rw [h] at hv ⊢; exact ih v hv
    · simp only [List.mem_map, List.mem_range] at h
      obtain ⟨e, he, hval⟩ := h
      rw [← hval] at hv ⊢
      split_ifs at hv ⊢ with hev
      · rw [NT_nE] at he
        have hT := NT_eT G ⟨e, he⟩
        have hH := NT_eH G ⟨e, he⟩
        simp only at hT hH
        rw [hT] at hv ⊢
        obtain ⟨ps, hw, hsum⟩ := ih (G.tail ⟨e, he⟩) (by omega)
        have hv' : G.head ⟨e, he⟩ = v := Fin.ext (by rw [← hH]; exact hev)
        refine ⟨ps ++ [⟨e, he⟩], ?_, ?_⟩
        · rw [← hv']; exact NT_walk_snoc G ps s _ hw ⟨e, he⟩ rfl
        · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
            List.sum_nil, add_zero]
          omega
      · exact ih v hv

/-- Bellman–Ford on an arbitrary network (no acyclicity, parallel edges allowed). -/
theorem NT_bf_spec (G : Network) (w : ℕ → ℕ) (M dflt : ℕ)
    (i : Fin G.players) :
    (∀ es : List (Fin G.edges), IsPath G i es →
      (bf (dataOf G) w (G.source i).val M).getD (G.sink i).val dflt ≤
        (es.map fun e => w e.val).sum) ∧
    ((bf (dataOf G) w (G.source i).val M).getD (G.sink i).val dflt < M →
      ∃ es : List (Fin G.edges), IsPath G i es ∧
        (es.map fun e => w e.val).sum ≤ (bf (dataOf G) w (G.source i).val M).getD (G.sink i).val dflt) := by
  have hlen : ∀ n, ((bfStep (dataOf G) w)^[n] ((List.range (nV (dataOf G))).map
      fun v => if v = (G.source i).val then 0 else M)).length = G.vertices := by
    intro n; cases n with
    | zero => simp [nV, dataOf]
    | succ n => rw [Function.iterate_succ_apply']; simp [bfStep, nV, dataOf]
  have hdf : (bf (dataOf G) w (G.source i).val M).getD (G.sink i).val dflt =
      (bf (dataOf G) w (G.source i).val M).getD (G.sink i).val 0 := by
    unfold bf
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact (G.sink i).isLt),
      List.getD_eq_getElem _ _ (by rw [hlen]; exact (G.sink i).isLt)]
  rw [hdf]
  constructor
  · intro es hes
    obtain ⟨hnd, hlast, hj⟩ := (NT_isPath_iff G i es).1 hes
    have hle : es.length ≤ G.vertices := by
      have := hnd.length_le_card
      simp only [Fintype.card_fin, List.length_cons, List.length_map] at this
      omega
    have := NT_bf_upper G w M (G.source i) es hj (nV (dataOf G)) es.length le_rfl hle
    have hl : (G.source i :: es.map G.head)[es.length]'(by simp) = G.sink i := by
      rw [List.getLast?_eq_getElem?] at hlast
      simp only [List.length_cons, List.length_map, Nat.add_sub_cancel] at hlast
      rw [List.getElem?_eq_getElem (by simp)] at hlast
      exact Option.some.inj hlast
    rw [hl, List.take_length] at this
    exact this
  · intro hlt
    obtain ⟨ps, hw, hsum⟩ := NT_bf_lower G w M (G.source i) (nV (dataOf G)) (G.sink i) hlt
    obtain ⟨es, hw', hnd, hs⟩ := NT_walk_simplify G w ps _ _ hw
    obtain ⟨hl, hj⟩ := NT_walk_index G es _ _ hw'
    exact ⟨es, (NT_isPath_iff G i es).2 ⟨hnd, hl, hj⟩, le_trans hs hsum⟩



theorem NTn_scaleN (q : ℚ) (D : ℕ) (hq : 0 ≤ q) (hd : q.den ∣ D) : (scaleN q D : ℚ) = q * D := by
  unfold scaleN
  obtain ⟨c, rfl⟩ := hd
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  rw [Nat.mul_div_cancel_left _ q.pos]
  have hnum : (0 : ℤ) ≤ q.num := Rat.num_nonneg.2 hq
  rw [Nat.cast_mul, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]
  rw [show ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) by exact_mod_cast Int.toNat_of_nonneg hnum]

theorem NTn_dvd_prod (l : List ℕ) (x : ℕ) (hx : x ∈ l) : x ∣ l.prod := List.dvd_prod hx

theorem NTn_dP_pos (a : AData) : 0 < dP a := by
  unfold dP
  apply List.prod_pos
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨en, -, rfl⟩ := hx
  exact en.2.pos

theorem NTn_dA_pos (d : NData) : 0 < dA d := by
  unfold dA
  apply List.prod_pos
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨e, -, rfl⟩ := hx
  exact (eA d e).pos

theorem NTn_den_dvd_dP (a : AData) (j : ℕ) (en : List ℕ × ℚ) (hen : en ∈ entries a j) :
    en.2.den ∣ dP a := by
  apply NTn_dvd_prod
  simp only [List.mem_map, List.mem_flatten]
  refine ⟨en, ⟨entries a j, ?_, hen⟩, rfl⟩
  unfold entries at hen ⊢
  by_cases hj : j < a.length
  · rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  · rw [List.getD_eq_default _ _ (by omega)] at hen; simp at hen

theorem NTn_eA_den_dvd (d : NData) (e : ℕ) : (eA d e).den ∣ dA d := by
  by_cases he : e < nE d
  · apply NTn_dvd_prod; simp only [List.mem_map, List.mem_range]; exact ⟨e, he, rfl⟩
  · have : eA d e = 0 := by
      unfold eA nE at *; rw [List.getD_eq_default _ _ (by omega)]
    rw [this]; simp

theorem NTn_sum_filter_ne (n : ℕ) (i : Fin n) (f : ℕ → ℚ) :
    (((List.range n).filter (· ≠ i.val)).map f).sum = ∑ j ∈ Finset.univ.erase i, f j.val := by
  have h1 : (((List.range n).filter (· ≠ i.val)).map f).sum =
      ∑ j ∈ (Finset.range n).erase i.val, f j := by
    rw [← List.sum_toFinset _ ((List.nodup_range).filter _)]
    congr 1
    ext j; simp [Finset.mem_erase, and_comm]
  rw [h1, Finset.sum_erase_eq_sub (Finset.mem_range.2 i.isLt),
    Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_eq_sum_range (fun j => f j) n]

theorem NTn_entries_ofFn (G : Network) (a : SparseAnswer G) (j : Fin G.players) :
    entries (List.ofFn a) j.val = a j := by
  simp [entries, List.getD_eq_getElem?_getD]

theorem NTn_useN_list (l : List (List ℕ × ℚ)) (D e : ℕ) (hl : ∀ en ∈ l, 0 ≤ en.2 ∧ en.2.den ∣ D) :
    (((l.map fun en => if e ∈ en.1 then scaleN en.2 D else 0).sum : ℕ) : ℚ) =
      D * (l.map fun en => if e ∈ en.1 then en.2 else 0).sum := by
  induction l with
  | nil => simp
  | cons en l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)), mul_add]
    congr 1
    split_ifs
    · rw [NTn_scaleN _ _ (hl en (by simp)).1 (hl en (by simp)).2]; ring
    · simp

theorem NTn_eA_nonneg (G : Network) (hG : NetworkValid G) (e : ℕ) : 0 ≤ eA (dataOf G) e := by
  by_cases he : e < G.edges
  · have : eA (dataOf G) e = G.alpha ⟨e, he⟩ := by
      simp only [eA]; rw [List.getD_eq_getElem _ _ (by simp [dataOf, he])]; simp [dataOf]
    rw [this]; exact hG.2.2.1 _
  · simp only [eA]; rw [List.getD_eq_default _ _ (by simp [dataOf]; omega)]

theorem NTn_wN (G : Network) (hG : NetworkValid G) (a : SparseAnswer G)
    (ha : ∀ i, ∀ en ∈ a i, 0 ≤ en.2) (i : Fin G.players) (e : ℕ) :
    (wN (dataOf G) (List.ofFn a) i.val e : ℚ) = dA (dataOf G) * dP (List.ofFn a) *
      (eA (dataOf G) e * (1 + ∑ j ∈ Finset.univ.erase i,
        ((a j).map fun f => if e ∈ f.1 then f.2 else 0).sum)) := by
  unfold wN
  have hnP : nP (dataOf G) = G.players := by simp [nP, dataOf]
  rw [Nat.cast_mul, NTn_scaleN _ _ (NTn_eA_nonneg G hG e) (NTn_eA_den_dvd _ e), Nat.cast_add,
    Nat.cast_list_sum, List.map_map, hnP]
  rw [NTn_sum_filter_ne G.players i (Nat.cast ∘ fun j => useN (List.ofFn a) j e)]
  have : ∀ j : Fin G.players, ((Nat.cast ∘ fun j => useN (List.ofFn a) j e) j.val : ℚ) =
      dP (List.ofFn a) * ((a j).map fun f => if e ∈ f.1 then f.2 else 0).sum := by
    intro j
    simp only [Function.comp, useN]
    rw [NTn_entries_ofFn]
    apply NTn_useN_list
    intro en hen
    refine ⟨ha j en hen, NTn_den_dvd_dP _ j.val en ?_⟩
    rw [NTn_entries_ofFn]; exact hen
  rw [Finset.sum_congr rfl (fun j _ => this j), ← Finset.mul_sum]
  ring

theorem NTn_isPath_nodup (G : Network) (i : Fin G.players) (es : List (Fin G.edges))
    (h : IsPath G i es) : es.Nodup := by
  obtain ⟨vs, hnd, hlen, hhd, -, hj⟩ := h
  have hvs : vs = G.source i :: es.map G.head := by
    apply List.ext_getElem?
    intro n
    cases n with
    | zero => rw [List.head?_eq_getElem?] at hhd; simp [hhd]
    | succ n =>
      by_cases hn : n < es.length
      · rw [(hj ⟨n, hn⟩).2]; simp [hn]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  rw [hvs] at hnd
  exact (List.nodup_cons.1 hnd).2.of_map _

theorem NTn_sum_le_total (n : ℕ) (w : ℕ → ℕ) (es : List (Fin n)) (h : es.Nodup) :
    (es.map fun e => w e.val).sum ≤ ((List.range n).map w).sum := by
  rw [← List.sum_toFinset _ h, ← List.sum_toFinset _ List.nodup_range]
  rw [List.toFinset_range, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem NT_nash_test_iff (G : Network) (hG : NetworkValid G)
    (a : SparseAnswer G)
    (ha : ∀ i, (∀ en ∈ a i, PathListValid G i en.1 ∧ 0 ≤ en.2) ∧ ((a i).map Prod.snd).sum = 1)
    (i : Fin G.players) :
    expN (dataOf G) (List.ofFn a) i.val ≤ dP (List.ofFn a) * bestN (dataOf G) (List.ofFn a) i.val ↔
      ∀ es : List (Fin G.edges), IsPath G i es →
        ((a i).map fun en => en.2 * (en.1.map fun e => eA (dataOf G) e *
            (1 + ∑ j ∈ Finset.univ.erase i, ((a j).map fun f => if e ∈ f.1 then f.2 else 0).sum)).sum).sum ≤
        (es.map fun e => eA (dataOf G) e.val *
            (1 + ∑ j ∈ Finset.univ.erase i, ((a j).map fun f => if e.val ∈ f.1 then f.2 else 0).sum)).sum := by
  set W : ℕ → ℚ := fun e => eA (dataOf G) e *
    (1 + ∑ j ∈ Finset.univ.erase i, ((a j).map fun f => if e ∈ f.1 then f.2 else 0).sum) with hW
  set A := List.ofFn a
  set d := dataOf G
  have hp : ∀ i, ∀ en ∈ a i, 0 ≤ en.2 := fun i en hen => ((ha i).1 en hen).2
  have hDA : (0 : ℚ) < dA d := by exact_mod_cast NTn_dA_pos d
  have hDP : (0 : ℚ) < dP A := by exact_mod_cast NTn_dP_pos A
  have hw : ∀ e, (wN d A i.val e : ℚ) = dA d * dP A * W e := fun e => NTn_wN G hG a hp i e
  have hcost : ∀ l : List ℕ, (costN d A i.val l : ℚ) = dA d * dP A * (l.map W).sum := by
    intro l
    unfold costN
    rw [Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro e _; exact hw e
  have hexp : (expN d A i.val : ℚ) = dP A * (dA d * dP A) *
      ((a i).map fun en => en.2 * (en.1.map W).sum).sum := by
    unfold expN
    rw [NTn_entries_ofFn, Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro en hen
    simp only [Function.comp, Nat.cast_mul]
    rw [NTn_scaleN _ _ (hp i en hen) (NTn_den_dvd_dP A i.val en (by rw [NTn_entries_ofFn]; exact hen)),
      hcost]
    ring
  -- Bellman–Ford facts
  have hpS : pS d i.val = (G.source i).val := by
    simp only [pS, d]; rw [List.getD_eq_getElem _ _ (by simp [dataOf])]; simp [dataOf]
  have hpT : pT d i.val = (G.sink i).val := by
    simp only [pT, d]; rw [List.getD_eq_getElem _ _ (by simp [dataOf])]; simp [dataOf]
  have hnE : nE d = G.edges := by simp [nE, d, dataOf]
  have hbf := NT_bf_spec G (wN d A i.val) (1 + ((List.range (nE d)).map (wN d A i.val)).sum) 0 i
  have hbest : bestN d A i.val = (bf (dataOf G) (wN d A i.val) (G.source i).val
      (1 + ((List.range (nE d)).map (wN d A i.val)).sum)).getD (G.sink i).val 0 := by
    unfold bestN; rw [hpS, hpT]
  rw [← hbest] at hbf
  have hpathcost : ∀ es : List (Fin G.edges), ((es.map fun e => wN d A i.val e.val).sum : ℚ) =
      dA d * dP A * (es.map fun e => W e.val).sum := by
    intro es
    rw [Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro e _; exact hw e.val
  obtain ⟨es0, hes0⟩ := hG.2.2.2 i
  have hlt : bestN d A i.val < 1 + ((List.range (nE d)).map (wN d A i.val)).sum := by
    have h1 := hbf.1 es0 hes0
    have h2 := NTn_sum_le_total G.edges (wN d A i.val) es0 (NTn_isPath_nodup G i es0 hes0)
    rw [hnE]; omega
  obtain ⟨esS, hesS, hsS⟩ := hbf.2 hlt
  have hkey : (0 : ℚ) < dP A * (dA d * dP A) := mul_pos hDP (mul_pos hDA hDP)
  constructor
  · intro h es hes
    have h1 : (expN d A i.val : ℚ) ≤ dP A * bestN d A i.val := by exact_mod_cast h
    have h2 : (bestN d A i.val : ℚ) ≤ (es.map fun e => wN d A i.val e.val).sum := by
      exact_mod_cast hbf.1 es hes
    rw [hpathcost] at h2
    rw [hexp] at h1
    have h3 : dP A * (dA d * dP A) * ((a i).map fun en => en.2 * (en.1.map W).sum).sum ≤
        dP A * (dA d * dP A) * (es.map fun e => W e.val).sum := by
      calc _ ≤ dP A * (bestN d A i.val : ℚ) := h1
        _ ≤ dP A * (dA d * dP A * (es.map fun e => W e.val).sum) :=
          mul_le_mul_of_nonneg_left h2 hDP.le
        _ = _ := by ring
    exact le_of_mul_le_mul_left h3 hkey
  · intro h
    have h1 := h esS hesS
    have h2 : ((esS.map fun e => wN d A i.val e.val).sum : ℚ) ≤ bestN d A i.val := by
      exact_mod_cast hsS
    rw [hpathcost] at h2
    have h3 : (expN d A i.val : ℚ) ≤ dP A * bestN d A i.val := by
      rw [hexp]
      calc _ ≤ dP A * (dA d * dP A) * (esS.map fun e => W e.val).sum :=
            mul_le_mul_of_nonneg_left h1 hkey.le
        _ = dP A * (dA d * dP A * (esS.map fun e => W e.val).sum) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 hDP.le
    exact_mod_cast h3



theorem NT_ansOK_iff (G : Network) (hG : NetworkValid G)
    (a : SparseAnswer G) :
    ansOK (dataOf G) (List.ofFn a) = true ↔ SparseAnswerValid G a := by
  have hnP : nP (dataOf G) = G.players := by simp [nP, dataOf]
  have hent : ∀ i : Fin G.players, entries (List.ofFn a) i.val = a i := by
    intro i; simp [entries, List.getD_eq_getElem?_getD]
  have hval : ∀ i : Fin G.players,
      ((∀ x ∈ entries (List.ofFn a) i.val, pathOK (dataOf G) i.val x.1 = true ∧ 0 ≤ x.2) ∧
        ((entries (List.ofFn a) i.val).map Prod.snd).sum = 1) ↔
      ((∀ en ∈ a i, PathListValid G i en.1 ∧ 0 ≤ en.2) ∧ ((a i).map Prod.snd).sum = 1) := by
    intro i
    rw [hent]
    simp only [pathOK_iff]
  simp only [ansOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, hnP]
  unfold SparseAnswerValid
  constructor
  · intro h
    have hv : ∀ i, (∀ en ∈ a i, PathListValid G i en.1 ∧ 0 ≤ en.2) ∧ ((a i).map Prod.snd).sum = 1 := by
      intro i
      have := h i.val i.isLt
      exact (hval i).1 ⟨this.1.1, this.1.2⟩
    refine ⟨hv, (sparse_nash_iff G a hv).2 ?_⟩
    intro i
    exact (NT_nash_test_iff G hG a hv i).1 (h i.val i.isLt).2
  · rintro ⟨hv, hN⟩ i hi
    have hvi := (hval ⟨i, hi⟩).2 (hv ⟨i, hi⟩)
    exact ⟨hvi, (NT_nash_test_iff G hG a hv ⟨i, hi⟩).2 ((sparse_nash_iff G a hv).1 hN ⟨i, hi⟩)⟩

/-- Validity test for general networks: nonnegative coefficients and every sink reachable. -/
def NTnetOK (d : NData) : Bool := alphaOK d && reachOK d

/-- The verifier for `bounded networkSearch k`. -/
def NTnetCheck (k : ℕ) (x y : List Bool) : Bool :=
  decide (nprint (nparse x) = x) && nshape (nparse x) && NTnetOK (nparse x) &&
    decide (aprint (aparse y) = y) && decide ((aparse y).length = nP (nparse x)) &&
    ansOK (nparse x) (aparse y) && decide (y.length ≤ (x.length + 1) ^ k + k)

theorem NT_netOK_iff (G : Network) (hV : 0 < G.vertices) (hP : 0 < G.players) :
    NTnetOK (dataOf G) = true ↔ NetworkValid G := by
  have hE : ∀ e : Fin G.edges, (dataOf G).2.1.getD e.val (0, 0, 0) =
      ((G.tail e).val, (G.head e).val, G.alpha e) := by
    intro e; rw [List.getD_eq_getElem _ _ (by simp [dataOf])]; simp [dataOf]
  have hPl : ∀ i : Fin G.players, (dataOf G).2.2.getD i.val (0, 0) =
      ((G.source i).val, (G.sink i).val) := by
    intro i; rw [List.getD_eq_getElem _ _ (by simp [dataOf])]; simp [dataOf]
  have hnE : nE (dataOf G) = G.edges := by simp [nE, dataOf]
  have hnP : nP (dataOf G) = G.players := by simp [nP, dataOf]
  have halpha : alphaOK (dataOf G) = true ↔ ∀ e, 0 ≤ G.alpha e := by
    simp only [alphaOK, List.all_eq_true, List.mem_range, decide_eq_true_eq, hnE]
    constructor
    · intro h e; have := h e.val e.isLt; simp only [eA] at this; rw [hE e] at this; exact this
    · intro h e he; have := h ⟨e, he⟩; simp only [eA]; rw [hE ⟨e, he⟩]; exact this
  have hreach : reachOK (dataOf G) = true ↔ ∀ i, ∃ es, IsPath G i es := by
    simp only [reachOK, List.all_eq_true, List.mem_range, decide_eq_true_eq, hnP]
    constructor
    · intro h i
      have h0 := h i.val i.isLt
      simp only [pS, pT, hPl i] at h0
      obtain ⟨es, hes, -⟩ := (NT_bf_spec G (fun _ => 0) 1 1 i).2 (by rw [h0]; exact Nat.one_pos)
      exact ⟨es, hes⟩
    · intro h i hi
      obtain ⟨es, hes⟩ := h ⟨i, hi⟩
      have := (NT_bf_spec G (fun _ => 0) 1 1 ⟨i, hi⟩).1 es hes
      simp only [pS, pT, hPl ⟨i, hi⟩]
      simpa using this
  simp only [NTnetOK, Bool.and_eq_true]
  constructor
  · rintro ⟨ha, hr⟩
    exact ⟨hP, hV, halpha.1 ha, hreach.1 hr⟩
  · rintro ⟨-, -, ha, hr⟩
    exact ⟨halpha.2 ha, hreach.2 hr⟩

theorem NT_netCheck_spec (k : ℕ) (x y : List Bool) :
    NTnetCheck k x y = true ↔ (bounded networkSearch k).valid x ∧ (bounded networkSearch k).answer x y := by
  have hEnc : ∀ (G : Network) (a : SparseAnswer G), encSparseAnswer G a = aprint (List.ofFn a) := by
    intro G a; rfl
  have hnP : ∀ G : Network, nP (dataOf G) = G.players := by
    intro G; simp [nP, dataOf]
  constructor
  · intro h
    simp only [NTnetCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hpr, hsh⟩, hnet⟩, hapr⟩, hlen⟩, hans⟩, hk⟩ := h
    obtain ⟨G, hGd, hV, hP⟩ := (nshape_iff _).1 hsh
    rw [← hGd] at hpr hnet hlen hans
    have hx : encNetwork G = x := by rw [← (codec_network G).2]; exact hpr
    have hval := (NT_netOK_iff G hV hP).1 hnet
    rw [hnP] at hlen
    let a : SparseAnswer G := fun i => (aparse y).get ⟨i.val, by rw [hlen]; exact i.isLt⟩
    have ha : List.ofFn a = aparse y := by
      apply List.ext_get
      · simp [hlen]
      · intro n h1 h2; simp [a]
    rw [← ha] at hans hapr
    refine ⟨⟨G, hval, hx⟩, ⟨G, hval, hx, a, ?_, (NT_ansOK_iff G hval a).1 hans⟩, hk⟩
    rw [hEnc]; exact hapr
  · rintro ⟨⟨G1, hv1, hx1⟩, ⟨G, hval, hx, a, hy, hsv⟩, hk⟩
    have hpx : nparse x = dataOf G := by rw [← hx]; exact (codec_network G).1
    have hya : aparse y = List.ofFn a := by rw [← hy, hEnc, aparse_aprint]
    simp only [NTnetCheck, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hk⟩
    · rw [hpx, (codec_network G).2, hx]
    · rw [hpx]; exact (nshape_iff _).2 ⟨G, rfl, hval.2.1, hval.1⟩
    · rw [hpx]; exact (NT_netOK_iff G hval.2.1 hval.1).2 hval
    · rw [hya, ← hEnc, hy]
    · rw [hya, hpx, hnP]; simp
    · rw [hya, hpx]; exact (NT_ansOK_iff G hval a).2 hsv

end NTcheck
set_option autoImplicit false
namespace P1
open NetworkEquilibriumCLS.LinearNash.DagCheck
open LinearChoresCLS.Codec
open Turing.MultiTapeTM
open Encoding (encRat)
abbrev encND : NData ↪ List Bool :=
  encPair encUnary (encPair (encList (encPair encNat (encPair encNat encRat))) (encList (encPair encNat encNat)))
attribute [local irreducible] natVal natRest ratVal ratRest listOf
@[fun_prop] theorem P1natVal_p {α : Type} {input : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f input encBits) :
    ComputableInPolyTime (fun a => natVal (f a)) input encNat := (ComputableInPolyTime.of_tidy natVal_poly).comp hf
@[fun_prop] theorem P1natRest_p {α : Type} {input : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f input encBits) :
    ComputableInPolyTime (fun a => natRest (f a)) input encBits := (ComputableInPolyTime.of_tidy natRest_poly).comp hf
@[fun_prop] theorem P1ratVal_p {α : Type} {input : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f input encBits) :
    ComputableInPolyTime (fun a => ratVal (f a)) input encRat := ratVal_poly.comp hf
@[fun_prop] theorem P1ratRest_p {α : Type} {input : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f input encBits) :
    ComputableInPolyTime (fun a => ratRest (f a)) input encBits := (ComputableInPolyTime.of_tidy ratRest_poly).comp hf
theorem edgeVal_poly : ComputableInPolyTime edgeVal encBits (encPair encNat (encPair encNat encRat)) := by
  unfold edgeVal; fun_prop
theorem edgeRest_poly : ComputableInPolyTime edgeRest encBits encBits := by
  unfold edgeRest; fun_prop
theorem plVal_poly : ComputableInPolyTime plVal encBits (encPair encNat encNat) := by
  unfold plVal; fun_prop
theorem plRest_poly : ComputableInPolyTime plRest encBits encBits := by
  unfold plRest; fun_prop
theorem natsOf_poly : ComputableTidilyInPolyTime natsOf encBits (encPair (encList encNat) encBits) :=
  listOf_poly natVal natRest natVal_poly natRest_poly natRest_le
theorem edges_poly : ComputableTidilyInPolyTime (listOf edgeVal edgeRest) encBits
    (encPair (encList (encPair encNat (encPair encNat encRat))) encBits) :=
  listOf_poly edgeVal edgeRest edgeVal_poly.tidy edgeRest_poly.tidy
    (fun w => by unfold edgeRest; exact (ratRest_le _).trans ((natRest_le _).trans (natRest_le _)))
theorem pls_poly : ComputableTidilyInPolyTime (listOf plVal plRest) encBits
    (encPair (encList (encPair encNat encNat)) encBits) :=
  listOf_poly plVal plRest plVal_poly.tidy plRest_poly.tidy
    (fun w => by unfold plRest; exact (natRest_le _).trans (natRest_le _))
theorem nparse_poly : ComputableInPolyTime nparse encBits encND := by
  unfold nparse
  have h1 := natsOf_poly
  have h2 := edges_poly.comp h1.snd'
  have h3 := pls_poly.comp h2.snd'
  exact .of_tidy (((ComputableTidilyInPolyTime.length_list _).comp h1.fst').prod (h2.fst'.prod h3.fst'))
theorem lnList_poly {A : Type} {encA : A ↪ List Bool} (f : A → List Bool)
    (hf : ComputableTidilyInPolyTime f encA encBits) :
    ComputableTidilyInPolyTime (fun l : List A => NetworkEquilibriumCLS.LinearNash.encList f l)
      (encList encA) encBits := by
  unfold NetworkEquilibriumCLS.LinearNash.encList
  exact ComputableTidilyInPolyTime.bitsAppend
    (lnNat_poly.comp (ComputableTidilyInPolyTime.unary_to_binary.comp
      (ComputableTidilyInPolyTime.length_list encA)))
    (ComputableTidilyInPolyTime.flatMapToBitsWithInput ComputableTidilyInPolyTime.id'
      (hf.comp (ComputableTidilyInPolyTime.snd _ _)))
theorem edgeEnc_poly : ComputableTidilyInPolyTime edgeEnc (encPair encNat (encPair encNat encRat)) encBits := by
  unfold edgeEnc
  exact ComputableTidilyInPolyTime.bitsAppend (ComputableTidilyInPolyTime.bitsAppend
    (lnNat_poly.comp (ComputableTidilyInPolyTime.fst _ _))
    (lnNat_poly.comp ((ComputableTidilyInPolyTime.fst _ _).comp (ComputableTidilyInPolyTime.snd _ _))))
    (lnRat_poly.comp ((ComputableTidilyInPolyTime.snd _ _).comp (ComputableTidilyInPolyTime.snd _ _)))
theorem plEnc_poly : ComputableTidilyInPolyTime plEnc (encPair encNat encNat) encBits := by
  unfold plEnc
  exact ComputableTidilyInPolyTime.bitsAppend (lnNat_poly.comp (ComputableTidilyInPolyTime.fst _ _))
    (lnNat_poly.comp (ComputableTidilyInPolyTime.snd _ _))
theorem nprint_poly : ComputableInPolyTime nprint encND encBits := by
  unfold nprint
  have hr : ComputableTidilyInPolyTime (fun d : NData => List.range d.1) encND (encList encUnary) :=
    ComputableTidilyInPolyTime.range.comp (ComputableTidilyInPolyTime.fst _ _)
  have hn : ComputableTidilyInPolyTime (fun n : ℕ => NetworkEquilibriumCLS.LinearNash.encNat n) encUnary encBits :=
    lnNat_poly.comp ComputableTidilyInPolyTime.unary_to_binary
  exact .of_tidy (ComputableTidilyInPolyTime.bitsAppend (ComputableTidilyInPolyTime.bitsAppend
    ((lnList_poly _ hn).comp hr)
    ((lnList_poly _ edgeEnc_poly).comp ((ComputableTidilyInPolyTime.fst _ _).comp (ComputableTidilyInPolyTime.snd _ _))))
    ((lnList_poly _ plEnc_poly).comp ((ComputableTidilyInPolyTime.snd _ _).comp (ComputableTidilyInPolyTime.snd _ _))))
end P1
namespace P1
open NetworkEquilibriumCLS.LinearNash.DagCheck
open LinearChoresCLS.Codec
open Turing.MultiTapeTM
open Encoding (encRat)
@[fun_prop] theorem ltNU_p {α : Type} {input : α ↪ List Bool} {l r : α → ℕ}
    (hl : ComputableInPolyTime l input encNat) (hr : ComputableInPolyTime r input encUnary) :
    ComputableInPolyTime (fun a => decide (l a < r a)) input encBool :=
  ComputableInPolyTime.binary_lt' hl ((ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.unary_to_binary).comp hr)
theorem nV_poly : ComputableInPolyTime nV encND encUnary := by unfold nV; fun_prop
theorem nE_poly : ComputableInPolyTime nE encND encUnary := by unfold nE; fun_prop
theorem nP_poly : ComputableInPolyTime nP encND encUnary := by unfold nP; fun_prop
theorem eT_poly : ComputableInPolyTime (fun p : NData × ℕ => eT p.1 p.2) (encPair encND encUnary) encNat := by
  unfold eT; fun_prop
theorem eH_poly : ComputableInPolyTime (fun p : NData × ℕ => eH p.1 p.2) (encPair encND encUnary) encNat := by
  unfold eH; fun_prop
theorem eA_poly : ComputableInPolyTime (fun p : NData × ℕ => eA p.1 p.2) (encPair encND encUnary) encRat := by
  unfold eA; fun_prop
theorem pS_poly : ComputableInPolyTime (fun p : NData × ℕ => pS p.1 p.2) (encPair encND encUnary) encNat := by
  unfold pS; fun_prop
theorem pT_poly : ComputableInPolyTime (fun p : NData × ℕ => pT p.1 p.2) (encPair encND encUnary) encNat := by
  unfold pT; fun_prop
@[fun_prop] theorem nV_p {α : Type} {input : α ↪ List Bool} {d : α → NData}
    (hd : ComputableInPolyTime d input encND) : ComputableInPolyTime (fun a => nV (d a)) input encUnary :=
  nV_poly.comp hd
@[fun_prop] theorem nE_p {α : Type} {input : α ↪ List Bool} {d : α → NData}
    (hd : ComputableInPolyTime d input encND) : ComputableInPolyTime (fun a => nE (d a)) input encUnary :=
  nE_poly.comp hd
@[fun_prop] theorem nP_p {α : Type} {input : α ↪ List Bool} {d : α → NData}
    (hd : ComputableInPolyTime d input encND) : ComputableInPolyTime (fun a => nP (d a)) input encUnary :=
  nP_poly.comp hd
@[fun_prop] theorem eT_p {α : Type} {input : α ↪ List Bool} {d : α → NData} {e : α → ℕ}
    (hd : ComputableInPolyTime d input encND) (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun a => eT (d a) (e a)) input encNat :=
  eT_poly.comp (f := fun p : NData × ℕ => eT p.1 p.2) (g := fun a => (d a, e a)) (hd.prod he)
@[fun_prop] theorem eH_p {α : Type} {input : α ↪ List Bool} {d : α → NData} {e : α → ℕ}
    (hd : ComputableInPolyTime d input encND) (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun a => eH (d a) (e a)) input encNat :=
  eH_poly.comp (f := fun p : NData × ℕ => eH p.1 p.2) (g := fun a => (d a, e a)) (hd.prod he)
@[fun_prop] theorem eA_p {α : Type} {input : α ↪ List Bool} {d : α → NData} {e : α → ℕ}
    (hd : ComputableInPolyTime d input encND) (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun a => eA (d a) (e a)) input encRat :=
  eA_poly.comp (f := fun p : NData × ℕ => eA p.1 p.2) (g := fun a => (d a, e a)) (hd.prod he)
@[fun_prop] theorem pS_p {α : Type} {input : α ↪ List Bool} {d : α → NData} {e : α → ℕ}
    (hd : ComputableInPolyTime d input encND) (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun a => pS (d a) (e a)) input encNat :=
  pS_poly.comp (f := fun p : NData × ℕ => pS p.1 p.2) (g := fun a => (d a, e a)) (hd.prod he)
@[fun_prop] theorem pT_p {α : Type} {input : α ↪ List Bool} {d : α → NData} {e : α → ℕ}
    (hd : ComputableInPolyTime d input encND) (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun a => pT (d a) (e a)) input encNat :=
  pT_poly.comp (f := fun p : NData × ℕ => pT p.1 p.2) (g := fun a => (d a, e a)) (hd.prod he)
attribute [local irreducible] nV nE nP eT eH eA pS pT
theorem shapeE_poly : ComputableInPolyTime (fun p : NData × ℕ => decide (eT p.1 p.2 < nV p.1) && decide (eH p.1 p.2 < nV p.1))
    (encPair encND encUnary) encBool := by
  fun_prop
theorem nshape_poly : ComputableInPolyTime nshape encND encBool := by
  unfold nshape; fun_prop
end P1
namespace P1
open NetworkEquilibriumCLS.LinearNash.DagCheck
open LinearChoresCLS.Codec
open Turing.MultiTapeTM
open Encoding (encRat)
@[fun_prop] theorem eqNU_p {α : Type} {input : α ↪ List Bool} {l r : α → ℕ}
    (hl : ComputableInPolyTime l input encNat) (hr : ComputableInPolyTime r input encUnary) :
    ComputableInPolyTime (fun a => decide (l a = r a)) input encBool := by
  have hr' : ComputableInPolyTime r input encNat :=
    (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.unary_to_binary).comp hr
  have h : (fun a => decide (l a = r a)) = fun a => decide (l a ≤ r a) && decide (r a ≤ l a) := by
    funext a; rw [← Bool.decide_and]; rw [decide_eq_decide]; omega
  rw [h]
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.binary_le' hl hr') (ComputableInPolyTime.binary_le' hr' hl)
@[fun_prop] theorem beqNN_p {α : Type} {input : α ↪ List Bool} {l r : α → ℕ}
    (hl : ComputableInPolyTime l input encNat) (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun a => (l a == r a)) input encBool := by
  have h : (fun a => (l a == r a)) = fun a => decide (l a ≤ r a) && decide (r a ≤ l a) := by
    funext a; rw [← Bool.decide_and, beq_eq_decide]; rw [decide_eq_decide]; omega
  rw [h]
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.binary_le' hl hr) (ComputableInPolyTime.binary_le' hr hl)
@[fun_prop] theorem getDbin_p {α : Type} {input : α ↪ List Bool} {l : α → List ℕ} {i : α → ℕ} (d : ℕ)
    (hl : ComputableInPolyTime l input (encList encNat)) (hi : ComputableInPolyTime i input encNat) :
    ComputableInPolyTime (fun a => (l a).getD (i a) d) input encNat :=
  .of_tidy (ComputableTidilyInPolyTime.listGetD_binary d hl.tidy hi.tidy)
theorem mem_len {A : Type} (enc : A ↪ List Bool) (l : List A) (v : A) (hv : v ∈ l) :
    (enc v).length ≤ (encList enc l).length := by
  have h := length_encList_sublist enc (List.singleton_sublist.2 hv)
  simp only [encList_cons, encList_nil, List.append_nil, length_frame] at h
  omega
theorem max_poly : ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2) (encPair encNat encNat) encNat := by
  have h : (fun p : ℕ × ℕ => max p.1 p.2) = fun p => if p.1 ≤ p.2 then p.2 else p.1 := by
    funext p; split_ifs with h <;> simp [h, max_def]
  rw [h]; fun_prop
theorem min_poly : ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 p.2) (encPair encNat encNat) encNat := by
  have h : (fun p : ℕ × ℕ => min p.1 p.2) = fun p => if p.1 ≤ p.2 then p.1 else p.2 := by
    funext p; split_ifs with h <;> simp [h, min_def]
  rw [h]; fun_prop
theorem foldMax_poly : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.foldl max p.2)
    (encPair (encList encNat) encNat) encNat := by
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth (list := fun p : List ℕ × ℕ => p.1)
    (init := fun p => p.2) (step := fun _ s v => max s v)
    (growth := fun p => (encPair (encList encNat) encNat p).length) (by fun_prop)
    ⟨by fun_prop, max_poly.comp (f := fun p : ℕ × ℕ => max p.1 p.2) (g := fun q : ((List ℕ × ℕ) × ℕ) × ℕ => (q.1.2, q.2)) (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)), inferInstance, inferInstance⟩
    ⟨PolyBounded.self, ?_⟩
  intro p s v hv
  rcases max_choice s v with h | h <;> rw [h]
  · omega
  · have := mem_len encNat p.1 v hv
    simp only [length_encPair] at *; omega
theorem foldMin_poly : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.foldl min p.2)
    (encPair (encList encNat) encNat) encNat := by
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth (list := fun p : List ℕ × ℕ => p.1)
    (init := fun p => p.2) (step := fun _ s v => min s v)
    (growth := fun p => (encPair (encList encNat) encNat p).length) (by fun_prop)
    ⟨by fun_prop, min_poly.comp (f := fun p : ℕ × ℕ => min p.1 p.2) (g := fun q : ((List ℕ × ℕ) × ℕ) × ℕ => (q.1.2, q.2)) (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)), inferInstance, inferInstance⟩
    ⟨PolyBounded.self, ?_⟩
  intro p s v hv
  rcases min_choice s v with h | h <;> rw [h]
  · omega
  · have := mem_len encNat p.1 v hv
    simp only [length_encPair] at *; omega
@[fun_prop] theorem foldMax_p {α : Type} {input : α ↪ List Bool} {l : α → List ℕ} {i : α → ℕ}
    (hl : ComputableInPolyTime l input (encList encNat)) (hi : ComputableInPolyTime i input encNat) :
    ComputableInPolyTime (fun a => (l a).foldl max (i a)) input encNat :=
  foldMax_poly.comp (f := fun p : List ℕ × ℕ => p.1.foldl max p.2) (g := fun a => (l a, i a)) (hl.prod hi)
@[fun_prop] theorem foldMin_p {α : Type} {input : α ↪ List Bool} {l : α → List ℕ} {i : α → ℕ}
    (hl : ComputableInPolyTime l input (encList encNat)) (hi : ComputableInPolyTime i input encNat) :
    ComputableInPolyTime (fun a => (l a).foldl min (i a)) input encNat :=
  foldMin_poly.comp (f := fun p : List ℕ × ℕ => p.1.foldl min p.2) (g := fun a => (l a, i a)) (hl.prod hi)
attribute [local irreducible] nV nE nP eT eH eA pS pT
theorem rankStep_poly : ComputableInPolyTime (fun p : NData × List ℕ => rankStep p.1 p.2)
    (encPair encND (encList encNat)) (encList encNat) := by
  unfold rankStep; fun_prop
theorem encNat_len_le (n : ℕ) : (encNat n).length ≤ n := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_two_pow_self
theorem foldl_max_le (l : List ℕ) (init B : ℕ) (h0 : init ≤ B) (h : ∀ x ∈ l, x ≤ B) :
    l.foldl max init ≤ B := by
  induction l generalizing init with
  | nil => simpa
  | cons a l ih =>
    simp only [List.foldl_cons]
    exact ih _ (max_le h0 (h a (by simp))) (fun x hx => h x (by simp [hx]))
theorem getD_le (r : List ℕ) (j B : ℕ) (h : ∀ a ∈ r, a ≤ B) : r.getD j 0 ≤ B := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : r[j]? with
  | none => simp
  | some v => simpa using h v (List.mem_of_getElem? hj)
theorem rankStep_inv (d : NData) (r : List ℕ) (i : ℕ) (h : ∀ a ∈ r, a ≤ i) :
    (rankStep d r).length = nV d ∧ ∀ a ∈ rankStep d r, a ≤ i + 1 := by
  refine ⟨by simp [rankStep], ?_⟩
  intro a ha
  simp only [rankStep, List.mem_map, List.mem_range] at ha
  obtain ⟨v, -, rfl⟩ := ha
  apply foldl_max_le
  · exact (getD_le r v i h).trans (Nat.le_succ _)
  · intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨e, -, rfl⟩ := hx
    split_ifs
    · exact Nat.succ_le_succ (getD_le r _ i h)
    · exact Nat.zero_le _
theorem encList_bound (st : List ℕ) (n B : ℕ) (hl : st.length = n) (h : ∀ a ∈ st, a ≤ B) :
    (encList encNat st).length ≤ n * (2 * B + 1) := by
  have := length_encList_le encNat st (b := B) (fun a ha => (encNat_len_le a).trans (h a ha))
  rw [hl] at this; exact this
theorem ranks_poly : ComputableInPolyTime ranks encND (encList encNat) := by
  have hcount : ComputableTidilyInPolyTime (fun d => nV d * nV d) encND encUnary :=
    (by fun_prop : ComputableInPolyTime (fun d => nV d * nV d) encND encUnary).tidy
  have hsz : ComputableTidilyInPolyTime (fun d => nV d * (2 * (nV d * nV d) + 1)) encND encUnary :=
    (by fun_prop : ComputableInPolyTime (fun d => nV d * (2 * (nV d * nV d) + 1)) encND encUnary).tidy
  have hinit : ComputableTidilyInPolyTime (fun d => List.replicate (nV d) 0) encND (encList encNat) :=
    (by fun_prop : ComputableInPolyTime (fun d => List.replicate (nV d) 0) encND (encList encNat)).tidy
  have hstep := rankStep_poly.tidy
  have := (ComputableTidilyInPolyTime.iterateWith_spec (par := fun d : NData => d)
    (count := fun d => nV d * nV d) (init := fun d => List.replicate (nV d) 0)
    (step := fun d r => rankStep d r) ComputableTidilyInPolyTime.id' hcount hinit hstep
    (fun d i st => st.length = nV d ∧ ∀ a ∈ st, a ≤ i)
    (fun d => ⟨by simp, fun a ha => by simp [List.mem_replicate] at ha; omega⟩)
    (fun d i st _ h => rankStep_inv d st i h.2) hsz.polyBounded
    (fun d i st hi h => encList_bound st (nV d) (nV d * nV d) h.1 (fun a ha => (h.2 a ha).trans hi))).1
  have he : ranks = fun x => (fun r => rankStep x r)^[nV x * nV x] (List.replicate (nV x) 0) := by
    funext x; rfl
  rw [he]; exact .of_tidy this
end P1
namespace P1
open NetworkEquilibriumCLS.LinearNash.DagCheck
open LinearChoresCLS.Codec
open Turing.MultiTapeTM
open Encoding (encRat)
attribute [local irreducible] nV nE nP eT eH eA pS pT
@[fun_prop] theorem eqUN_p {α : Type} {input : α ↪ List Bool} {l r : α → ℕ}
    (hl : ComputableInPolyTime l input encUnary) (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun a => decide (l a = r a)) input encBool := by
  have h : (fun a => decide (l a = r a)) = fun a => decide (r a = l a) := by
    funext a; rw [decide_eq_decide]; omega
  rw [h]; exact eqNU_p hr hl
def bfL (d : NData) (wl : List ℕ) (s M : ℕ) : List ℕ := bf d (fun e => wl.getD e 0) s M
abbrev encBF : NData × List ℕ × ℕ × ℕ ↪ List Bool := encPair encND (encPair (encList encNat) (encPair encNat encNat))
theorem bfStepL_poly : ComputableInPolyTime (fun p : (NData × List ℕ) × List ℕ => bfStep p.1.1 (fun e => p.1.2.getD e 0) p.2)
    (encPair (encPair encND (encList encNat)) (encList encNat)) (encList encNat) := by
  unfold bfStep; fun_prop
theorem foldl_min_le (l : List ℕ) (init : ℕ) : l.foldl min init ≤ init := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons]; exact (ih _).trans (min_le_left _ _)
theorem bfStep_inv (d : NData) (w : ℕ → ℕ) (r : List ℕ) (M : ℕ) (h : ∀ a ∈ r, a ≤ M) :
    (bfStep d w r).length = nV d ∧ ∀ a ∈ bfStep d w r, a ≤ M := by
  refine ⟨by simp [bfStep], ?_⟩
  intro a ha
  simp only [bfStep, List.mem_map, List.mem_range] at ha
  obtain ⟨v, -, rfl⟩ := ha
  exact (foldl_min_le _ _).trans (getD_le r v M h)
theorem encNat_mono {a b : ℕ} (h : a ≤ b) : (encNat a).length ≤ (encNat b).length := by
  have := Nat.size_le_size h
  simpa [encNat_apply, Nat.size_eq_bits_len] using this
theorem bfL_poly : ComputableInPolyTime (fun p : NData × List ℕ × ℕ × ℕ => bfL p.1 p.2.1 p.2.2.1 p.2.2.2)
    encBF (encList encNat) := by
  have hinit : ComputableTidilyInPolyTime
      (fun p : NData × List ℕ × ℕ × ℕ => (List.range (nV p.1)).map fun v => if v = p.2.2.1 then 0 else p.2.2.2)
      encBF (encList encNat) := (by fun_prop : ComputableInPolyTime
      (fun p : NData × List ℕ × ℕ × ℕ => (List.range (nV p.1)).map fun v => if v = p.2.2.1 then 0 else p.2.2.2)
      encBF (encList encNat)).tidy
  have hcount : ComputableTidilyInPolyTime (fun p : NData × List ℕ × ℕ × ℕ => nV p.1) encBF encUnary :=
    (by fun_prop : ComputableInPolyTime (fun p : NData × List ℕ × ℕ × ℕ => nV p.1) encBF encUnary).tidy
  have hpar : ComputableTidilyInPolyTime (fun p : NData × List ℕ × ℕ × ℕ => (p.1, p.2.1)) encBF
      (encPair encND (encList encNat)) :=
    (by fun_prop : ComputableInPolyTime (fun p : NData × List ℕ × ℕ × ℕ => (p.1, p.2.1)) encBF
      (encPair encND (encList encNat))).tidy
  have := (ComputableTidilyInPolyTime.iterateWith_spec (par := fun p : NData × List ℕ × ℕ × ℕ => (p.1, p.2.1))
    (count := fun p => nV p.1)
    (init := fun p => (List.range (nV p.1)).map fun v => if v = p.2.2.1 then 0 else p.2.2.2)
    (step := fun q r => bfStep q.1 (fun e => q.2.getD e 0) r) hpar hcount hinit bfStepL_poly.tidy
    (fun p _ st => st.length = nV p.1 ∧ ∀ a ∈ st, a ≤ p.2.2.2)
    (fun p => ⟨by simp, fun a ha => by
      simp only [List.mem_map, List.mem_range] at ha
      obtain ⟨v, -, rfl⟩ := ha; split_ifs <;> omega⟩)
    (fun p i st _ h => bfStep_inv p.1 _ st p.2.2.2 h.2)
    (size := fun p => (encBF p).length * (2 * (encBF p).length + 1))
    (PolyBounded.self.mul ((PolyBounded.const 2).mul PolyBounded.self |>.add (PolyBounded.const 1)))
    (fun p i st hi h => ?_)).1
  · have he : (fun p : NData × List ℕ × ℕ × ℕ => bfL p.1 p.2.1 p.2.2.1 p.2.2.2) =
        fun p => (fun r => bfStep (p.1, p.2.1).1 (fun e => (p.1, p.2.1).2.getD e 0) r)^[nV p.1]
          ((List.range (nV p.1)).map fun v => if v = p.2.2.1 then 0 else p.2.2.2) := by
      funext p; rfl
    rw [he]; exact .of_tidy this
  · have h1 := length_encList_le encNat st (b := (encNat p.2.2.2).length) (fun a ha => encNat_mono (h.2 a ha))
    have hV : nV p.1 ≤ (encBF p).length := by
      have : (encUnary (nV p.1)).length ≤ (encBF p).length := by
        simp only [encBF, encND, length_encPair, nV]; omega
      simpa [encUnary_apply] using this
    have hM : (encNat p.2.2.2).length ≤ (encBF p).length := by
      simp only [encBF, length_encPair]; omega
    rw [h.1] at h1
    exact h1.trans (Nat.mul_le_mul hV (by omega))
@[fun_prop] theorem eqNN_p {α : Type} {input : α ↪ List Bool} {l r : α → ℕ}
    (hl : ComputableInPolyTime l input encNat) (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun a => decide (l a = r a)) input encBool := by
  have h : (fun a => decide (l a = r a)) = fun a => (l a == r a) := by
    funext a; rw [beq_eq_decide]
  rw [h]; exact beqNN_p hl hr
@[fun_prop] theorem ranks_p {α : Type} {input : α ↪ List Bool} {d : α → NData}
    (hd : ComputableInPolyTime d input encND) : ComputableInPolyTime (fun a => ranks (d a)) input (encList encNat) :=
  ranks_poly.comp hd
@[fun_prop] theorem bfL_p {α : Type} {input : α ↪ List Bool} {d : α → NData} {wl : α → List ℕ} {s M : α → ℕ}
    (hd : ComputableInPolyTime d input encND) (hw : ComputableInPolyTime wl input (encList encNat))
    (hs : ComputableInPolyTime s input encNat) (hM : ComputableInPolyTime M input encNat) :
    ComputableInPolyTime (fun a => bfL (d a) (wl a) (s a) (M a)) input (encList encNat) :=
  bfL_poly.comp (f := fun p : NData × List ℕ × ℕ × ℕ => bfL p.1 p.2.1 p.2.2.1 p.2.2.2)
    (g := fun a => (d a, wl a, s a, M a)) (hd.prod (hw.prod (hs.prod hM)))
attribute [local irreducible] ranks bfL
theorem alphaOK_poly : ComputableInPolyTime alphaOK encND encBool := by
  unfold alphaOK; fun_prop
theorem simpleOK_poly : ComputableInPolyTime simpleOK encND encBool := by
  unfold simpleOK; fun_prop
theorem dagOK_poly : ComputableInPolyTime dagOK encND encBool := by
  unfold dagOK; fun_prop
theorem reachOK_eq (d : NData) : reachOK d =
    (List.range (nP d)).all fun i => decide ((bfL d [] (pS d i) 1).getD (pT d i) 1 = 0) := by
  unfold reachOK bfL
  have : (fun e : ℕ => ([] : List ℕ).getD e 0) = fun _ => 0 := by funext e; simp
  rw [this]
theorem reachOK_poly : ComputableInPolyTime reachOK encND encBool := by
  have h : reachOK = fun d => (List.range (nP d)).all fun i => decide ((bfL d [] (pS d i) 1).getD (pT d i) 1 = 0) := by
    funext d; exact reachOK_eq d
  rw [h]; fun_prop
theorem netOK_poly : ComputableInPolyTime netOK encND encBool := by
  have h1 := alphaOK_poly; have h2 := simpleOK_poly; have h3 := dagOK_poly; have h4 := reachOK_poly
  unfold netOK; fun_prop
theorem NTnetOK_poly : ComputableInPolyTime NTnetOK encND encBool := by
  have h1 := alphaOK_poly; have h4 := reachOK_poly
  unfold NTnetOK; fun_prop
theorem bfStep_congr (d : NData) (w w' : ℕ → ℕ) (h : ∀ e < nE d, w e = w' e) (r : List ℕ) :
    bfStep d w r = bfStep d w' r := by
  unfold bfStep
  congr 1; funext v; congr 1
  apply List.map_congr_left
  intro e he
  rw [List.mem_range] at he
  rw [h e he]
theorem bf_eq_bfL (d : NData) (w : ℕ → ℕ) (s M : ℕ) :
    bf d w s M = bfL d ((List.range (nE d)).map w) s M := by
  unfold bfL bf
  have : bfStep d w = bfStep d (fun e => ((List.range (nE d)).map w).getD e 0) := by
    funext r; apply bfStep_congr; intro e he; simp [he]
  rw [this]
end P1
namespace DagCheckP2
open LinearChoresCLS.Codec
open Turing.MultiTapeTM
open Encoding (encRat)
open NetworkEquilibriumCLS.LinearNash.DagCheck (natsOf entryVal entryRest entriesOf aparse aprint entryEnc AData)
theorem natsOf_poly : ComputableTidilyInPolyTime natsOf encBits (encPair (encList encNat) encBits) :=
  listOf_poly natVal natRest natVal_poly natRest_poly natRest_le
theorem natsOf_le (w : List Bool) : (natsOf w).2.length ≤ w.length :=
  (parseN_rest_le _ _ natRest_le _ _).trans (natRest_le _)
theorem entryVal_poly : ComputableTidilyInPolyTime entryVal encBits (encPair (encList encNat) encRat) :=
  natsOf_poly.fst'.prod (ratVal_poly.tidy.comp natsOf_poly.snd')
theorem entryRest_poly : ComputableTidilyInPolyTime entryRest encBits encBits :=
  ratRest_poly.comp natsOf_poly.snd'
theorem entryRest_le (w : List Bool) : (entryRest w).length ≤ w.length :=
  (ratRest_le _).trans (natsOf_le w)
theorem entriesOf_poly : ComputableTidilyInPolyTime entriesOf encBits
    (encPair (encList (encPair (encList encNat) encRat)) encBits) :=
  listOf_poly entryVal entryRest entryVal_poly entryRest_poly entryRest_le
theorem entriesOf_le (w : List Bool) : (entriesOf w).2.length ≤ w.length :=
  (parseN_rest_le _ _ entryRest_le _ _).trans (natRest_le _)
abbrev encAD : AData ↪ List Bool := encList (encList (encPair (encList encNat) encRat))
theorem aparse_poly : ComputableTidilyInPolyTime aparse encBits encAD :=
  (listOf_poly (fun w => (entriesOf w).1) (fun w => (entriesOf w).2) entriesOf_poly.fst'
    entriesOf_poly.snd' entriesOf_le).fst'
theorem lnNatList_poly :
    ComputableTidilyInPolyTime
      (fun l : List ℕ => NetworkEquilibriumCLS.LinearNash.encList
        NetworkEquilibriumCLS.LinearNash.encNat l) (encList encNat) encBits := by
  unfold NetworkEquilibriumCLS.LinearNash.encList
  exact ComputableTidilyInPolyTime.bitsAppend
    (lnNat_poly.comp (ComputableTidilyInPolyTime.unary_to_binary.comp
      (ComputableTidilyInPolyTime.length_list encNat)))
    (ComputableTidilyInPolyTime.flatMapToBitsWithInput ComputableTidilyInPolyTime.id'
      (lnNat_poly.comp (ComputableTidilyInPolyTime.snd _ _)))
theorem entryEnc_poly : ComputableTidilyInPolyTime entryEnc (encPair (encList encNat) encRat) encBits := by
  unfold entryEnc
  exact ComputableTidilyInPolyTime.bitsAppend (lnNatList_poly.comp (ComputableTidilyInPolyTime.fst _ _))
    (lnRat_poly.comp (ComputableTidilyInPolyTime.snd _ _))
theorem entryList_poly :
    ComputableTidilyInPolyTime
      (fun l : List (List ℕ × ℚ) => NetworkEquilibriumCLS.LinearNash.encList entryEnc l)
      (encList (encPair (encList encNat) encRat)) encBits := by
  unfold NetworkEquilibriumCLS.LinearNash.encList
  exact ComputableTidilyInPolyTime.bitsAppend
    (lnNat_poly.comp (ComputableTidilyInPolyTime.unary_to_binary.comp
      (ComputableTidilyInPolyTime.length_list _)))
    (ComputableTidilyInPolyTime.flatMapToBitsWithInput ComputableTidilyInPolyTime.id'
      (entryEnc_poly.comp (ComputableTidilyInPolyTime.snd _ _)))
theorem aprint_poly : ComputableTidilyInPolyTime aprint encAD encBits := by
  unfold aprint NetworkEquilibriumCLS.LinearNash.encList
  exact ComputableTidilyInPolyTime.bitsAppend
    (lnNat_poly.comp (ComputableTidilyInPolyTime.unary_to_binary.comp
      (ComputableTidilyInPolyTime.length_list _)))
    (ComputableTidilyInPolyTime.flatMapToBitsWithInput ComputableTidilyInPolyTime.id'
      (entryList_poly.comp (ComputableTidilyInPolyTime.snd _ _)))
end DagCheckP2
namespace DagCheckP2
open NetworkEquilibriumCLS.LinearNash.DagCheck
open LinearChoresCLS.Codec
open Turing.MultiTapeTM
open Encoding (encRat)
@[fun_prop] theorem getDb_p {α A : Type} {input : α ↪ List Bool} {encA : A ↪ List Bool}
    {l : α → List A} {i : α → ℕ} (dflt : A)
    (hl : ComputableInPolyTime l input (encList encA)) (hi : ComputableInPolyTime i input encNat) :
    ComputableInPolyTime (fun a => (l a).getD (i a) dflt) input encA :=
  ComputableInPolyTime.listGetD_binary dflt hl hi
@[fun_prop] theorem eTb_p {α : Type} {input : α ↪ List Bool} {d : α → NData} {e : α → ℕ}
    (hd : ComputableInPolyTime d input P1.encND) (he : ComputableInPolyTime e input encNat) :
    ComputableInPolyTime (fun a => eT (d a) (e a)) input encNat := by
  unfold eT; fun_prop
@[fun_prop] theorem eHb_p {α : Type} {input : α ↪ List Bool} {d : α → NData} {e : α → ℕ}
    (hd : ComputableInPolyTime d input P1.encND) (he : ComputableInPolyTime e input encNat) :
    ComputableInPolyTime (fun a => eH (d a) (e a)) input encNat := by
  unfold eH; fun_prop
@[fun_prop] theorem eAb_p {α : Type} {input : α ↪ List Bool} {d : α → NData} {e : α → ℕ}
    (hd : ComputableInPolyTime d input P1.encND) (he : ComputableInPolyTime e input encNat) :
    ComputableInPolyTime (fun a => eA (d a) (e a)) input encRat := by
  unfold eA; fun_prop
@[fun_prop] theorem nodupB_p {α : Type} {input : α ↪ List Bool} {l : α → List ℕ}
    (hl : ComputableInPolyTime l input (encList encNat)) :
    ComputableInPolyTime (fun a => nodupB (l a)) input encBool := by
  unfold nodupB; fun_prop
theorem getLast_cons_dec (x : ℕ) (l : List ℕ) (v : ℕ) :
    decide ((x :: l).getLast? = some v) = decide ((x :: l).getD l.length 0 = v) := by
  congr 1; apply propext
  rw [List.getLast?_eq_getElem?]
  simp [List.getD_eq_getElem?_getD]
theorem pathOK_eq (d : NData) (i : ℕ) (es : List ℕ) : pathOK d i es =
    (es.all (fun e => decide (e < nE d)) &&
    (List.range es.length).all (fun j =>
      decide (eT d (es.getD j 0) = (pS d i :: es.map (eH d)).getD j 0)) &&
    nodupB (pS d i :: es.map (eH d)) &&
    decide ((pS d i :: es.map (eH d)).getD es.length 0 = pT d i)) := by
  unfold pathOK; rw [getLast_cons_dec, List.length_map]
attribute [local irreducible] nV nE nP eT eH eA pS pT nodupB
@[fun_prop] theorem pathOK_p {α : Type} {input : α ↪ List Bool} {d : α → NData} {i : α → ℕ}
    {es : α → List ℕ}
    (hd : ComputableInPolyTime d input P1.encND) (hi : ComputableInPolyTime i input encUnary)
    (hes : ComputableInPolyTime es input (encList encNat)) :
    ComputableInPolyTime (fun a => pathOK (d a) (i a) (es a)) input encBool := by
  simp only [pathOK_eq]
  fun_prop
theorem natProd_eq {β : Type} (l : List β) (f : β → ℕ) :
    (l.map f).prod = ((l.map fun x => (f x : ℤ)).prod).toNat := by
  rw [show (fun x => (f x : ℤ)) = (fun n : ℕ => (n : ℤ)) ∘ f from rfl, ← List.map_map,
    ← Nat.cast_list_prod, Int.toNat_natCast]
theorem dP_eq (a : AData) : dP a = ((a.flatten.map fun en => (en.2.den : ℤ)).prod).toNat := by
  unfold dP; exact natProd_eq _ _
theorem dA_eq (d : NData) : dA d = (((List.range (nE d)).map fun e => ((eA d e).den : ℤ)).prod).toNat := by
  unfold dA; exact natProd_eq _ _
@[fun_prop] theorem dP_p {α : Type} {input : α ↪ List Bool} {a : α → AData}
    (ha : ComputableInPolyTime a input encAD) :
    ComputableInPolyTime (fun x => dP (a x)) input encNat := by
  simp only [dP_eq]
  fun_prop
@[fun_prop] theorem dA_p {α : Type} {input : α ↪ List Bool} {d : α → NData}
    (hd : ComputableInPolyTime d input P1.encND) :
    ComputableInPolyTime (fun x => dA (d x)) input encNat := by
  simp only [dA_eq]
  fun_prop
@[fun_prop] theorem scaleN_p {α : Type} {input : α ↪ List Bool} {q : α → ℚ} {D : α → ℕ}
    (hq : ComputableInPolyTime q input encRat) (hD : ComputableInPolyTime D input encNat) :
    ComputableInPolyTime (fun x => scaleN (q x) (D x)) input encNat := by
  unfold scaleN
  fun_prop
attribute [local irreducible] dP dA scaleN
@[fun_prop] theorem entries_p {α : Type} {input : α ↪ List Bool} {a : α → AData} {i : α → ℕ}
    (ha : ComputableInPolyTime a input encAD) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun x => entries (a x) (i x)) input (encList (encPair (encList encNat) encRat)) := by
  unfold entries; fun_prop
attribute [local irreducible] entries
@[fun_prop] theorem useN_p {α : Type} {input : α ↪ List Bool} {a : α → AData} {j e : α → ℕ}
    (ha : ComputableInPolyTime a input encAD) (hj : ComputableInPolyTime j input encUnary)
    (he : ComputableInPolyTime e input encNat) :
    ComputableInPolyTime (fun x => useN (a x) (j x) (e x)) input encNat := by
  unfold useN; fun_prop
attribute [local irreducible] useN
@[fun_prop] theorem wN_p {α : Type} {input : α ↪ List Bool} {d : α → NData} {a : α → AData}
    {i e : α → ℕ}
    (hd : ComputableInPolyTime d input P1.encND) (ha : ComputableInPolyTime a input encAD)
    (hi : ComputableInPolyTime i input encUnary) (he : ComputableInPolyTime e input encNat) :
    ComputableInPolyTime (fun x => wN (d x) (a x) (i x) (e x)) input encNat := by
  unfold wN; fun_prop
attribute [local irreducible] wN
@[fun_prop] theorem costN_p {α : Type} {input : α ↪ List Bool} {d : α → NData} {a : α → AData}
    {i : α → ℕ} {es : α → List ℕ}
    (hd : ComputableInPolyTime d input P1.encND) (ha : ComputableInPolyTime a input encAD)
    (hi : ComputableInPolyTime i input encUnary) (hes : ComputableInPolyTime es input (encList encNat)) :
    ComputableInPolyTime (fun x => costN (d x) (a x) (i x) (es x)) input encNat := by
  unfold costN; fun_prop
attribute [local irreducible] costN
@[fun_prop] theorem expN_p {α : Type} {input : α ↪ List Bool} {d : α → NData} {a : α → AData}
    {i : α → ℕ}
    (hd : ComputableInPolyTime d input P1.encND) (ha : ComputableInPolyTime a input encAD)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun x => expN (d x) (a x) (i x)) input encNat := by
  unfold expN; fun_prop
end DagCheckP2
namespace DagCheckP2
open NetworkEquilibriumCLS.LinearNash.DagCheck
open LinearChoresCLS.Codec
open Turing.MultiTapeTM
open Encoding (encRat)
theorem bfStep_congr (d : NData) (w w' : ℕ → ℕ) (h : ∀ e < nE d, w e = w' e) :
    bfStep d w = bfStep d w' := by
  funext dist; unfold bfStep
  congr 1; funext v
  congr 1
  refine List.map_congr_left fun e he => ?_
  rw [h e (List.mem_range.1 he)]
theorem bestN_eq (d : NData) (a : AData) (i : ℕ) : bestN d a i =
    (P1.bfL d ((List.range (nE d)).map (wN d a i)) (pS d i)
      (1 + ((List.range (nE d)).map (wN d a i)).sum)).getD (pT d i) 0 := by
  unfold bestN P1.bfL bf
  rw [bfStep_congr d (wN d a i) (fun e => ((List.range (nE d)).map (wN d a i)).getD e 0)
    (fun e he => by simp [List.getD_eq_getElem?_getD, he])]
attribute [local irreducible] nV nE nP eT eH eA pS pT nodupB dP dA scaleN entries useN wN costN expN P1.bfL
@[fun_prop] theorem bestN_p {α : Type} {input : α ↪ List Bool} {d : α → NData} {a : α → AData}
    {i : α → ℕ}
    (hd : ComputableInPolyTime d input P1.encND) (ha : ComputableInPolyTime a input encAD)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun x => bestN (d x) (a x) (i x)) input encNat := by
  simp only [bestN_eq]
  fun_prop
attribute [local irreducible] bestN pathOK
theorem ansOK_poly : ComputableInPolyTime (fun q : NData × AData => ansOK q.1 q.2)
    (encPair P1.encND encAD) encBool := by
  unfold ansOK; fun_prop
end DagCheckP2
namespace P1asm
open NetworkEquilibriumCLS.LinearNash.DagCheck
open LinearChoresCLS.Codec
open Turing.MultiTapeTM
open Encoding (encRat)
open P1 DagCheckP2
@[fun_prop] theorem nparse_p {α : Type} {input : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f input encBits) :
    ComputableInPolyTime (fun a => nparse (f a)) input encND := nparse_poly.comp hf
@[fun_prop] theorem aparse_p {α : Type} {input : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f input encBits) :
    ComputableInPolyTime (fun a => aparse (f a)) input encAD := (ComputableInPolyTime.of_tidy aparse_poly).comp hf
@[fun_prop] theorem nprint_p {α : Type} {input : α ↪ List Bool} {f : α → NData}
    (hf : ComputableInPolyTime f input encND) :
    ComputableInPolyTime (fun a => nprint (f a)) input encBits := nprint_poly.comp hf
@[fun_prop] theorem aprint_p {α : Type} {input : α ↪ List Bool} {f : α → AData}
    (hf : ComputableInPolyTime f input encAD) :
    ComputableInPolyTime (fun a => aprint (f a)) input encBits := (ComputableInPolyTime.of_tidy aprint_poly).comp hf
@[fun_prop] theorem nshape_p {α : Type} {input : α ↪ List Bool} {f : α → NData}
    (hf : ComputableInPolyTime f input encND) :
    ComputableInPolyTime (fun a => nshape (f a)) input encBool := nshape_poly.comp hf
@[fun_prop] theorem netOK_p {α : Type} {input : α ↪ List Bool} {f : α → NData}
    (hf : ComputableInPolyTime f input encND) :
    ComputableInPolyTime (fun a => netOK (f a)) input encBool := netOK_poly.comp hf
@[fun_prop] theorem ansOK_p {α : Type} {input : α ↪ List Bool} {f : α → NData} {g : α → AData}
    (hf : ComputableInPolyTime f input encND) (hg : ComputableInPolyTime g input encAD) :
    ComputableInPolyTime (fun a => ansOK (f a) (g a)) input encBool :=
  ansOK_poly.comp (f := fun q : NData × AData => ansOK q.1 q.2) (g := fun a => (f a, g a)) (hf.prod hg)
@[fun_prop] theorem NTnetOK_p {α : Type} {input : α ↪ List Bool} {f : α → NData}
    (hf : ComputableInPolyTime f input encND) :
    ComputableInPolyTime (fun a => NTnetOK (f a)) input encBool := NTnetOK_poly.comp hf
attribute [local irreducible] nparse nprint aparse aprint nshape netOK ansOK nP NTnetOK
theorem NT_netCheck_poly (k : ℕ) :
    ComputableInPolyTime (fun p : List Bool × List Bool => NTnetCheck k p.1 p.2)
      (encPair encBits encBits) encBool := by
  unfold NTnetCheck; fun_prop
end P1asm

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.DagCheck in
theorem NT_checkLang (k : ℕ) : CookPvsNP.checkLang (fun x y => (bounded networkSearch k).valid x ∧
    (bounded networkSearch k).answer x y) ∈ CookPvsNP.P (Option (Bool ⊕ Bool)) :=
  NetworkEquilibriumCLS.checkLang_mem_P_of_clib _ (fun p => NTnetCheck k p.1 p.2) (P1asm.NT_netCheck_poly k)
    (fun x y => NT_netCheck_spec k x y)


section NTtot
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.DagCheck
open Finset

theorem NTt_isPath_nodup (G : Network) (i : Fin G.players) (es : List (Fin G.edges))
    (h : IsPath G i es) : es.Nodup := by
  obtain ⟨vs, hnd, hlen, hhd, -, hj⟩ := h
  have hvs : vs = G.source i :: es.map G.head := by
    apply List.ext_getElem?
    intro n
    cases n with
    | zero => rw [List.head?_eq_getElem?] at hhd; simp [hhd]
    | succ n =>
      by_cases hn : n < es.length
      · rw [(hj ⟨n, hn⟩).2]; simp [hn]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  rw [hvs] at hnd
  exact (List.nodup_cons.1 hnd).2.of_map _

/-- The (simple) paths of player `i`. -/
abbrev NTPaths (G : Network) (i : Fin G.players) := {es : List (Fin G.edges) // IsPath G i es}

instance NTPaths_finite (G : Network) (i : Fin G.players) : Finite (NTPaths G i) := by
  have hsub : {es : List (Fin G.edges) | IsPath G i es} ⊆ {l | l.length ≤ G.vertices} := by
    intro es hes
    obtain ⟨vs, hnd, hlen, -⟩ := hes
    have := hnd.length_le_card
    simp only [Fintype.card_fin] at this
    show es.length ≤ G.vertices; omega
  exact ((List.finite_length_le (Fin G.edges) G.vertices).subset hsub).to_subtype

/-- Indicator that player `j` uses edge `e` in the pure profile `p`. -/
def NTu (G : Network) (p : ∀ j, NTPaths G j) (j : Fin G.players) (e : ℕ) : ℚ :=
  if e ∈ (p j).1.map Fin.val then 1 else 0

/-- Load of edge `e` caused by the players other than `i`. -/
def NTm (G : Network) (p : ∀ j, NTPaths G j) (i : Fin G.players) (e : ℕ) : ℚ :=
  ∑ j ∈ univ.erase i, NTu G p j e

/-- Cost of path `q` for player `i` against the others' paths in `p`. -/
def NTcost (G : Network) (p : ∀ j, NTPaths G j) (i : Fin G.players) (q : List (Fin G.edges)) : ℚ :=
  (q.map fun e => eA (dataOf G) e.val * (1 + NTm G p i e.val)).sum

/-- Rosenthal's potential `Φ = ∑_e α_e L_e (L_e + 1) / 2`. -/
def NTphi (G : Network) (p : ∀ j, NTPaths G j) : ℚ :=
  ∑ e : Fin G.edges, eA (dataOf G) e.val *
    ((∑ j, NTu G p j e.val) * ((∑ j, NTu G p j e.val) + 1) / 2)

/-- Exact potential property: `Φ(p) = C_{-i}(p) + cost_i(p)`. -/
theorem NT_phi_split (G : Network) (p : ∀ j, NTPaths G j) (i : Fin G.players) :
    NTphi G p = (∑ e : Fin G.edges, eA (dataOf G) e.val *
      (NTm G p i e.val * (NTm G p i e.val + 1) / 2)) + NTcost G p i (p i).1 := by
  have hnd := NTt_isPath_nodup G i (p i).1 (p i).2
  have hcost : NTcost G p i (p i).1 = ∑ e : Fin G.edges,
      eA (dataOf G) e.val * (NTu G p i e.val * (1 + NTm G p i e.val)) := by
    unfold NTcost
    rw [← List.sum_toFinset _ hnd]
    rw [← Finset.sum_subset (Finset.subset_univ (p i).1.toFinset)]
    · apply Finset.sum_congr rfl
      intro e he
      have : e.val ∈ (p i).1.map Fin.val := List.mem_map_of_mem (List.mem_toFinset.1 he)
      simp [NTu, this]
    · intro e _ he
      have : e.val ∉ (p i).1.map Fin.val := by
        intro h; obtain ⟨f, hf, hfe⟩ := List.mem_map.1 h
        exact he (List.mem_toFinset.2 (Fin.ext hfe ▸ hf))
      simp [NTu, this]
  rw [hcost, ← Finset.sum_add_distrib]
  unfold NTphi
  apply Finset.sum_congr rfl
  intro e _
  have hL : ∑ j, NTu G p j e.val = NTu G p i e.val + NTm G p i e.val := by
    unfold NTm; exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  rw [hL]
  have hu : NTu G p i e.val = 0 ∨ NTu G p i e.val = 1 := by
    unfold NTu; split_ifs <;> simp
  rcases hu with h | h <;> rw [h] <;> ring

theorem NT_m_update (G : Network) (p : ∀ j, NTPaths G j) (i : Fin G.players) (q : NTPaths G i) :
    NTm G (Function.update p i q) i = NTm G p i := by
  funext e
  unfold NTm
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  simp [NTu, Function.update_of_ne hji]

/-- Rosenthal (1973), Theorem 1: a minimizer of the potential is a pure Nash equilibrium. -/
theorem NT_rosenthal (G : Network) (hG : NetworkValid G) :
    ∃ p : ∀ j, NTPaths G j, ∀ i (q : List (Fin G.edges)), IsPath G i q →
      NTcost G p i (p i).1 ≤ NTcost G p i q := by
  have : ∀ j, Nonempty (NTPaths G j) := fun j => by
    obtain ⟨es, hes⟩ := hG.2.2.2 j; exact ⟨⟨es, hes⟩⟩
  obtain ⟨p, hp⟩ := Finite.exists_min (NTphi G)
  refine ⟨p, fun i q hq => ?_⟩
  have h := hp (Function.update p i ⟨q, hq⟩)
  rw [NT_phi_split G p i, NT_phi_split G (Function.update p i ⟨q, hq⟩) i] at h
  unfold NTcost at h ⊢
  simp only [NT_m_update, Function.update_self] at h
  linarith

/-- The pure equilibrium as a sparse answer. -/
def NTans (G : Network) (p : ∀ j, NTPaths G j) : SparseAnswer G :=
  fun i => [((p i).1.map Fin.val, 1)]

theorem NT_ans_valid (G : Network) (hG : NetworkValid G) :
    ∃ p : ∀ j, NTPaths G j, SparseAnswerValid G (NTans G p) := by
  obtain ⟨p, hp⟩ := NT_rosenthal G hG
  refine ⟨p, ?_⟩
  have ha : ∀ i, (∀ en ∈ NTans G p i, PathListValid G i en.1 ∧ 0 ≤ en.2) ∧
      ((NTans G p i).map Prod.snd).sum = 1 := by
    intro i
    refine ⟨?_, by simp [NTans]⟩
    intro en hen
    simp only [NTans, List.mem_singleton] at hen
    subst hen
    exact ⟨⟨(p i).1, rfl, (p i).2⟩, by norm_num⟩
  refine ⟨ha, (sparse_nash_iff G (NTans G p) ha).2 ?_⟩
  intro i es hes
  have hm : ∀ e : ℕ, (∑ j ∈ Finset.univ.erase i, ((NTans G p j).map fun f => if e ∈ f.1 then f.2 else 0).sum)
      = NTm G p i e := by
    intro e; unfold NTm NTu NTans; simp
  have := hp i es hes
  unfold NTcost at this
  simp only [hm]
  simp only [NTans, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
  simpa only [List.map_map, Function.comp_def] using this

theorem NT_encNat_le (m : ℕ) : (encNat m).length ≤ 2 * m + 1 := by
  have h1 : (encNat m).length = 2 * m.bits.length + 1 := by simp [encNat]; ring
  have h2 : m.bits.length ≤ m := by
    rw [Nat.size_eq_bits_len]; exact Nat.size_le.2 Nat.lt_two_pow_self
  omega

theorem NT_encNat_pos (m : ℕ) : 1 ≤ (encNat m).length := by simp [encNat]; omega

theorem NT_encList_len {α : Type} (f : α → List Bool) (l : List α) :
    (encList f l).length = (encNat l.length).length + (l.map fun a => (f a).length).sum := by
  simp [encList, List.length_flatMap]

theorem NT_encList_ge {α : Type} (f : α → List Bool) (l : List α) (h : ∀ a, 1 ≤ (f a).length) :
    l.length ≤ (encList f l).length := by
  rw [NT_encList_len]
  have := List.length_le_sum_of_one_le (l.map fun a => (f a).length) (by
    intro x hx; obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx; exact h a)
  simp only [List.length_map] at this
  omega

theorem NT_sum_le {α : Type} (l : List α) (g : α → ℕ) (B : ℕ) (h : ∀ a ∈ l, g a ≤ B) :
    (l.map g).sum ≤ l.length * B := by
  have := List.sum_le_card_nsmul (l.map g) B (by
    intro x hx; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact h a ha)
  simpa using this

theorem NT_ans_len (G : Network) (p : ∀ j, NTPaths G j) :
    (encSparseAnswer G (NTans G p)).length ≤ 16 * ((encNetwork G).length + 1) ^ 3 := by
  set n := (encNetwork G).length
  have hE : G.edges ≤ n := by
    have := NT_encList_ge (fun e : Fin G.edges => encNat (G.tail e).val ++ encNat (G.head e).val ++
      encRat (G.alpha e)) (List.finRange G.edges) (fun e => by
        simp only [List.length_append]; have := NT_encNat_pos (G.tail e).val; omega)
    simp only [List.length_finRange] at this
    have h2 : n = _ := congrArg List.length (rfl : encNetwork G = _)
    simp only [n, encNetwork, List.length_append] at h2 ⊢
    omega
  have hP : G.players ≤ n := by
    have := NT_encList_ge (fun i : Fin G.players => encNat (G.source i).val ++ encNat (G.sink i).val)
      (List.finRange G.players) (fun i => by
        simp only [List.length_append]; have := NT_encNat_pos (G.source i).val; omega)
    simp only [List.length_finRange] at this
    simp only [n, encNetwork, List.length_append]
    omega
  have hR : (encRat (1 : ℚ)).length ≤ 7 := by
    have := NT_encNat_le 1
    simp only [encRat, encInt, List.length_append, List.length_cons, Rat.num_one, Rat.den_one,
      Int.natAbs_one]
    omega
  have hblock : ∀ i : Fin G.players,
      (encList (fun e : List ℕ × ℚ => encList encNat e.1 ++ encRat e.2) (NTans G p i)).length ≤
        10 + (n + 1) * (2 * n + 1) := by
    intro i
    have hnd := NTt_isPath_nodup G i (p i).1 (p i).2
    have hl : (p i).1.length ≤ G.edges := by
      have := hnd.length_le_card; simpa using this
    rw [NT_encList_len]
    simp only [NTans, List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, List.length_append]
    rw [NT_encList_len]
    have h1 := NT_encNat_le (0 + 1)
    have h2 := NT_encNat_le ((p i).1.map Fin.val).length
    have h3 := NT_sum_le ((p i).1.map Fin.val) (fun a => (encNat a).length) (2 * n + 1) (by
      intro a ha
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 ha
      have := NT_encNat_le e.val; have := e.isLt; omega)
    simp only [List.length_map] at h2 h3 ⊢
    have h4 : (p i).1.length * (2 * n + 1) ≤ n * (2 * n + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h5 : (n + 1) * (2 * n + 1) = n * (2 * n + 1) + (2 * n + 1) := by ring
    omega
  unfold encSparseAnswer
  rw [NT_encList_len]
  have h5 := NT_encNat_le (List.ofFn (NTans G p)).length
  have h6 := NT_sum_le (List.ofFn (NTans G p))
    (fun a => (encList (fun e : List ℕ × ℚ => encList encNat e.1 ++ encRat e.2) a).length)
    (10 + (n + 1) * (2 * n + 1)) (by
      intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
      exact hblock i)
  simp only [List.length_ofFn] at h5 h6 ⊢
  have h7 : G.players * (10 + (n + 1) * (2 * n + 1)) ≤ n * (10 + (n + 1) * (2 * n + 1)) :=
    Nat.mul_le_mul_right _ hP
  have h8 : n * (10 + (n + 1) * (2 * n + 1)) + (2 * n + 1) ≤ 16 * (n + 1) ^ 3 := by
    ring_nf; nlinarith [Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 2), Nat.zero_le n]
  omega

theorem NT_pow_bound (n k : ℕ) (hk : 16 ≤ k) : 16 * (n + 1) ^ 3 ≤ (n + 1) ^ k + k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; omega
  · have h1 : (n + 1) ^ k = (n + 1) ^ 3 * (n + 1) ^ (k - 3) := by
      rw [← pow_add]; congr 1; omega
    have h2 : 2 ^ (k - 3) ≤ (n + 1) ^ (k - 3) := Nat.pow_le_pow_left (by omega) _
    have h3 : 2 ^ 4 ≤ 2 ^ (k - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 16 ≤ (n + 1) ^ (k - 3) := by
      have : (2 : ℕ) ^ 4 = 16 := by norm_num
      omega
    rw [h1]
    nlinarith [pow_pos (Nat.succ_pos n) 3]

theorem NT_total (k : ℕ) (hk : 16 ≤ k) : TotalSearch (bounded networkSearch k) := by
  rintro x ⟨G, hG, hx⟩
  obtain ⟨p, hp⟩ := NT_ans_valid G hG
  refine ⟨encSparseAnswer G (NTans G p), ⟨G, hG, hx, NTans G p, rfl, hp⟩, ?_⟩
  rw [← hx]
  exact le_trans (NT_ans_len G p) (NT_pow_bound _ k hk)

end NTtot


open NetworkEquilibriumCLS.LinearNash in
theorem solution : ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → InTFNP (bounded networkSearch k) :=
  ⟨16, fun k hk => ⟨NT_total k hk, ⟨k, fun _ _ _ h => h.2⟩, NT_checkLang k⟩⟩
