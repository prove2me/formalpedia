-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.DagCheck.pathOK_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:54:05.733447+00:00
-- url     : https://prove2.me/submissions/fd5af073-3721-44a8-81df-e09c4a45715a

import Definitions.hex_f3.hex_71.Def_NetworkEquilibriumCLS_LinearNash_DagCheck

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.DagCheck

theorem CK_nodupB_iff (l : List ℕ) : nodupB l = true ↔ l.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  simp only [nodupB, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
    ne_eq]
  constructor
  · intro h i j hij
    rcases h i.val i.isLt j.val j.isLt with h1 | h1
    · exact Fin.ext h1
    · exfalso; apply h1
      rw [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt]; exact hij
  · intro h a ha b hb
    by_cases hab : a = b
    · left; exact hab
    · right; intro hc
      rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at hc
      exact hab (congrArg Fin.val (@h ⟨a, ha⟩ ⟨b, hb⟩ hc))

theorem CK_eT (G : Network) (e : Fin G.edges) : eT (dataOf G) e.val = (G.tail e).val := by
  simp only [eT]; rw [List.getD_eq_getElem _ _ (by simp [dataOf])]; simp [dataOf]

theorem CK_eH (G : Network) (e : Fin G.edges) : eH (dataOf G) e.val = (G.head e).val := by
  simp only [eH]; rw [List.getD_eq_getElem _ _ (by simp [dataOf])]; simp [dataOf]

theorem CK_pS (G : Network) (i : Fin G.players) : pS (dataOf G) i.val = (G.source i).val := by
  simp only [pS]; rw [List.getD_eq_getElem _ _ (by simp [dataOf])]; simp [dataOf]

theorem CK_pT (G : Network) (i : Fin G.players) : pT (dataOf G) i.val = (G.sink i).val := by
  simp only [pT]; rw [List.getD_eq_getElem _ _ (by simp [dataOf])]; simp [dataOf]

theorem CK_vlist (G : Network) (i : Fin G.players) (ps : List (Fin G.edges)) :
    pS (dataOf G) i.val :: (ps.map Fin.val).map (eH (dataOf G)) =
      (G.source i :: ps.map G.head).map Fin.val := by
  simp [CK_pS, Function.comp_def, CK_eH]

theorem CK_getElem?_val {n : ℕ} (l : List (Fin n)) (j : ℕ) (x : Fin n) :
    l[j]? = some x ↔ (l.map Fin.val)[j]? = some x.val := by
  rw [List.getElem?_map]
  cases l[j]? with
  | none => simp
  | some y => simp [Fin.ext_iff]

theorem CK_isPath_iff (G : Network) (i : Fin G.players) (ps : List (Fin G.edges)) :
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

theorem CK_pathOK_of (G : Network) (i : Fin G.players) (ps : List (Fin G.edges)) :
    pathOK (dataOf G) i.val (ps.map Fin.val) = true ↔ IsPath G i ps := by
  rw [CK_isPath_iff]
  have hnE : nE (dataOf G) = G.edges := by simp [nE, dataOf]
  simp only [pathOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range]
  rw [CK_vlist, CK_nodupB_iff, List.nodup_map_iff Fin.val_injective, List.getLast?_map, CK_pT]
  have hlast : (G.source i :: ps.map G.head).getLast?.map Fin.val = some (G.sink i).val ↔
      (G.source i :: ps.map G.head).getLast? = some (G.sink i) := by
    cases (G.source i :: ps.map G.head).getLast? with
    | none => simp
    | some y => simp [Fin.ext_iff]
  rw [hlast]
  have hall : ∀ x ∈ ps.map Fin.val, x < nE (dataOf G) := by
    intro x hx; rw [hnE]; obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx; exact e.isLt
  have htails : (∀ j < (ps.map Fin.val).length, eT (dataOf G) ((ps.map Fin.val).getD j 0) =
      ((G.source i :: ps.map G.head).map Fin.val).getD j 0) ↔
      ∀ j : Fin ps.length, (G.source i :: ps.map G.head)[j.val]? = some (G.tail ps[j.val]) := by
    constructor
    · intro h j
      have := h j.val (by simp)
      rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simp)] at this
      rw [CK_getElem?_val, List.getElem?_eq_getElem (by simp)]
      simp only [List.getElem_map] at this ⊢
      rw [CK_eT] at this
      rw [← this]
    · intro h j hj
      simp only [List.length_map] at hj
      have := h ⟨j, hj⟩
      rw [CK_getElem?_val, List.getElem?_eq_getElem (by simp; omega)] at this
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
      simp only [List.getElem_map, Option.some.injEq] at this ⊢
      rw [CK_eT, this]
  rw [htails]
  constructor
  · rintro ⟨⟨⟨-, h1⟩, h2⟩, h3⟩; exact ⟨h2, h3, h1⟩
  · rintro ⟨h2, h3, h1⟩; exact ⟨⟨⟨hall, h1⟩, h2⟩, h3⟩

theorem solution (G : Network) (i : Fin G.players) (es : List ℕ) :
    pathOK (dataOf G) i.val es = true ↔ PathListValid G i es := by
  constructor
  · intro h
    have hlt : ∀ e ∈ es, e < G.edges := by
      intro e he
      have := h; simp only [pathOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
      have := this.1.1.1 e he; simpa [nE, dataOf] using this
    refine ⟨es.pmap (fun e h => (⟨e, h⟩ : Fin G.edges)) hlt, ?_, ?_⟩
    · rw [List.map_pmap]; exact List.pmap_eq_self.2 (fun _ _ => rfl)
    · rw [← CK_pathOK_of]
      have : (es.pmap (fun e h => (⟨e, h⟩ : Fin G.edges)) hlt).map Fin.val = es := by
        rw [List.map_pmap]; exact List.pmap_eq_self.2 (fun _ _ => rfl)
      rw [this]; exact h
  · rintro ⟨ps, rfl, hp⟩
    exact (CK_pathOK_of G i ps).2 hp
