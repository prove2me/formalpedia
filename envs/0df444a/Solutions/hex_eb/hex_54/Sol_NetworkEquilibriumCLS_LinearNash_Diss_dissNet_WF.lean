-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.Diss.dissNet_WF
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:05:46.563949+00:00
-- url     : https://prove2.me/submissions/647308ea-ae5e-4722-8480-d6beae56e2e6

import Mathlib
import Definitions.hex_e1.hex_1e.Def_NetworkEquilibriumCLS_LinearNash_DissNet

namespace K345WF

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

def Good (B : Bld) : Prop :=
  ∀ j (h : j < B.gs.length), (B.gs[j]).1 < B.k + j ∧ (B.gs[j]).2 < B.k + j

def Sp (B : Bld) (r : Bld × ℕ) : Prop :=
  Good r.1 ∧ r.1.k = B.k ∧ B.k + B.gs.length ≤ r.1.k + r.1.gs.length ∧
    r.2 < r.1.k + r.1.gs.length

def Sp' (B : Bld) (r : Bld × ℕ) : Prop :=
  Sp B r ∧ B.k + B.gs.length ≤ r.2

theorem nor_sp {B : Bld} (hB : Good B) {a b : ℕ} (ha : a < B.k + B.gs.length)
    (hb : b < B.k + B.gs.length) : Sp' B (B.nor a b) := by
  refine ⟨⟨?_, rfl, ?_, ?_⟩, ?_⟩
  · intro j hj
    simp only [Bld.nor, List.length_append, List.length_singleton] at hj
    simp only [Bld.nor]
    rcases Nat.lt_or_ge j B.gs.length with h | h
    · rw [List.getElem_append_left h]
      exact hB j h
    · have : j = B.gs.length := by omega
      subst this
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_singleton]
      exact ⟨ha, hb⟩
  · simp [Bld.nor]
  · simp [Bld.nor]
  · simp [Bld.nor]

theorem Sp'.sp {B : Bld} {r : Bld × ℕ} (h : Sp' B r) : Sp B r := h.1

theorem not_sp {B : Bld} (hB : Good B) {a : ℕ} (ha : a < B.k + B.gs.length) :
    Sp' B (B.not a) := nor_sp hB ha ha

theorem and_sp {B : Bld} (hB : Good B) {a b : ℕ} (ha : a < B.k + B.gs.length)
    (hb : b < B.k + B.gs.length) : Sp' B (B.and a b) := by
  dsimp only [Bld.and]
  obtain ⟨⟨g1, k1, l1, w1⟩, -⟩ := not_sp hB ha
  obtain ⟨⟨g2, k2, l2, w2⟩, -⟩ := not_sp g1 (a := b) (by omega)
  obtain ⟨⟨g3, k3, l3, w3⟩, v3⟩ := nor_sp g2 (a := (B.not a).2) (by omega) w2
  exact ⟨⟨g3, by rw [k3, k2, k1], by omega, w3⟩, by omega⟩

theorem or_sp {B : Bld} (hB : Good B) {a b : ℕ} (ha : a < B.k + B.gs.length)
    (hb : b < B.k + B.gs.length) : Sp' B (B.or a b) := by
  dsimp only [Bld.or]
  obtain ⟨⟨g1, k1, l1, w1⟩, -⟩ := nor_sp hB ha hb
  obtain ⟨⟨g2, k2, l2, w2⟩, v2⟩ := not_sp g1 w1
  exact ⟨⟨g2, by rw [k2, k1], by omega, w2⟩, by omega⟩

theorem xor_sp {B : Bld} (hB : Good B) {a b : ℕ} (ha : a < B.k + B.gs.length)
    (hb : b < B.k + B.gs.length) : Sp' B (B.xor a b) := by
  dsimp only [Bld.xor]
  obtain ⟨⟨g1, k1, l1, w1⟩, -⟩ := or_sp hB ha hb
  obtain ⟨⟨g2, k2, l2, w2⟩, -⟩ := and_sp g1 (a := a) (b := b) (by omega) (by omega)
  obtain ⟨⟨g3, k3, l3, w3⟩, -⟩ := not_sp g2 w2
  obtain ⟨⟨g4, k4, l4, w4⟩, v4⟩ := and_sp g3 (a := (B.or a b).2) (by omega) w3
  exact ⟨⟨g4, by rw [k4, k3, k2, k1], by omega, w4⟩, by omega⟩

theorem eqb_sp {B : Bld} (hB : Good B) {a b : ℕ} (ha : a < B.k + B.gs.length)
    (hb : b < B.k + B.gs.length) : Sp' B (B.eqb a b) := by
  dsimp only [Bld.eqb]
  obtain ⟨⟨g1, k1, l1, w1⟩, -⟩ := xor_sp hB ha hb
  obtain ⟨⟨g2, k2, l2, w2⟩, v2⟩ := not_sp g1 w1
  exact ⟨⟨g2, by rw [k2, k1], by omega, w2⟩, by omega⟩

theorem mux_sp {B : Bld} (hB : Good B) {s a b : ℕ} (hs : s < B.k + B.gs.length)
    (ha : a < B.k + B.gs.length) (hb : b < B.k + B.gs.length) : Sp' B (B.mux s a b) := by
  dsimp only [Bld.mux]
  obtain ⟨⟨g1, k1, l1, w1⟩, -⟩ := and_sp hB hs ha
  obtain ⟨⟨g2, k2, l2, w2⟩, -⟩ := not_sp g1 (a := s) (by omega)
  obtain ⟨⟨g3, k3, l3, w3⟩, -⟩ := and_sp g2 w2 (b := b) (by omega)
  obtain ⟨⟨g4, k4, l4, w4⟩, v4⟩ := or_sp g3 (a := (B.and s a).2) (by omega) w3
  exact ⟨⟨g4, by rw [k4, k3, k2, k1], by omega, w4⟩, by omega⟩

theorem fold_sp (f : Bld × ℕ → ℕ × ℕ → Bld × ℕ)
    (hf : ∀ acc p, Good acc.1 → acc.2 < acc.1.k + acc.1.gs.length →
      p.1 < acc.1.k + acc.1.gs.length → p.2 < acc.1.k + acc.1.gs.length → Sp acc.1 (f acc p)) :
    ∀ (l : List (ℕ × ℕ)) (acc : Bld × ℕ), Good acc.1 → acc.2 < acc.1.k + acc.1.gs.length →
      (∀ p ∈ l, p.1 < acc.1.k + acc.1.gs.length ∧ p.2 < acc.1.k + acc.1.gs.length) →
      Sp acc.1 (l.foldl f acc) := by
  intro l
  induction l with
  | nil => intro acc h1 h2 _; exact ⟨h1, rfl, le_refl _, h2⟩
  | cons p l ih =>
    intro acc h1 h2 h3
    have hp := h3 p List.mem_cons_self
    obtain ⟨g1, k1, l1, w1⟩ := hf acc p h1 h2 hp.1 hp.2
    obtain ⟨g2, k2, l2, w2⟩ := ih (f acc p) g1 w1 (fun q hq => by
      have := h3 q (List.mem_cons_of_mem _ hq); omega)
    exact ⟨g2, by rw [List.foldl_cons, k2, k1], by rw [List.foldl_cons]; omega,
      by rw [List.foldl_cons]; exact w2⟩

theorem ltBits_sp {B : Bld} (hB : Good B) {lt0 : ℕ} (h0 : lt0 < B.k + B.gs.length)
    {ab : List (ℕ × ℕ)} (hab : ∀ p ∈ ab, p.1 < B.k + B.gs.length ∧ p.2 < B.k + B.gs.length) :
    Sp B (B.ltBits lt0 ab) := by
  unfold Bld.ltBits
  refine fold_sp _ ?_ ab (B, lt0) hB h0 hab
  intro acc p hg ha h1 h2
  dsimp only
  obtain ⟨⟨g1, k1, l1, w1⟩, -⟩ := not_sp hg h1
  obtain ⟨⟨g2, k2, l2, w2⟩, -⟩ := and_sp g1 w1 (b := p.2) (by omega)
  obtain ⟨⟨g3, k3, l3, w3⟩, -⟩ := eqb_sp g2 (a := p.1) (b := p.2) (by omega) (by omega)
  obtain ⟨⟨g4, k4, l4, w4⟩, -⟩ := and_sp g3 w3 (b := acc.2) (by omega)
  obtain ⟨⟨g5, k5, l5, w5⟩, -⟩ := or_sp g4 (a := ((acc.1.not p.1).1.and (acc.1.not p.1).2 p.2).2)
    (by omega) w4
  exact ⟨g5, by rw [k5, k4, k3, k2, k1], by omega, w5⟩

theorem eqVec_sp {B : Bld} (hB : Good B) {t0 : ℕ} (h0 : t0 < B.k + B.gs.length)
    {ab : List (ℕ × ℕ)} (hab : ∀ p ∈ ab, p.1 < B.k + B.gs.length ∧ p.2 < B.k + B.gs.length) :
    Sp B (B.eqVec t0 ab) := by
  unfold Bld.eqVec
  refine fold_sp _ ?_ ab (B, t0) hB h0 hab
  intro acc p hg ha h1 h2
  dsimp only
  obtain ⟨⟨g1, k1, l1, w1⟩, -⟩ := eqb_sp hg h1 h2
  obtain ⟨⟨g2, k2, l2, w2⟩, -⟩ := and_sp g1 (a := acc.2) (by omega) w1
  exact ⟨g2, by rw [k2, k1], by omega, w2⟩


theorem src_lt {D : NorCkt} (hW : D.WF) (xin : ℕ → ℕ) (s : ℕ)
    (hx : ∀ kk, 1 ≤ kk → kk ≤ D.n → xin kk < s) {t : ℕ} (ht : t < D.N) :
    (if (D.inp (D.N - t)).1 ≤ D.N then s + (D.N - (D.inp (D.N - t)).1)
      else xin ((D.inp (D.N - t)).1 - D.N)) < s + t ∧
    (if (D.inp (D.N - t)).2 ≤ D.N then s + (D.N - (D.inp (D.N - t)).2)
      else xin ((D.inp (D.N - t)).2 - D.N)) < s + t := by
  obtain ⟨h1, h2, h3⟩ := hW
  by_cases hc : D.N - t ≤ D.N - D.n
  · obtain ⟨a1, a2, a3, a4⟩ := h2 (D.N - t) (by omega) hc
    rw [if_pos a2, if_pos a4]
    omega
  · obtain ⟨k', hk'⟩ : ∃ k', k' = D.N - t - (D.N - D.n) := ⟨_, rfl⟩
    have e : D.N - t = D.N - D.n + k' := by omega
    rw [e, h3 k' (by omega) (by omega)]
    simp only [show ¬ (D.N + k' ≤ D.N) by omega, if_false, Nat.add_sub_cancel_left]
    have := hx k' (by omega) (by omega)
    omega

theorem evalD_sp {B : Bld} (hB : Good B) {D : NorCkt} (hW : D.WF) (xin : ℕ → ℕ)
    (hx : ∀ kk, 1 ≤ kk → kk ≤ D.n → xin kk < B.k + B.gs.length) :
    Good (B.evalD D xin) ∧ (B.evalD D xin).k = B.k ∧
      (B.evalD D xin).gs.length = B.gs.length + D.N := by
  refine ⟨?_, rfl, by simp [Bld.evalD]⟩
  intro j hj
  simp only [Bld.evalD, List.length_append, List.length_map, List.length_range] at hj ⊢
  rcases Nat.lt_or_ge j B.gs.length with h | h
  · rw [List.getElem_append_left h]
    have := hB j h
    omega
  · rw [List.getElem_append_right h]
    simp only [List.getElem_map, List.getElem_range]
    have := src_lt hW xin (B.k + B.gs.length) hx (t := j - B.gs.length) (by omega)
    have e : B.k + B.gs.length + (j - B.gs.length) = B.k + j := by omega
    rw [e] at this
    exact this

theorem cmpPart_sp {D : NorCkt} (hW : D.WF) {k fw : ℕ} (hk : 2 * D.n ≤ k) (hfw : fw < k) :
    Good (cmpPart D k fw).1 ∧ (cmpPart D k fw).1.k = k ∧
      k + 2 * D.N ≤ (cmpPart D k fw).1.k + (cmpPart D k fw).1.gs.length ∧
      (cmpPart D k fw).2 < (cmpPart D k fw).1.k + (cmpPart D k fw).1.gs.length := by
  have hm := hW.1
  dsimp only [cmpPart]
  have g0 : Good (⟨k, []⟩ : Bld) := fun j h => by simp at h
  obtain ⟨g1, k1, l1⟩ := evalD_sp g0 hW (fun kk => kk - 1) (by intro kk h1 h2; simp; omega)
  obtain ⟨g2, k2, l2⟩ := evalD_sp g1 hW (fun kk => D.n + kk - 1)
    (by intro kk h1 h2; rw [k1, l1]; simp; omega)
  obtain ⟨g3, k3, l3, w3⟩ := ltBits_sp g2 (lt0 := fw)
    (ab := (List.range D.m).map fun t => (k + (D.N - (t + 1)), k + D.N + (D.N - (t + 1))))
    (by rw [k2, l2, k1, l1]; simp; omega)
    (by
      intro p hp
      simp only [List.mem_map, List.mem_range] at hp
      obtain ⟨t, ht, rfl⟩ := hp
      rw [k2, l2, k1, l1]; simp; omega)
  refine ⟨g3, by rw [k3, k2, k1], ?_, w3⟩
  rw [k2, l2, k1, l1] at l3
  simp at l3
  omega

theorem gadget_wf_of {V : ℕ} (ins : List ℕ) (outs : List (ℕ × ℕ)) (B : Bld) (s : ℕ)
    (hg : Good B) (hk : B.k = ins.length) (hins : ∀ u ∈ ins, 1 ≤ u ∧ u < V)
    (houts : ∀ rv ∈ outs, B.k ≤ rv.1 ∧ rv.1 < B.k + B.gs.length ∧ 2 ≤ rv.2 ∧ rv.2 < V) :
    (⟨ins, B.gs, outs, s⟩ : Gadget).WF V := by
  refine ⟨hins, ?_, ?_⟩
  · intro j hj
    have := hg j hj
    simp only at this ⊢
    rw [← hk]; exact this
  · intro rv hrv
    have := houts rv hrv
    simp only
    rw [← hk]; exact this

theorem base_facts (D : NorCkt) {κ : ℕ} (hκ : κ ≤ 1) :
    6 ≤ base D κ ∧ base D κ + blkSize D ≤ nV D := by
  interval_cases κ <;> simp [base, nV] <;> omega

theorem gad9_wf {D : NorCkt} (hW : D.WF) {κ : ℕ} (hκ : κ ≤ 1) : (gad9 D κ).WF (nV D) := by
  have hm := hW.1
  obtain ⟨hb6, hbn⟩ := base_facts D hκ
  unfold gad9
  lift_lets
  intro n k fw r0 r1 p q ge selw wv xv e1 e2 ne a1 un nun
  have hn : n = D.n := rfl
  have hk : k = 3 * D.n + 1 := rfl
  have hfw : fw = 3 * D.n := rfl
  obtain ⟨gp, kp, lp, wp⟩ : Good p.1 ∧ p.1.k = k ∧ k + 2 * D.N ≤ p.1.k + p.1.gs.length ∧
      p.2 < p.1.k + p.1.gs.length := cmpPart_sp hW (by omega) (by omega)
  obtain ⟨⟨gq, kq, lq, wq⟩, -⟩ : Sp' p.1 q := not_sp gp (by omega)
  obtain ⟨⟨gge, kge, lge, wge⟩, -⟩ : Sp' q.1 ge := not_sp gq (by omega)
  have hsel : selw < ge.1.k + ge.1.gs.length := by
    show (if κ = 0 then p.2 else ge.2) < _
    split <;> omega
  have hwv : ∀ i, 1 ≤ i → i ≤ D.n → wv i < k + 2 * D.N := by
    intro i h1 h2
    show (if κ = 0 then r1 (2 * D.m + i) else r0 (2 * D.m + i)) < _
    simp only [r1, r0]
    split <;> omega
  have hxv : ∀ i, 1 ≤ i → i ≤ D.n → xv i < 2 * D.n := by
    intro i h1 h2
    show (if κ = 0 then i - 1 else n + i - 1) < _
    split <;> omega
  obtain ⟨ge1, ke1, le1, we1⟩ : Sp ge.1 e1 := eqVec_sp gge (by omega) (by
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    have := hwv (t + 1) (by omega) (by omega)
    constructor <;> omega)
  obtain ⟨ge2, ke2, le2, we2⟩ : Sp e1.1 e2 := eqVec_sp ge1 (by omega) (by
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    have := hxv (t + 1) (by omega) (by omega)
    constructor <;> omega)
  obtain ⟨⟨gne, kne, lne, wne⟩, -⟩ : Sp' e2.1 ne := not_sp ge2 we2
  obtain ⟨⟨ga1, ka1, la1, wa1⟩, -⟩ : Sp' ne.1 a1 := and_sp gne (by omega) (by omega)
  obtain ⟨⟨gun, kun, lun, wun⟩, vun⟩ : Sp' a1.1 un := and_sp ga1 wa1 (by omega)
  obtain ⟨⟨gnun, knun, lnun, wnun⟩, vnun⟩ : Sp' un.1 nun := not_sp gun wun
  apply gadget_wf_of _ _ nun.1 1 gnun
  · simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]
    omega
  · intro u hu
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hu
    rcases hu with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | rfl
    · have := base_facts D (κ := 0) (by norm_num)
      simp only [vx, blkSize] at this ⊢; omega
    · have := base_facts D (κ := 1) le_rfl
      simp only [vx, blkSize] at this ⊢; omega
    · simp only [v7, blkSize] at hbn ⊢; omega
    · simp only [nV]; omega
  · intro rv hrv
    simp only [List.mem_append, List.mem_map, List.mem_range] at hrv
    rcases hrv with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · simp only [vy, blkSize] at hbn ⊢; omega
    · simp only [vz, blkSize] at hbn ⊢; omega

theorem gad10_wf {D : NorCkt} (hW : D.WF) : (gad10 D).WF (nV D) := by
  have hm := hW.1
  unfold gad10
  lift_lets
  intro n k fw p ge ny0 ny1 t0 t1 o0 o1
  have hn : n = D.n := rfl
  have hk : k = 2 * D.n + 3 := rfl
  have hfw : fw = 2 * D.n + 2 := rfl
  obtain ⟨gp, kp, lp, wp⟩ : Good p.1 ∧ p.1.k = k ∧ k + 2 * D.N ≤ p.1.k + p.1.gs.length ∧
      p.2 < p.1.k + p.1.gs.length := cmpPart_sp hW (by omega) (by omega)
  obtain ⟨⟨g1, k1, l1, w1⟩, -⟩ : Sp' p.1 ge := not_sp gp wp
  obtain ⟨⟨g2, k2, l2, w2⟩, -⟩ : Sp' ge.1 ny0 := not_sp g1 (by omega)
  obtain ⟨⟨g3, k3, l3, w3⟩, -⟩ : Sp' ny0.1 ny1 := not_sp g2 (by omega)
  obtain ⟨⟨g4, k4, l4, w4⟩, -⟩ : Sp' ny1.1 t0 := mux_sp g3 (by omega) (by omega) (by omega)
  obtain ⟨⟨g5, k5, l5, w5⟩, -⟩ : Sp' t0.1 t1 := mux_sp g4 (by omega) (by omega) (by omega)
  obtain ⟨⟨g6, k6, l6, w6⟩, v6⟩ : Sp' t1.1 o0 := not_sp g5 (by omega)
  obtain ⟨⟨g7, k7, l7, w7⟩, v7⟩ : Sp' o0.1 o1 := not_sp g6 (by omega)
  have h0 := base_facts D (κ := 0) (by norm_num)
  have h1 := base_facts D (κ := 1) le_rfl
  apply gadget_wf_of _ _ o1.1 1 g7
  · simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
      List.length_nil]
    omega
  · intro u hu
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hu
    rcases hu with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | rfl | rfl | rfl)
    · simp only [vx, blkSize] at h0 ⊢; omega
    · simp only [vx, blkSize] at h1 ⊢; omega
    · simp only [vy, blkSize] at h0 ⊢; omega
    · simp only [vy, blkSize] at h1 ⊢; omega
    · simp only [nV]; omega
  · intro rv hrv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrv
    rcases hrv with rfl | rfl
    · simp only [vU, nV]; omega
    · simp only [vU, nV]; omega

theorem copyGad_wf {V src : ℕ} {same opp : List ℕ} (hs : 1 ≤ src ∧ src < V)
    (h1 : ∀ v ∈ same, 2 ≤ v ∧ v < V) (h2 : ∀ v ∈ opp, 2 ≤ v ∧ v < V) :
    (copyGad src same opp).WF V := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    simp only [copyGad, List.mem_singleton] at hu
    subst hu; exact hs
  · intro j hj
    simp only [copyGad, List.length_cons, List.length_nil] at hj
    interval_cases j <;> simp [copyGad]
  · intro rv hrv
    simp only [copyGad, List.mem_append, List.mem_map] at hrv
    rcases hrv with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · have := h1 v hv; simp [copyGad]; omega
    · have := h2 v hv; simp [copyGad]; omega

theorem gad13_one {D : NorCkt} {κ i : ℕ} (hκ : κ ≤ 1) (hi1 : 1 ≤ i) (hi : i ≤ D.N) :
    (⟨[vy D κ (2 * i + 1), vy D κ (2 * i - 1), vg D κ i 1, vg D κ i 2],
     [(0, 0), (1, 1), (0, 1), (4, 5), (6, 7), (8, 8), (2, 2), (3, 3), (10, 11), (9, 10), (13, 13),
      (9, 11), (15, 15), (9, 12), (17, 17)],
     [(14, vg D κ i (8 + 1)), (13, vg D κ i (8 + 2)), (9, vg D κ i (8 + 3)), (8, vg D κ i (8 + 4)),
      (16, vg D κ i (8 + 5)), (15, vg D κ i (8 + 6)), (9, vg D κ i (8 + 7)), (8, vg D κ i (8 + 8)),
      (17, vg D κ i (8 + 9)), (18, vg D κ i (8 + 10)), (8, vg D κ i (8 + 11)),
      (9, vg D κ i (8 + 12))], 1⟩ : Gadget).WF (nV D) := by
  obtain ⟨hb6, hbn⟩ := base_facts D hκ
  simp only [blkSize] at hbn
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> simp only [vy, vg] <;> omega
  · intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> simp
  · intro rv hrv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrv
    rcases hrv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [vg, List.length_cons, List.length_nil] <;> omega

theorem gad14_one {D : NorCkt} (hW : D.WF) {κ i : ℕ} (hκ : κ ≤ 1) (hi1 : 1 ≤ i)
    (hi : i ≤ 2 * D.m) :
    (if i ≤ D.m then
      (⟨[vy D κ (2 * i - 1), vg D κ i 1, vg D κ i 2],
        [(0, 0), (1, 1), (2, 2), (4, 5), (6, 6), (3, 7), (8, 8)],
        [(9, vu D κ i 14), (8, vu D κ i 13)], 1⟩ : Gadget)
    else
      ⟨[vy D κ (2 * i - 1), vg D κ i 1, vg D κ i 2],
        [(0, 0), (1, 1), (2, 2), (4, 5), (6, 6), (3, 6), (8, 8)],
        [(9, vu D κ (i - D.m) 15), (8, vu D κ (i - D.m) 16)], 1⟩).WF (nV D) := by
  have hm := hW.1
  obtain ⟨hb6, hbn⟩ := base_facts D hκ
  simp only [blkSize] at hbn
  split
  · refine ⟨?_, ?_, ?_⟩
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> simp only [vy, vg] <;> omega
    · intro j hj
      simp only [List.length_cons, List.length_nil] at hj
      interval_cases j <;> simp
    · intro rv hrv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrv
      rcases hrv with rfl | rfl <;> simp only [vu, List.length_cons, List.length_nil] <;> omega
  · refine ⟨?_, ?_, ?_⟩
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> simp only [vy, vg] <;> omega
    · intro j hj
      simp only [List.length_cons, List.length_nil] at hj
      interval_cases j <;> simp
    · intro rv hrv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrv
      rcases hrv with rfl | rfl <;> simp only [vu, List.length_cons, List.length_nil] <;> omega

theorem gad15_one {D : NorCkt} {κ i : ℕ} (hκ : κ ≤ 1) (hi1 : 1 ≤ i) (hi : i ≤ D.N) :
    (⟨[vg D κ i 1, vg D κ i 2], [(0, 0), (1, 1), (2, 3), (4, 4)], [(5, vg D κ i 0)], 1⟩ :
      Gadget).WF (nV D) := by
  obtain ⟨hb6, hbn⟩ := base_facts D hκ
  simp only [blkSize] at hbn
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> simp only [vg] <;> omega
  · intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> simp
  · intro rv hrv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrv
    rcases hrv with rfl
    simp only [vg, List.length_cons, List.length_nil]; omega

theorem inp_prop {D : NorCkt} (hW : D.WF) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ D.N) :
    ((i ≤ D.N - D.n → i < (D.inp i).1 ∧ (D.inp i).1 ≤ D.N) ∧
      (D.N - D.n < i → (D.inp i).1 = D.N + (i - (D.N - D.n)))) ∧
    ((i ≤ D.N - D.n → i < (D.inp i).2 ∧ (D.inp i).2 ≤ D.N) ∧
      (D.N - D.n < i → (D.inp i).2 = D.N + (i - (D.N - D.n)))) := by
  obtain ⟨h1, h2, h3⟩ := hW
  refine ⟨⟨fun h => ⟨(h2 i hi1 h).1, (h2 i hi1 h).2.1⟩, fun h => ?_⟩,
    ⟨fun h => ⟨(h2 i hi1 h).2.2.1, (h2 i hi1 h).2.2.2⟩, fun h => ?_⟩⟩
  · have e : i = D.N - D.n + (i - (D.N - D.n)) := by omega
    have := h3 (i - (D.N - D.n)) (by omega) (by omega)
    rw [← e] at this; rw [this]
  · have e : i = D.N - D.n + (i - (D.N - D.n)) := by omega
    have := h3 (i - (D.N - D.n)) (by omega) (by omega)
    rw [← e] at this; rw [this]

theorem vref_bd {D : NorCkt} (hW : D.WF) {κ i r : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ D.N)
    (hr : (i ≤ D.N - D.n → i < r ∧ r ≤ D.N) ∧ (D.N - D.n < i → r = D.N + (i - (D.N - D.n)))) :
    base D κ ≤ vref D κ r ∧ vref D κ r < base D κ + D.n + 29 * D.N ∧
      (vref D κ r < base D κ + D.n ∨ base D κ + D.n + 29 * i ≤ vref D κ r) := by
  have hm := hW.1
  unfold vref vg vx
  by_cases hc : i ≤ D.N - D.n
  · obtain ⟨a1, a2⟩ := hr.1 hc
    rw [if_pos a2]; omega
  · have := hr.2 (by omega)
    subst this
    rw [if_neg (by omega)]; omega

theorem e3_ok {D : NorCkt} (hW : D.WF) {κ i : ℕ} (hκ : κ ≤ 1) (hi1 : 1 ≤ i) (hi : i ≤ D.N) :
    ∀ e ∈ e3 D κ i, e.1 < nV D ∧ e.2.1 < nV D ∧ e.1 ≠ e.2.1 := by
  obtain ⟨hb6, hbn⟩ := base_facts D hκ
  simp only [blkSize] at hbn
  have hA := vref_bd hW (κ := κ) hi1 hi (inp_prop hW hi1 hi).1
  have hB := vref_bd hW (κ := κ) hi1 hi (inp_prop hW hi1 hi).2
  unfold e3
  generalize vref D κ (D.inp i).1 = I1 at hA ⊢
  generalize vref D κ (D.inp i).2 = I2 at hB ⊢
  simp only [List.forall_mem_map, List.forall_mem_cons, vg]
  and_intros
  all_goals first | omega | simp

theorem e4_ok {D : NorCkt} {κ i : ℕ} (hκ : κ ≤ 1) (hi1 : 1 ≤ i) (hi : i ≤ D.N) :
    ∀ e ∈ e4 D κ i, e.1 < nV D ∧ e.2.1 < nV D ∧ e.1 ≠ e.2.1 := by
  obtain ⟨hb6, hbn⟩ := base_facts D hκ
  simp only [blkSize] at hbn
  unfold e4
  simp only [List.forall_mem_cons, vg, vy, vz]
  and_intros
  all_goals first | omega | simp

theorem e4b_ok {D : NorCkt} {κ : ℕ} (hκ : κ ≤ 1) :
    ∀ e ∈ e4b D κ, e.1 < nV D ∧ e.2.1 < nV D ∧ e.1 ≠ e.2.1 := by
  obtain ⟨hb6, hbn⟩ := base_facts D hκ
  simp only [blkSize] at hbn
  unfold e4b
  simp only [List.forall_mem_cons, vy, vz, vd]
  and_intros
  all_goals first | omega | simp

theorem e2_ok {D : NorCkt} : ∀ e ∈ e2, e.1 < nV D ∧ e.2.1 < nV D ∧ e.1 ≠ e.2.1 := by
  unfold e2
  simp only [List.forall_mem_cons, vd, vU, nV]
  and_intros
  all_goals first | omega | simp

theorem e5_ok {D : NorCkt} (hW : D.WF) :
    ∀ e ∈ e5 D, e.1 < nV D ∧ e.2.1 < nV D ∧ e.1 ≠ e.2.1 := by
  have hm := hW.1
  intro e he
  simp only [e5, List.mem_append, List.mem_flatMap, List.mem_range] at he
  rcases he with he | ⟨κ, hκ, t, ht, he⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp only [vd, nV] <;> omega
  · have hκ' : κ ≤ 1 := by simp at hκ; omega
    obtain ⟨hb6, hbn⟩ := base_facts D hκ'
    simp only [blkSize] at hbn
    revert e
    simp only [List.forall_mem_cons, vg, vu, vd]
    and_intros
    all_goals first | omega | simp

theorem e6_ok {D : NorCkt} :
    ∀ e ∈ e6 D, e.1 < nV D ∧ e.2.1 < nV D ∧ e.1 ≠ e.2.1 := by
  intro e he
  simp only [e6, List.mem_flatMap, List.mem_range] at he
  obtain ⟨κ, hκ, t, ht, he⟩ := he
  have hκ' : κ ≤ 1 := by simp at hκ; omega
  obtain ⟨hb6, hbn⟩ := base_facts D hκ'
  simp only [blkSize] at hbn
  revert e
  simp only [List.forall_mem_cons, v7, vd]
  and_intros
  all_goals first | omega | simp

theorem e7_ok {D : NorCkt} (hW : D.WF) :
    ∀ e ∈ e7 D, e.1 < nV D ∧ e.2.1 < nV D ∧ e.1 ≠ e.2.1 := by
  have hm := hW.1
  intro e he
  simp only [e7, List.mem_flatMap, List.mem_range] at he
  obtain ⟨κ, hκ, t, ht, he⟩ := he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
  revert e
  rcases hκ with rfl | rfl <;>
  · simp only [List.forall_mem_cons, v7, vd, vg, base, nV, blkSize]
    and_intros
    all_goals first | omega | simp

theorem wf_scale {g : Gadget} {V s : ℕ} (h : g.WF V) : ({g with scale := s} : Gadget).WF V := h

end K345WF

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss K345WF in
theorem solution (D : NetworkEquilibriumCLS.LinearNash.NorCkt) (hW : D.WF) :
    (NetworkEquilibriumCLS.LinearNash.Diss.dissNet D).WF := by
  have hm := hW.1
  refine ⟨?_, ?_, ?_⟩
  · show 2 ≤ nV D
    simp only [nV]; omega
  · intro e he
    simp only [dissNet, scaleE, List.mem_append, List.mem_map] at he
    rcases he with (((⟨e', h, rfl⟩ | ⟨e', h, rfl⟩) | ⟨e', h, rfl⟩) | ⟨e', h, rfl⟩) | ⟨e', h, rfl⟩
    · exact e2_ok e' h
    · simp only [e34, List.mem_flatMap, List.mem_append, List.mem_range] at h
      obtain ⟨κ, hκ, h⟩ := h
      have hκ' : κ ≤ 1 := by simp at hκ; omega
      rcases h with h | ⟨t, ht, h | h⟩
      · exact e4b_ok hκ' e' h
      · exact e3_ok hW hκ' (by omega) (by omega) e' h
      · exact e4_ok hκ' (by omega) (by omega) e' h
    · exact e5_ok hW e' h
    · exact e6_ok e' h
    · exact e7_ok hW e' h
  · show ∀ g ∈ (dissNet D).G, g.WF (nV D)
    intro g hg
    simp only [dissNet, withScale, List.mem_append, List.mem_map] at hg
    rcases hg with (((((⟨g', h, rfl⟩ | ⟨g', h, rfl⟩) | ⟨g', h, rfl⟩) | ⟨g', h, rfl⟩) |
      ⟨g', h, rfl⟩) | ⟨g', h, rfl⟩) | ⟨g', h, rfl⟩ <;> refine wf_scale ?_
    · simp only [gad8, List.mem_flatMap, List.mem_map, List.mem_range] at h
      obtain ⟨κ, hκ, t, ht, rfl⟩ := h
      have hκ' : κ ≤ 1 := by simp at hκ; omega
      obtain ⟨hb6, hbn⟩ := base_facts D hκ'
      simp only [blkSize] at hbn
      apply copyGad_wf
      · simp only [v7]; omega
      · intro v hv; simp only [List.mem_singleton] at hv; subst hv; simp only [vx]; omega
      · intro v hv; simp at hv
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact gad9_wf hW (by norm_num)
      · exact gad9_wf hW le_rfl
    · simp only [List.mem_singleton] at h
      subst h; exact gad10_wf hW
    · simp only [gad12, List.mem_flatMap, List.mem_map, List.mem_range] at h
      obtain ⟨κ, hκ, t, ht, rfl⟩ := h
      have hκ' : κ ≤ 1 := by simp at hκ; omega
      obtain ⟨hb6, hbn⟩ := base_facts D hκ'
      simp only [blkSize] at hbn
      apply copyGad_wf
      · simp only [vy]; omega
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vg] <;> omega
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vg] <;> omega
    · simp only [gad13, List.mem_flatMap, List.mem_map, List.mem_range] at h
      obtain ⟨κ, hκ, t, ht, rfl⟩ := h
      have hκ' : κ ≤ 1 := by simp at hκ; omega
      exact gad13_one hκ' (by omega) (by omega)
    · simp only [gad14, List.mem_flatMap, List.mem_map, List.mem_range] at h
      obtain ⟨κ, hκ, t, ht, rfl⟩ := h
      have hκ' : κ ≤ 1 := by simp at hκ; omega
      exact gad14_one hW hκ' (by omega) (by omega)
    · simp only [gad15, List.mem_flatMap, List.mem_map, List.mem_range] at h
      obtain ⟨κ, hκ, t, ht, rfl⟩ := h
      have hκ' : κ ≤ 1 := by simp at hκ; omega
      exact gad15_one hκ' (by omega) (by omega)

