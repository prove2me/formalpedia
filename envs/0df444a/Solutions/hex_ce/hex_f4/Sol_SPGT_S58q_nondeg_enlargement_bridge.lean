-- Prove2me | solution 1 for SPGT.S58q.nondeg_enlargement_bridge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:31:15.472125+00:00
-- url     : https://prove2.me/submissions/f0d3fc11-4815-40c6-a7ce-59622c4325fb

import Mathlib
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_03.hex_bd.Def_StrongPerfectGraph_LineGraph_IsSubdivision
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph
theorem S9b_interior_iff {W : Type*} (p : List W) (hnd : p.Nodup) (hl : 2 ≤ p.length) (a b : W)
    (ha : p.head? = some a) (hb : p.getLast? = some b) (z : W) :
    z ∈ p.tail.dropLast ↔ z ∈ p ∧ z ≠ a ∧ z ≠ b := by
  rcases p with _ | ⟨x, t⟩
  · simp at hl
  · simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    have ht : t ≠ [] := by rintro rfl; simp at hl
    obtain ⟨t', y, rfl⟩ : ∃ t' y, t = t' ++ [y] := by
      rcases List.eq_nil_or_concat t with h | ⟨t', y, h⟩
      · exact absurd h ht
      · exact ⟨t', y, by simpa using h⟩
    have hy : y = b := by
      rw [← List.cons_append, List.getLast?_append] at hb; simpa using hb
    subst hy
    simp only [List.tail_cons, List.dropLast_concat]
    have hnd' := hnd
    rw [List.nodup_cons, List.nodup_append] at hnd'
    simp only [List.mem_append, List.mem_singleton, not_or] at hnd'
    obtain ⟨⟨hxt, hxy⟩, -, -, hdis⟩ := hnd'
    simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false]
    constructor
    · intro hz
      refine ⟨Or.inr (Or.inl hz), fun h => hxt (h ▸ hz), fun h => ?_⟩
      exact hdis z hz y (by simp) h
    · rintro ⟨h1 | h1 | h1, h2, h3⟩
      · exact absurd h1 h2
      · exact h1
      · exact absurd h1 h3

theorem S9b_tel_cons_cons {W : Type*} (x y : W) (r : List W) :
    trackEdgeList (x :: y :: r) = s(x, y) :: trackEdgeList (y :: r) := by
  simp [trackEdgeList]

theorem S9b_mem_tel {W : Type*} :
    ∀ (p : List W) (t : ℕ) (a b : W), p[t]? = some a → p[t + 1]? = some b →
      s(a, b) ∈ trackEdgeList p
  | [], t, a, b, h, _ => by simp at h
  | [x], t, a, b, _, h => by simp at h
  | x :: y :: r, 0, a, b, h1, h2 => by
      simp at h1 h2; subst h1; subst h2; rw [S9b_tel_cons_cons]; simp
  | x :: y :: r, t + 1, a, b, h1, h2 => by
      rw [S9b_tel_cons_cons]
      exact List.mem_cons_of_mem _ (S9b_mem_tel (y :: r) t a b (by simpa using h1) (by simpa using h2))

theorem S9b_of_mem_tel {W : Type*} :
    ∀ (p : List W) (e : Sym2 W), e ∈ trackEdgeList p →
      ∃ t a b, p[t]? = some a ∧ p[t + 1]? = some b ∧ e = s(a, b)
  | [], e, h => by simp [trackEdgeList] at h
  | [x], e, h => by simp [trackEdgeList] at h
  | x :: y :: r, e, h => by
      rw [S9b_tel_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · exact ⟨0, x, y, by simp, by simp, h⟩
      · obtain ⟨t, a, b, h1, h2, h3⟩ := S9b_of_mem_tel (y :: r) e h
        exact ⟨t + 1, a, b, by simpa using h1, by simpa using h2, h3⟩

theorem S9b_chain_adj {V : Type*} (H : SimpleGraph V) (p : List V) (hc : p.IsChain H.Adj)
    (t : ℕ) (a b : V) (h1 : p[t]? = some a) (h2 : p[t + 1]? = some b) : H.Adj a b := by
  have ht : t + 1 < p.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at h2; simp at h2
  have := List.isChain_iff_getElem.mp hc t ht
  rw [List.getElem?_eq_getElem (by omega)] at h1
  rw [List.getElem?_eq_getElem ht] at h2
  simp only [Option.some.injEq] at h1 h2
  rwa [← h1, ← h2]

theorem S9b_rev_idx {W : Type*} (p : List W) (t : ℕ) (a b : W) (h1 : p.reverse[t]? = some a)
    (h2 : p.reverse[t + 1]? = some b) :
    ∃ t', p[t']? = some b ∧ p[t' + 1]? = some a := by
  have ht : t + 1 < p.length := by
    by_contra h; rw [List.getElem?_eq_none (by simp; omega)] at h2; simp at h2
  rw [List.getElem?_reverse (by omega)] at h1
  rw [List.getElem?_reverse ht] at h2
  refine ⟨p.length - 1 - (t + 1), h2, ?_⟩
  have : p.length - 1 - (t + 1) + 1 = p.length - 1 - t := by omega
  rw [this]; exact h1

theorem S9b_len2 {W : Type*} (p : List W) (a b : W) (ha : p.head? = some a)
    (hb : p.getLast? = some b) (hab : a ≠ b) : 2 ≤ p.length := by
  rcases p with _ | ⟨x, _ | ⟨y, r⟩⟩
  · simp at ha
  · simp at ha hb; exact absurd (ha.symm.trans hb) hab
  · simp
theorem S9s_lg_adj {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : H.lineGraph ↪g G)
    (x y : H.edgeSet) : G.Adj (e x) (e y) ↔ x ≠ y ∧ ∃ v, v ∈ (x : Sym2 W) ∧ v ∈ (y : Sym2 W) := by
  rw [e.map_adj_iff, SimpleGraph.lineGraph_adj_iff_exists]
theorem S9d_track {W' U : Type*} (J : SimpleGraph W') (H : SimpleGraph U) (φ : W' → U)
    (P : W' → W' → List U) (hS : IsSubdivisionVia J H φ P) (u v : W') (huv : J.Adj u v) :
    (∀ t t', t < (P u v).length → t' < (P u v).length →
        (P u v).getD t (φ u) = (P u v).getD t' (φ u) → t = t') ∧
    (∀ t, t + 1 < (P u v).length → H.Adj ((P u v).getD t (φ u)) ((P u v).getD (t + 1) (φ u))) ∧
    2 ≤ (P u v).length ∧ (P u v).getD 0 (φ u) = φ u ∧
    (P u v).getD ((P u v).length - 1) (φ u) = φ v ∧
    (∀ z, z ∈ P u v ↔ ∃ t, t < (P u v).length ∧ (P u v).getD t (φ u) = z) := by
  have hp := hS.2.1 u v huv
  have hl : 2 ≤ (P u v).length :=
    S9b_len2 _ _ _ hp.2.1 hp.2.2.1 (fun h => huv.ne (hS.1 h))
  refine ⟨?_, ?_, hl, ?_, ?_, ?_⟩
  · intro t t' ht ht' h
    rw [List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ ht'] at h
    exact (hp.1.2.1.getElem_inj_iff).mp h
  · intro t ht
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ ht]
    exact List.isChain_iff_getElem.mp hp.1.2.2 t ht
  · have := hp.2.1
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
    rw [List.getD_eq_getElem _ _ (by omega)]; exact Option.some.inj this
  · have := hp.2.2.1
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
    rw [List.getD_eq_getElem _ _ (by omega)]; exact Option.some.inj this
  · intro z
    constructor
    · intro hz
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hz
      exact ⟨t, ht, List.getD_eq_getElem _ _ ht⟩
    · rintro ⟨t, ht, rfl⟩
      rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
theorem S9d_fin2 (x y z : Fin 2) (h : x ≠ y) : x = z ↔ y ≠ z := by
  revert x y z; decide
theorem S9d_parity {U : Type*} (H : SimpleGraph U) (col : H.Coloring (Fin 2)) (pf : ℕ → U) (L : ℕ)
    (hadj : ∀ t, t + 1 < L → H.Adj (pf t) (pf (t + 1))) :
    ∀ t, t < L → (col (pf t) = col (pf 0) ↔ Even t) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have h2 : col (pf t) ≠ col (pf (t + 1)) := col.valid (hadj t ht)
    rw [Nat.even_add_one, ← h1]
    exact (S9d_fin2 _ _ _ (Ne.symm h2)).trans (by tauto)

section
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
noncomputable def S9s_ed (H : SimpleGraph W) (pf : ℕ → W) (L : ℕ) (hadj : ∀ t, t + 1 < L → H.Adj (pf t) (pf (t + 1)))
    (hL : 2 ≤ L) (t : ℕ) : H.edgeSet :=
  if h : t + 1 < L then ⟨s(pf t, pf (t + 1)), hadj t h⟩ else ⟨s(pf 0, pf 1), hadj 0 (by omega)⟩
theorem S9s_ed_val (pf : ℕ → W) (L : ℕ) (hadj : ∀ t, t + 1 < L → H.Adj (pf t) (pf (t + 1)))
    (hL : 2 ≤ L) (t : ℕ) (ht : t + 1 < L) :
    ((S9s_ed H pf L hadj hL t : H.edgeSet) : Sym2 W) = s(pf t, pf (t + 1)) := by
  simp [S9s_ed, ht]
theorem S9s_ed_adj (e : H.lineGraph ↪g G) (pf : ℕ → W) (L : ℕ)
    (hinj : ∀ t t', t < L → t' < L → pf t = pf t' → t = t')
    (hadj : ∀ t, t + 1 < L → H.Adj (pf t) (pf (t + 1))) (hL : 2 ≤ L) (t t' : ℕ)
    (ht : t + 1 < L) (ht' : t' + 1 < L) :
    G.Adj (e (S9s_ed H pf L hadj hL t)) (e (S9s_ed H pf L hadj hL t')) ↔ (t + 1 = t' ∨ t' + 1 = t) := by
  rw [S9s_lg_adj]
  have hv : ∀ v, v ∈ ((S9s_ed H pf L hadj hL t : H.edgeSet) : Sym2 W) ∧
      v ∈ ((S9s_ed H pf L hadj hL t' : H.edgeSet) : Sym2 W) ↔
      (v = pf t ∨ v = pf (t + 1)) ∧ (v = pf t' ∨ v = pf (t' + 1)) := by
    intro v; rw [S9s_ed_val _ _ _ _ _ ht, S9s_ed_val _ _ _ _ _ ht']; simp
  simp only [hv]
  have hI := fun a b (ha : a < L) (hb : b < L) => (hinj a b ha hb)
  constructor
  · rintro ⟨hne, v, h1 | h1, h2 | h2⟩ <;> subst h1
    · exact absurd (by rw [Subtype.ext_iff, S9s_ed_val _ _ _ _ _ ht, S9s_ed_val _ _ _ _ _ ht',
        hI t t' (by omega) (by omega) h2]) hne
    · have := hI t (t' + 1) (by omega) (by omega) h2; omega
    · have := hI (t + 1) t' (by omega) (by omega) h2; omega
    · have := hI (t + 1) (t' + 1) (by omega) (by omega) h2
      exact absurd (by rw [Subtype.ext_iff, S9s_ed_val _ _ _ _ _ ht, S9s_ed_val _ _ _ _ _ ht',
        show t = t' by omega]) hne
  · rintro (h | h)
    · refine ⟨fun hh => ?_, pf (t + 1), Or.inr rfl, Or.inl (by rw [h])⟩
      rw [Subtype.ext_iff, S9s_ed_val _ _ _ _ _ ht, S9s_ed_val _ _ _ _ _ ht'] at hh
      have := congrArg (fun s => pf t ∈ s) hh
      simp only [Sym2.mem_iff, true_or, eq_iff_iff, true_iff] at this
      rcases this with h3 | h3
      · have := hI t t' (by omega) (by omega) h3; omega
      · have := hI t (t' + 1) (by omega) (by omega) h3; omega
    · refine ⟨fun hh => ?_, pf t, Or.inl rfl, Or.inr (by rw [h])⟩
      rw [Subtype.ext_iff, S9s_ed_val _ _ _ _ _ ht, S9s_ed_val _ _ _ _ _ ht'] at hh
      have := congrArg (fun s => pf t' ∈ s) hh
      simp only [Sym2.mem_iff, true_or, eq_iff_iff, iff_true] at this
      rcases this with h3 | h3
      · have := hI t' t (by omega) (by omega) h3; omega
      · have := hI t' (t + 1) (by omega) (by omega) h3; omega
theorem S9s_ed_inj (e : H.lineGraph ↪g G) (pf : ℕ → W) (L : ℕ)
    (hinj : ∀ t t', t < L → t' < L → pf t = pf t' → t = t')
    (hadj : ∀ t, t + 1 < L → H.Adj (pf t) (pf (t + 1))) (hL : 2 ≤ L) (t t' : ℕ)
    (ht : t + 1 < L) (ht' : t' + 1 < L)
    (h : e (S9s_ed H pf L hadj hL t) = e (S9s_ed H pf L hadj hL t')) : t = t' := by
  have h2 := e.injective h
  rw [Subtype.ext_iff, S9s_ed_val _ _ _ _ _ ht, S9s_ed_val _ _ _ _ _ ht'] at h2
  have := congrArg (fun s => pf t ∈ s) h2
  simp only [Sym2.mem_iff, true_or, eq_iff_iff, true_iff] at this
  rcases this with h3 | h3
  · exact hinj t t' (by omega) (by omega) h3
  · have h4 := hinj t (t' + 1) (by omega) (by omega) h3
    subst h4
    have := congrArg (fun s => pf (t' + 1 + 1) ∈ s) h2
    simp only [Sym2.mem_iff, or_true, eq_iff_iff, true_iff] at this
    rcases this with h5 | h5
    · have := hinj _ _ (by omega) (by omega) h5; omega
    · have := hinj _ _ (by omega) (by omega) h5; omega
end

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph

section bridge
variable {W U V : Type*} {G : SimpleGraph V} {H : SimpleGraph U}

noncomputable def S9A_gV (H : SimpleGraph U) (e : H.lineGraph ↪g G) (d : V) (x : Sym2 U) : V :=
  open Classical in if h : x ∈ H.edgeSet then e ⟨x, h⟩ else d

theorem S9A_gV_eq (e : H.lineGraph ↪g G) (d : V) (x : Sym2 U) (h : x ∈ H.edgeSet) :
    S9A_gV H e d x = e ⟨x, h⟩ := by unfold S9A_gV; exact dif_pos h

noncomputable def S9A_R (H : SimpleGraph U) (e : H.lineGraph ↪g G) (d : V) (φ : W → U)
    (P : W → W → List U) (u v : W) : List V :=
  (List.range ((P u v).length - 1)).map
    (fun t => S9A_gV H e d s((P u v).getD t (φ u), (P u v).getD (t + 1) (φ u)))

theorem S9A_R_len (e : H.lineGraph ↪g G) (d : V) (φ : W → U) (P : W → W → List U) (u v : W) :
    (S9A_R H e d φ P u v).length = (P u v).length - 1 := by
  simp [S9A_R]

theorem S9A_path (e : H.lineGraph ↪g G) (d : V) (pf : ℕ → U) (L : ℕ)
    (hinj : ∀ t t', t < L → t' < L → pf t = pf t' → t = t')
    (hadj : ∀ t, t + 1 < L → H.Adj (pf t) (pf (t + 1))) (hL : 2 ≤ L) :
    IsInducedPath G ((List.range (L - 1)).map (fun t => S9A_gV H e d s(pf t, pf (t + 1)))) := by
  have hg : ∀ t, t + 1 < L → S9A_gV H e d s(pf t, pf (t + 1)) = e (S9s_ed H pf L hadj hL t) := by
    intro t ht
    rw [S9A_gV_eq e d _ (hadj t ht)]
    congr 1; apply Subtype.ext; rw [S9s_ed_val _ _ _ _ _ ht]
  refine ⟨by simp; omega, ?_, ?_⟩
  · apply List.Nodup.map_on _ List.nodup_range
    intro x hx y hy h
    simp only [List.mem_range] at hx hy
    rw [hg x (by omega), hg y (by omega)] at h
    exact S9s_ed_inj e pf L hinj hadj hL x y (by omega) (by omega) h
  · intro i j
    have hi := i.isLt
    have hj := j.isLt
    simp only [List.length_map, List.length_range] at hi hj
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    rw [hg _ (by omega), hg _ (by omega)]
    exact S9s_ed_adj e pf L hinj hadj hL i j (by omega) (by omega)

variable {J : SimpleGraph W} {φ : W → U} {P : W → W → List U}

theorem S9A_R_edge (hS : IsSubdivisionVia J H φ P) (e : H.lineGraph ↪g G) (d : V) {u v : W}
    (huv : J.Adj u v) (y : V) (hy : y ∈ S9A_R H e d φ P u v) :
    ∃ t, t + 1 < (P u v).length ∧ ∃ hab : H.Adj ((P u v).getD t (φ u)) ((P u v).getD (t + 1) (φ u)),
      y = e ⟨s((P u v).getD t (φ u), (P u v).getD (t + 1) (φ u)), hab⟩ := by
  obtain ⟨-, hadj, -, -, -, -⟩ := S9d_track J H φ P hS u v huv
  simp only [S9A_R, List.mem_map, List.mem_range] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  exact ⟨t, by omega, hadj t (by omega), S9A_gV_eq e d _ _⟩

theorem S9A_endpt (hS : IsSubdivisionVia J H φ P) {u v : W} (huv : J.Adj u v) (c : U)
    (hc : c ∈ P u v) (hni : c ∉ (P u v).tail.dropLast) : c = φ u ∨ c = φ v := by
  have hp := hS.2.1 u v huv
  have hl := S9b_len2 _ _ _ hp.2.1 hp.2.2.1 (fun h => huv.ne (hS.1 h))
  by_contra h
  have h' := not_or.mp h
  exact hni ((S9b_interior_iff _ hp.1.2.1 hl _ _ hp.2.1 hp.2.2.1 c).mpr ⟨hc, h'.1, h'.2⟩)

theorem S9A_common (hS : IsSubdivisionVia J H φ P) {u v w x : W} (huv : J.Adj u v)
    (hwx : J.Adj w x) (hne : s(u, v) ≠ s(w, x)) (c : U) (h1 : c ∈ P u v) (h2 : c ∈ P w x) :
    (c = φ u ∨ c = φ v) ∧ (c = φ w ∨ c = φ x) :=
  ⟨S9A_endpt hS huv c h1 (fun h => hS.2.2.1 u v w x huv hwx hne c h h2),
   S9A_endpt hS hwx c h2 (fun h => hS.2.2.1 w x u v hwx huv (Ne.symm hne) c h h1)⟩

theorem S9A_sym (hinj : Function.Injective φ) {u v w x : W} (a b : U) (hab : a ≠ b)
    (ha1 : a = φ u ∨ a = φ v) (hb1 : b = φ u ∨ b = φ v)
    (ha2 : a = φ w ∨ a = φ x) (hb2 : b = φ w ∨ b = φ x) : s(u, v) = s(w, x) := by
  rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl <;>
    rcases ha2 with h1 | h1 <;> rcases hb2 with h2 | h2 <;>
    simp only [hinj.eq_iff, ne_eq] at h1 h2 hab <;> subst_vars <;> simp_all [Sym2.eq_swap]

theorem S9A_mem_track (hS : IsSubdivisionVia J H φ P) {u v : W} (huv : J.Adj u v) (t : ℕ)
    (ht : t < (P u v).length) : (P u v).getD t (φ u) ∈ P u v :=
  ((S9d_track J H φ P hS u v huv).2.2.2.2.2 _).mpr ⟨t, ht, rfl⟩

theorem S9A_disj (hS : IsSubdivisionVia J H φ P) (e : H.lineGraph ↪g G) (d : V) {u v w x : W}
    (huv : J.Adj u v) (hwx : J.Adj w x) (hne : s(u, v) ≠ s(w, x)) (y : V)
    (hy1 : y ∈ S9A_R H e d φ P u v) (hy2 : y ∈ S9A_R H e d φ P w x) : False := by
  obtain ⟨t, ht, hab, rfl⟩ := S9A_R_edge hS e d huv y hy1
  obtain ⟨t', ht', hab', h⟩ := S9A_R_edge hS e d hwx _ hy2
  have hE := congrArg Subtype.val (e.injective h)
  simp only at hE
  set a := (P u v).getD t (φ u)
  set b := (P u v).getD (t + 1) (φ u)
  have hma : a ∈ P w x := by
    have : a ∈ s((P w x).getD t' (φ w), (P w x).getD (t' + 1) (φ w)) := by rw [← hE]; simp
    rcases Sym2.mem_iff.mp this with h3 | h3 <;> rw [h3]
    · exact S9A_mem_track hS hwx t' (by omega)
    · exact S9A_mem_track hS hwx (t' + 1) ht'
  have hmb : b ∈ P w x := by
    have : b ∈ s((P w x).getD t' (φ w), (P w x).getD (t' + 1) (φ w)) := by rw [← hE]; simp
    rcases Sym2.mem_iff.mp this with h3 | h3 <;> rw [h3]
    · exact S9A_mem_track hS hwx t' (by omega)
    · exact S9A_mem_track hS hwx (t' + 1) ht'
  obtain ⟨ha1, ha2⟩ := S9A_common hS huv hwx hne a (S9A_mem_track hS huv t (by omega)) hma
  obtain ⟨hb1, hb2⟩ := S9A_common hS huv hwx hne b (S9A_mem_track hS huv (t + 1) ht) hmb
  exact hne (S9A_sym hS.1 a b hab.ne ha1 hb1 ha2 hb2)

theorem S9A_nonadj (hS : IsSubdivisionVia J H φ P) (e : H.lineGraph ↪g G) (d : V) {u v w x : W}
    (huv : J.Adj u v) (hwx : J.Adj w x) (h1 : u ≠ w) (h2 : u ≠ x) (h3 : v ≠ w) (h4 : v ≠ x)
    (y : V) (hy : y ∈ S9A_R H e d φ P u v) (z : V) (hz : z ∈ S9A_R H e d φ P w x) :
    ¬ G.Adj y z := by
  obtain ⟨t, ht, hab, rfl⟩ := S9A_R_edge hS e d huv y hy
  obtain ⟨t', ht', hab', rfl⟩ := S9A_R_edge hS e d hwx z hz
  rw [S9s_lg_adj]
  rintro ⟨-, c, hc1, hc2⟩
  simp only at hc1 hc2
  have hne : s(u, v) ≠ s(w, x) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h5, -⟩ | ⟨h5, -⟩
    · exact h1 h5
    · exact h2 h5
  have hm1 : c ∈ P u v := by
    rcases Sym2.mem_iff.mp hc1 with h5 | h5 <;> rw [h5]
    · exact S9A_mem_track hS huv t (by omega)
    · exact S9A_mem_track hS huv (t + 1) ht
  have hm2 : c ∈ P w x := by
    rcases Sym2.mem_iff.mp hc2 with h5 | h5 <;> rw [h5]
    · exact S9A_mem_track hS hwx t' (by omega)
    · exact S9A_mem_track hS hwx (t' + 1) ht'
  obtain ⟨hA, hB⟩ := S9A_common hS huv hwx hne c hm1 hm2
  rcases hA with rfl | rfl <;> rcases hB with h5 | h5 <;> have h6 := hS.1 h5 <;> simp_all

theorem S9A_R_rev (hS : IsSubdivisionVia J H φ P) (e : H.lineGraph ↪g G) (d : V) {u v : W}
    (huv : J.Adj u v) : S9A_R H e d φ P v u = (S9A_R H e d φ P u v).reverse := by
  have hrev : P v u = (P u v).reverse := (hS.2.1 u v huv).2.2.2.1
  obtain ⟨-, -, hl, -, -, -⟩ := S9d_track J H φ P hS u v huv
  apply List.ext_getElem
  · simp [S9A_R_len, hrev]
  · intro t h1 h2
    rw [List.getElem_reverse]
    simp only [S9A_R_len, hrev, List.length_reverse] at h1 h2
    simp only [S9A_R, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    congr 1
    rw [hrev, List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_reverse, List.getElem_reverse, List.getD_eq_getElem _ _ (by omega),
      List.getD_eq_getElem _ _ (by omega), Sym2.eq_swap]
    congr 2 <;> omega

theorem S9A_head (hS : IsSubdivisionVia J H φ P) (e : H.lineGraph ↪g G) (d : V) {u v : W}
    (huv : J.Adj u v) : (S9A_R H e d φ P u v).head? =
      some (S9A_gV H e d s((P u v).getD 0 (φ u), (P u v).getD 1 (φ u))) := by
  obtain ⟨-, -, hl, -, -, -⟩ := S9d_track J H φ P hS u v huv
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [S9A_R_len]; omega)]
  simp [S9A_R]

theorem S9A_shared (hS : IsSubdivisionVia J H φ P) (e : H.lineGraph ↪g G) (d : V) {u v w : W}
    (huv : J.Adj u v) (huw : J.Adj u w) (hvw : v ≠ w) (y : V) (hy : y ∈ S9A_R H e d φ P u v)
    (z : V) (hz : z ∈ S9A_R H e d φ P u w) :
    (G.Adj y z ↔ (S9A_R H e d φ P u v).head? = some y ∧ (S9A_R H e d φ P u w).head? = some z) := by
  have hne : s(u, v) ≠ s(u, w) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨-, h5⟩ | ⟨h5, h6⟩
    · exact hvw h5
    · exact huv.ne h6.symm
  obtain ⟨hi1, hadj1, hl1, h01, -, -⟩ := S9d_track J H φ P hS u v huv
  obtain ⟨hi2, hadj2, hl2, h02, -, -⟩ := S9d_track J H φ P hS u w huw
  rw [S9A_head hS e d huv, S9A_head hS e d huw]
  constructor
  · intro hadj
    obtain ⟨t, ht, hab, rfl⟩ := S9A_R_edge hS e d huv y hy
    obtain ⟨t', ht', hab', rfl⟩ := S9A_R_edge hS e d huw z hz
    rw [S9s_lg_adj] at hadj
    obtain ⟨-, c, hc1, hc2⟩ := hadj
    simp only at hc1 hc2
    have hm1 : c ∈ P u v := by
      rcases Sym2.mem_iff.mp hc1 with h5 | h5 <;> rw [h5]
      · exact S9A_mem_track hS huv t (by omega)
      · exact S9A_mem_track hS huv (t + 1) ht
    have hm2 : c ∈ P u w := by
      rcases Sym2.mem_iff.mp hc2 with h5 | h5 <;> rw [h5]
      · exact S9A_mem_track hS huw t' (by omega)
      · exact S9A_mem_track hS huw (t' + 1) ht'
    obtain ⟨hA, hB⟩ := S9A_common hS huv huw hne c hm1 hm2
    have hc : c = φ u := by
      rcases hA with h5 | h5
      · exact h5
      rcases hB with h6 | h6
      · exact h6
      · exact absurd (hS.1 (h5.symm.trans h6)) hvw
    have ht0 : t = 0 := by
      rcases Sym2.mem_iff.mp hc1 with h5 | h5
      · exact hi1 t 0 (by omega) (by omega) (by rw [← h5, hc, h01])
      · have := hi1 (t + 1) 0 ht (by omega) (by rw [← h5, hc, h01]); omega
    have ht0' : t' = 0 := by
      rcases Sym2.mem_iff.mp hc2 with h5 | h5
      · exact hi2 t' 0 (by omega) (by omega) (by rw [← h5, hc, h02])
      · have := hi2 (t' + 1) 0 ht' (by omega) (by rw [← h5, hc, h02]); omega
    subst ht0 ht0'
    exact ⟨by rw [S9A_gV_eq e d _ hab], by rw [S9A_gV_eq e d _ hab']⟩
  · rintro ⟨hy', hz'⟩
    simp only [Option.some.injEq] at hy' hz'
    subst hy' hz'
    have e1 := S9A_gV_eq e d s((P u v).getD 0 (φ u), (P u v).getD 1 (φ u)) (hadj1 0 (by omega))
    have e2 := S9A_gV_eq e d s((P u w).getD 0 (φ u), (P u w).getD 1 (φ u)) (hadj2 0 (by omega))
    rw [e1, e2, S9s_lg_adj]
    refine ⟨fun h => ?_, φ u, ?_, ?_⟩
    rotate_left
    · exact Sym2.mem_iff.mpr (Or.inl h01.symm)
    · exact Sym2.mem_iff.mpr (Or.inl h02.symm)
    apply S9A_disj hS e d huv huw hne _ hy
    rw [e1, h, ← e2]; exact hz

theorem S9A_parity (hS : IsSubdivisionVia J H φ P) (e : H.lineGraph ↪g G) (d : V)
    (col : H.Coloring (Fin 2)) :
    ∃ cj : W → ZMod 2, ∀ u v, J.Adj u v →
      cj u + cj v = ((S9A_R H e d φ P u v).length : ZMod 2) := by
  refine ⟨fun u => ((col (φ u)).val : ZMod 2), fun u v huv => ?_⟩
  obtain ⟨-, hadj, hl, h0, hL, -⟩ := S9d_track J H φ P hS u v huv
  have hp := S9d_parity H col (fun t => (P u v).getD t (φ u)) _ hadj ((P u v).length - 1)
    (by omega)
  simp only [hL, h0] at hp
  rw [S9A_R_len, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
  have ha := (col (φ u)).isLt
  have hb := (col (φ v)).isLt
  rw [Fin.ext_iff, Nat.even_iff] at hp
  by_cases hc : (col (φ v)).val = (col (φ u)).val
  · have := hp.mp hc; omega
  · have : ¬ ((P u v).length - 1) % 2 = 0 := fun h => hc (hp.mpr h)
    omega

theorem S9A_isApp (hS : IsSubdivisionVia J H φ P) (e : H.lineGraph ↪g G) (d : V)
    (col : H.Coloring (Fin 2)) : SPGT.IsAppearance J G (S9A_R H e d φ P) := by
  refine ⟨fun u v huv => ⟨?_, S9A_R_rev hS e d huv⟩, ?_, ?_, ?_, S9A_parity hS e d col⟩
  · obtain ⟨hi, hadj, hl, -, -, -⟩ := S9d_track J H φ P hS u v huv
    exact S9A_path e d _ _ hi hadj hl
  · intro u v w x huv hwx hne y hy hy'
    exact S9A_disj hS e d huv hwx hne y hy hy'
  · intro u v w x huv hwx h1 h2 h3 h4 y hy z hz
    exact S9A_nonadj hS e d huv hwx h1 h2 h3 h4 y hy z hz
  · intro u v w huv huw hvw y hy z hz
    exact S9A_shared hS e d huv huw hvw y hy z hz

end bridge

theorem S9A_lg_emb {α β : Type*} {A : SimpleGraph α} {B : SimpleGraph β} (ψ : α → β)
    (hψ : Function.Injective ψ) (hadj : ∀ a b, A.Adj a b → B.Adj (ψ a) (ψ b)) :
    Nonempty (A.lineGraph ↪g B.lineGraph) := by
  have hmem : ∀ x : Sym2 α, x ∈ A.edgeSet → Sym2.map ψ x ∈ B.edgeSet := by
    intro x
    induction x using Sym2.ind with
    | h a b => intro h; simpa using hadj a b h
  let f : A.edgeSet → B.edgeSet := fun x => ⟨Sym2.map ψ x, hmem x x.2⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact Sym2.map.injective hψ (congrArg Subtype.val h)
  refine ⟨⟨⟨f, hf⟩, ?_⟩⟩
  intro x y
  simp only [Function.Embedding.coeFn_mk, SimpleGraph.lineGraph_adj_iff_exists]
  rw [hf.ne_iff]
  apply and_congr_right; intro _
  constructor
  · rintro ⟨w, h1, h2⟩
    simp only [f, Sym2.mem_map] at h1 h2
    obtain ⟨a, ha, rfl⟩ := h1
    obtain ⟨b, hb, hab⟩ := h2
    rw [hψ hab] at hb
    exact ⟨a, ha, hb⟩
  · rintro ⟨w, h1, h2⟩
    exact ⟨ψ w, Sym2.mem_map.mpr ⟨w, h1, rfl⟩, Sym2.mem_map.mpr ⟨w, h2, rfl⟩⟩



open StrongPerfectGraph.LineGraph

namespace S58qF

theorem mem_tel {U : Type*} (p : List U) (e : Sym2 U) :
    e ∈ trackEdgeList p ↔ ∃ (i : ℕ) (h : i + 1 < p.length), e = s(p[i], p[i + 1]) := by
  unfold trackEdgeList
  rw [List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    simp only [List.length_zip, List.length_tail] at hi
    refine ⟨i, by omega, ?_⟩
    simp [List.getElem_zip]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(p[i], p[i + 1]), ?_, rfl⟩
    apply List.mem_iff_getElem.mpr
    refine ⟨i, by simp; omega, ?_⟩
    simp [List.getElem_zip]

theorem mem_tel_rev {U : Type*} (p : List U) (e : Sym2 U) :
    e ∈ trackEdgeList p.reverse ↔ e ∈ trackEdgeList p := by
  rw [mem_tel, mem_tel]
  simp only [List.length_reverse, List.getElem_reverse]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨p.length - 1 - (i + 1), by omega, ?_⟩
    rw [Sym2.eq_swap]; congr 2 <;> congr 1 <;> omega
  · rintro ⟨i, hi, rfl⟩
    refine ⟨p.length - 1 - (i + 1), by omega, ?_⟩
    rw [Sym2.eq_swap]; congr 2 <;> congr 1 <;> omega

theorem mem_of_tel {U : Type*} {p : List U} {a b : U} (h : s(a, b) ∈ trackEdgeList p) :
    a ∈ p ∧ b ∈ p := by
  obtain ⟨i, hi, he⟩ := (mem_tel p _).1 h
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨List.getElem_mem _, List.getElem_mem _⟩
  · exact ⟨List.getElem_mem _, List.getElem_mem _⟩

theorem mem_tail_dropLast {U : Type*} (p : List U) (z : U) :
    z ∈ p.tail.dropLast ↔ ∃ (i : ℕ) (h : i + 1 < p.length), 0 < i ∧ p[i] = z := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_dropLast, List.length_tail] at hi
    refine ⟨i + 1, by omega, by omega, ?_⟩
    simp
  · rintro ⟨i, hi, h0, rfl⟩
    refine ⟨i - 1, by simp; omega, ?_⟩
    simp only [List.getElem_dropLast, List.getElem_tail]
    congr 1; omega


theorem deg3 {W : Type*} [Fintype W] (J : SimpleGraph W) (hJ : IsThreeConnected J) (w : W) :
    ∃ a b c, J.Adj w a ∧ J.Adj w b ∧ J.Adj w c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  let N : Finset W := Finset.univ.filter (J.Adj w)
  by_cases hN : 2 < N.card
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hN
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
    exact ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
  · exfalso
    have hc := hJ.1
    rw [Nat.card_eq_fintype_card] at hc
    have hcard : (insert w N).card < Fintype.card W := by
      have := Finset.card_insert_le w N; omega
    obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := insert w N) (t := Finset.univ) (by simpa using hcard)
    rw [Finset.mem_insert, not_or] at hz
    have hS : ((N : Set W)).ncard ≤ 2 := by rw [Set.ncard_coe_finset]; omega
    have hconn := hJ.2 _ hS
    have hw : w ∈ ((N : Set W))ᶜ := by simp [N]
    have hz' : z ∈ ((N : Set W))ᶜ := by simpa using hz.2
    obtain ⟨p⟩ := hconn.preconnected ⟨w, hw⟩ ⟨z, hz'⟩
    cases p with
    | nil => exact hz.1 rfl
    | @cons _ v _ h _ =>
      rw [SimpleGraph.comap_adj] at h
      have := v.2
      simp only [Set.mem_compl_iff, Finset.mem_coe, N, Finset.mem_filter, Finset.mem_univ,
        true_and] at this
      exact this (by simpa using h)

section
variable {W U : Type*} {J : SimpleGraph W} {H : SimpleGraph U} {φ : W → U} {P : W → W → List U}
  (hS : IsSubdivisionVia J H φ P)
include hS

theorem int_of_mem {u v : W} (huv : J.Adj u v) {z : U} (hz : z ∈ P u v) (hr : z ∉ Set.range φ) :
    z ∈ (P u v).tail.dropLast := by
  obtain ⟨hnd, hadj, hl, h0, hL, -⟩ := S9d_track J H φ P hS u v huv
  have hp := hS.2.1 u v huv
  rw [S9b_interior_iff _ hp.1.2.1 hl (φ u) (φ v) hp.2.1 hp.2.2.1]
  exact ⟨hz, fun h => hr ⟨u, h.symm⟩, fun h => hr ⟨v, h.symm⟩⟩

theorem int_not_range {u v : W} (huv : J.Adj u v) {z : U} (hz : z ∈ (P u v).tail.dropLast) :
    z ∉ Set.range φ := (hS.2.1 u v huv).2.2.2.2 z hz


theorem int_edge {u v : W} (huv : J.Adj u v) {z b : U} (hz : z ∈ (P u v).tail.dropLast)
    (hzb : H.Adj z b) : s(z, b) ∈ trackEdgeList (P u v) := by
  obtain ⟨w, x, hwx, he⟩ := hS.2.2.2.2 z b hzb
  have hzw := (mem_of_tel he).1
  by_cases hs : s(u, v) = s(w, x)
  · rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1 h2; exact he
    · subst h1 h2; rw [(hS.2.1 u v huv).2.2.2.1] at he; exact (mem_tel_rev _ _).1 he
  · exact absurd hzw (hS.2.2.1 u v w x huv hwx hs z hz)

theorem int_nonbranch {u v : W} (huv : J.Adj u v) {z : U} (hz : z ∈ (P u v).tail.dropLast) :
    ¬ IsBranchVertex H z := by
  classical
  rintro ⟨s, hs3, hsadj⟩
  have hnd := (hS.2.1 u v huv).1.2.1
  obtain ⟨k, hk, hk0, rfl⟩ := (mem_tail_dropLast _ _).1 hz
  set p := P u v with hp
  have hsub : s ⊆ {p[k + 1], p[k - 1]} := by
    intro b hb
    have he := int_edge hS huv hz (hsadj b hb)
    obtain ⟨i, hi, he⟩ := (mem_tel p _).1 he
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : k = i := (hnd.getElem_inj_iff).mp h1
      subst this; exact Or.inl h2
    · have : k = i + 1 := (hnd.getElem_inj_iff).mp h1
      subst this; right; simp only [h2, Nat.add_sub_cancel]
  have := Finset.card_le_card hsub
  have := Finset.card_insert_le (p[k + 1]) {p[k - 1]}
  simp at this
  omega

theorem second_inj {w a b : W} (ha : J.Adj w a) (hb : J.Adj w b)
    (h : (P w a).getD 1 (φ w) = (P w b).getD 1 (φ w)) : a = b := by
  by_contra hab
  obtain ⟨-, -, hla, -, hLa, hmema⟩ := S9d_track J H φ P hS w a ha
  obtain ⟨-, -, hlb, -, hLb, hmemb⟩ := S9d_track J H φ P hS w b hb
  have hne : s(w, a) ≠ s(w, b) := by
    intro h'; rcases Sym2.eq_iff.mp h' with ⟨-, h2⟩ | ⟨h1, h2⟩
    · exact hab h2
    · exact ha.ne h2.symm
  set z := (P w a).getD 1 (φ w)
  have hza : z ∈ P w a := (hmema z).2 ⟨1, by omega, rfl⟩
  have hzb : z ∈ P w b := (hmemb z).2 ⟨1, by omega, h.symm⟩
  by_cases h2a : (P w a).length = 2
  · have hz : z = φ a := by rw [← hLa, h2a]
    by_cases h2b : (P w b).length = 2
    · have hz' : z = φ b := by rw [h, ← hLb, h2b]
      exact hab (hS.1 (hz.symm.trans hz'))
    · have hint : z ∈ (P w b).tail.dropLast := by
        rw [mem_tail_dropLast]
        refine ⟨1, by omega, by omega, ?_⟩
        rw [h]; exact (List.getD_eq_getElem _ _ (by omega)).symm
      exact int_not_range hS hb hint ⟨a, hz.symm⟩
  · have hint : z ∈ (P w a).tail.dropLast := by
      rw [mem_tail_dropLast]
      refine ⟨1, by omega, by omega, ?_⟩
      exact (List.getD_eq_getElem _ _ (by omega)).symm
    exact hS.2.2.1 w a w b ha hb hne z hint hzb

theorem phi_branch [Fintype W] (hJ : IsThreeConnected J) (w : W) : IsBranchVertex H (φ w) := by
  classical
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := deg3 J hJ w
  let g : W → U := fun x => (P w x).getD 1 (φ w)
  have hadj : ∀ x, J.Adj w x → H.Adj (φ w) (g x) := by
    intro x hx
    obtain ⟨-, hadj, hl, h0, -, -⟩ := S9d_track J H φ P hS w x hx
    have := hadj 0 (by omega)
    rwa [h0] at this
  refine ⟨{g a, g b, g c}, ?_, ?_⟩
  · rw [Finset.card_eq_three.mpr ⟨g a, g b, g c, fun h => hab (second_inj hS ha hb h),
      fun h => hac (second_inj hS ha hc h), fun h => hbc (second_inj hS hb hc h), rfl⟩]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hadj a ha
    · exact hadj b hb
    · exact hadj c hc


theorem branch_track [Fintype W] (hJ : IsThreeConnected J) {B : List U} (hB : IsBranch H B)
    (hlen : 4 ≤ B.length) :
    ∃ u v, J.Adj u v ∧ B.head? = some (φ u) ∧ B.getLast? = some (φ v) ∧
      B.length = (P u v).length := by
  obtain ⟨⟨hne, hnd, hch⟩, hint, hmax⟩ := hB
  have hadjB : ∀ i (h : i + 1 < B.length), H.Adj B[i] B[i + 1] :=
    fun i h => List.isChain_iff_getElem.mp hch i h
  have hintB : ∀ i (h : i < B.length), 0 < i → i + 1 < B.length → ¬ IsBranchVertex H B[i] :=
    fun i h h0 h1 => hint _ ((mem_tail_dropLast _ _).2 ⟨i, h1, h0, rfl⟩)
  obtain ⟨u, v, huv, he0⟩ := hS.2.2.2.2 _ _ (hadjB 0 (by omega))
  have hall : ∀ i (h : i + 1 < B.length), s(B[i], B[i + 1]) ∈ trackEdgeList (P u v) := by
    intro i
    induction i with
    | zero => intro h; exact he0
    | succ i ih =>
      intro h
      have hprev := ih (by omega)
      have hm : B[i + 1] ∈ P u v := (mem_of_tel hprev).2
      have hr : B[i + 1] ∉ Set.range φ := by
        rintro ⟨c, hc⟩
        exact hintB (i + 1) (by omega) (by omega) (by omega) (hc ▸ phi_branch hS hJ c)
      exact int_edge hS huv (int_of_mem hS huv hm hr) (hadjB (i + 1) h)
  have hmemB : ∀ z ∈ B, z ∈ P u v := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    by_cases hk1 : k + 1 < B.length
    · exact (mem_of_tel (hall k hk1)).1
    · have := (mem_of_tel (hall (k - 1) (by omega))).2
      have e : k - 1 + 1 = k := by omega
      simp only [e] at this
      exact this
  have hTE : trackEdges B ⊆ trackEdges (P u v) := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := (mem_tel B e).1 he
    exact hall i hi
  have hPB := hmax (P u v) (hS.2.1 u v huv).1 (fun z hz => int_nonbranch hS huv hz) hmemB hTE
  have hndP := (hS.2.1 u v huv).1.2.1
  have hL : B.length = (P u v).length :=
    le_antisymm (hnd.subperm hmemB).length_le (hndP.subperm hPB).length_le
  have hb1 : B.head? = some B[0] := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem]
  have hb2 : B.getLast? = some B[B.length - 1] := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem]
  have h12 : B[0] ≠ B[B.length - 1] := by
    intro h; have := (hnd.getElem_inj_iff).mp h; omega
  have hend : ∀ c, φ c ∈ P u v → φ c = B[0] ∨ φ c = B[B.length - 1] := by
    intro c hc
    by_contra hcon
    rw [not_or] at hcon
    have hin : φ c ∈ B.tail.dropLast :=
      (S9b_interior_iff B hnd (by omega) _ _ hb1 hb2 _).2 ⟨hPB _ hc, hcon.1, hcon.2⟩
    exact hint _ hin (phi_branch hS hJ c)
  obtain ⟨hnd', -, hl2, h0, hLst, hmemP⟩ := S9d_track J H φ P hS u v huv
  have hu := hend u ((hmemP _).2 ⟨0, by omega, h0⟩)
  have hv := hend v ((hmemP _).2 ⟨_, by omega, hLst⟩)
  have huv' : φ u ≠ φ v := fun h => huv.ne (hS.1 h)
  rcases hu with hu | hu
  · have hv' : φ v = B[B.length - 1] := hv.resolve_left (fun h => huv' (hu.trans h.symm))
    exact ⟨u, v, huv, by rw [hb1, hu], by rw [hb2, hv'], hL⟩
  · have hv' : φ v = B[0] := hv.resolve_right (fun h => huv' (hu.trans h.symm))
    refine ⟨v, u, huv.symm, by rw [hb1, hv'], by rw [hb2, hu], ?_⟩
    rw [(hS.2.1 u v huv).2.2.2.1, List.length_reverse, hL]

theorem appN_bound {V : Type*} [Finite V] {G : SimpleGraph V} (e : H.lineGraph ↪g G) (x : V) (c : W)
    (hsub : {f : H.edgeSet | f.1 ∈ H.incidenceSet (φ c) ∧ ¬ G.Adj x (e f)}.Subsingleton) :
    {y | y ∈ SPGT.appN J (S9A_R H e x φ P) c ∧ ¬ G.Adj x y}.ncard ≤ 1 := by
  have key : ∀ y, y ∈ SPGT.appN J (S9A_R H e x φ P) c → ¬ G.Adj x y →
      ∃ f : H.edgeSet, f.1 ∈ H.incidenceSet (φ c) ∧ ¬ G.Adj x (e f) ∧ e f = y := by
    rintro y ⟨w, hcw, hy⟩ hxy
    rw [S9A_head hS e x hcw] at hy
    obtain ⟨-, hadj, hl, h0, -, -⟩ := S9d_track J H φ P hS c w hcw
    have ha := hadj 0 (by omega)
    rw [h0] at ha
    rw [h0] at hy
    have hm : s(φ c, (P c w).getD (0 + 1) (φ c)) ∈ H.edgeSet := ha
    rw [S9A_gV_eq e x _ hm] at hy
    have hy' := Option.some.inj hy
    refine ⟨⟨_, hm⟩, ⟨hm, Sym2.mem_mk_left _ _⟩, ?_, hy'⟩
    rw [hy']; exact hxy
  apply (Set.ncard_le_one_iff_subsingleton).2
  rintro y1 ⟨hy1, hx1⟩ y2 ⟨hy2, hx2⟩
  obtain ⟨f1, hf1, hn1, rfl⟩ := key y1 hy1 hx1
  obtain ⟨f2, hf2, hn2, rfl⟩ := key y2 hy2 hx2
  rw [hsub ⟨hf1, hn1⟩ ⟨hf2, hn2⟩]

end
end S58qF

open S58qF in
theorem overshadowed_rungs_pf {W V U : Type*} [Fintype W] [Fintype V] [Fintype U]
    (G : SimpleGraph V) (J : SimpleGraph W) (hJ : StrongPerfectGraph.LineGraph.IsThreeConnected J)
    (H : SimpleGraph U) (hsub : StrongPerfectGraph.LineGraph.IsSubdivision J H) (hbip : H.IsBipartite)
    (e : H.lineGraph ↪g G) (hov : StrongPerfectGraph.LineGraph.IsOvershadowed H G e) :
    ∃ R : W → W → List V, SPGT.IsAppearance J G R ∧ SPGT.IsOvershadowed J G R := by
  classical
  obtain ⟨φ, P, hS⟩ := hsub
  obtain ⟨col⟩ := hbip
  obtain ⟨B, hB, hodd, h3, b₁, b₂, hb1, hb2, x, hs1, hs2⟩ := hov
  obtain ⟨c₁, c₂, hc, hh, hl, hlen⟩ := branch_track hS hJ hB (by omega)
  rw [hh] at hb1
  rw [hl] at hb2
  cases Option.some.inj hb1
  cases Option.some.inj hb2
  refine ⟨S9A_R H e x φ P, S9A_isApp hS e x col, c₁, c₂, hc, ?_, ?_, x,
    appN_bound hS e x c₁ hs1, appN_bound hS e x c₂ hs2⟩
  · rw [S9A_R_len, ← hlen]; exact hodd
  · rw [S9A_R_len, ← hlen]; exact h3



section
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace S58hB

noncomputable def ord {W : Type*} [Fintype W] (w : W) : ℕ := (Fintype.equivFin W w : ℕ)

theorem ord_inj {W : Type*} [Fintype W] : Function.Injective (ord (W := W)) :=
  fun _ _ h => (Fintype.equivFin W).injective (Fin.ext h)

noncomputable def pos {W V : Type*} [Fintype W] (R : W → W → List V) (u v : W) (t : ℕ) :
    W ⊕ (W × W × ℕ) :=
  if t = 0 then Sum.inl u else if (R u v).length ≤ t then Sum.inl v
  else if ord u < ord v then Sum.inr (u, v, t) else Sum.inr (v, u, (R u v).length - t)

theorem pos_zero {W V : Type*} [Fintype W] (R : W → W → List V) (u v : W) :
    pos R u v 0 = Sum.inl u := by simp [pos]

theorem pos_ge {W V : Type*} [Fintype W] (R : W → W → List V) (u v : W) (t : ℕ)
    (h0 : t ≠ 0) (h : (R u v).length ≤ t) : pos R u v t = Sum.inl v := by
  simp [pos, h0, h]

theorem pos_lt {W V : Type*} [Fintype W] (R : W → W → List V) (u v : W) (t : ℕ)
    (h0 : t ≠ 0) (h : t < (R u v).length) (ho : ord u < ord v) : pos R u v t = Sum.inr (u, v, t) := by
  simp [pos, h0, Nat.not_le.mpr h, ho]

theorem pos_gt {W V : Type*} [Fintype W] (R : W → W → List V) (u v : W) (t : ℕ)
    (h0 : t ≠ 0) (h : t < (R u v).length) (ho : ¬ ord u < ord v) :
    pos R u v t = Sum.inr (v, u, (R u v).length - t) := by
  simp [pos, h0, Nat.not_le.mpr h, ho]

def Valid {W V : Type*} [Fintype W] (J : SimpleGraph W) (R : W → W → List V) :
    W ⊕ (W × W × ℕ) → Prop
  | Sum.inl _ => True
  | Sum.inr (u, v, t) => J.Adj u v ∧ ord u < ord v ∧ 0 < t ∧ t < (R u v).length

section
variable {W V : Type*} [Fintype W] (J : SimpleGraph W) (R : W → W → List V)
  (hrev : ∀ u v, J.Adj u v → R v u = (R u v).reverse) (hne0 : ∀ u v, J.Adj u v → R u v ≠ [])

include hrev in
theorem len_symm {u v : W} (huv : J.Adj u v) : (R v u).length = (R u v).length := by
  rw [hrev u v huv, List.length_reverse]

theorem ord_ne {u v : W} (huv : J.Adj u v) : ord u ≠ ord v := fun h => huv.ne (ord_inj h)

include hrev in
theorem pos_valid {u v : W} (huv : J.Adj u v) (t : ℕ) : Valid J R (pos R u v t) := by
  have hL := len_symm J R hrev huv
  have hne := ord_ne J huv
  by_cases h0 : t = 0
  · rw [h0, pos_zero]; trivial
  by_cases hl : (R u v).length ≤ t
  · rw [pos_ge R u v t h0 hl]; trivial
  by_cases ho : ord u < ord v
  · rw [pos_lt R u v t h0 (by omega) ho]; exact ⟨huv, ho, by omega, by omega⟩
  · rw [pos_gt R u v t h0 (by omega) ho]; exact ⟨huv.symm, by omega, by omega, by omega⟩

theorem pos_inj {u v : W} (huv : J.Adj u v) {t t' : ℕ} (ht : t ≤ (R u v).length)
    (ht' : t' ≤ (R u v).length) (h : pos R u v t = pos R u v t') : t = t' := by
  have hne : u ≠ v := huv.ne
  unfold pos at h
  by_cases h0 : t = 0 <;> by_cases h0' : t' = 0 <;>
    by_cases hl : (R u v).length ≤ t <;> by_cases hl' : (R u v).length ≤ t' <;>
    by_cases ho : ord u < ord v <;> simp [h0, h0', hl, hl', ho] at h <;>
    first | omega | exact absurd h hne | exact absurd h.symm hne

include hrev hne0 in
theorem pos_rev {u v : W} (huv : J.Adj u v) {t : ℕ} (ht : t ≤ (R u v).length) :
    pos R v u t = pos R u v ((R u v).length - t) := by
  have hL := len_symm J R hrev huv
  have hne := ord_ne J huv
  have h1 : 1 ≤ (R u v).length := List.length_pos_iff.mpr (hne0 u v huv)
  by_cases ht0 : t = 0
  · subst ht0; rw [pos_zero, Nat.sub_zero, pos_ge R u v _ (by omega) le_rfl]
  by_cases htL : (R u v).length ≤ t
  · have : t = (R u v).length := by omega
    subst this; rw [Nat.sub_self, pos_zero, pos_ge R v u _ ht0 (by omega)]
  by_cases ho : ord v < ord u
  · rw [pos_lt R v u t ht0 (by omega) ho, pos_gt R u v _ (by omega) (by omega) (by omega)]
    congr 3; omega
  · rw [pos_gt R v u t ht0 (by omega) ho, pos_lt R u v _ (by omega) (by omega) (by omega), hL]

include hrev in
theorem pos_interior {u v w x : W} (huv : J.Adj u v) (hwx : J.Adj w x) {t t' : ℕ}
    (h0 : 0 < t) (hL : t < (R u v).length) (ht' : t' ≤ (R w x).length)
    (h : pos R u v t = pos R w x t') :
    (w = u ∧ x = v ∧ t' = t) ∨ (w = v ∧ x = u ∧ t' = (R u v).length - t) := by
  have hne1 := ord_ne J huv
  have hne2 := ord_ne J hwx
  have hL1 := len_symm J R hrev huv
  have hL2 := len_symm J R hrev hwx
  by_cases h0' : t' = 0
  · subst h0'; rw [pos_zero] at h
    by_cases ho : ord u < ord v
    · rw [pos_lt R u v t (by omega) hL ho] at h; cases h
    · rw [pos_gt R u v t (by omega) hL ho] at h; cases h
  by_cases hl' : (R w x).length ≤ t'
  · rw [pos_ge R w x t' h0' hl'] at h
    by_cases ho : ord u < ord v
    · rw [pos_lt R u v t (by omega) hL ho] at h; cases h
    · rw [pos_gt R u v t (by omega) hL ho] at h; cases h
  have hlt' : t' < (R w x).length := by omega
  by_cases ho : ord u < ord v <;> by_cases ho' : ord w < ord x
  · rw [pos_lt R u v t (by omega) hL ho, pos_lt R w x t' h0' hlt' ho'] at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact Or.inl ⟨rfl, rfl, rfl⟩
  · rw [pos_lt R u v t (by omega) hL ho, pos_gt R w x t' h0' hlt' ho'] at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h3⟩ := h; right; refine ⟨rfl, rfl, ?_⟩; omega
  · rw [pos_gt R u v t (by omega) hL ho, pos_lt R w x t' h0' hlt' ho'] at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h3⟩ := h; right; refine ⟨rfl, rfl, ?_⟩; omega
  · rw [pos_gt R u v t (by omega) hL ho, pos_gt R w x t' h0' hlt' ho'] at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h3⟩ := h; left; refine ⟨rfl, rfl, ?_⟩; omega

include hne0 in
theorem pos_inl {u v : W} (huv : J.Adj u v) {t : ℕ} (ht : t ≤ (R u v).length) (z : W) :
    pos R u v t = Sum.inl z ↔ (t = 0 ∧ z = u) ∨ (t = (R u v).length ∧ z = v) := by
  by_cases h0 : t = 0
  · subst h0; rw [pos_zero]; simp only [Sum.inl.injEq, true_and]
    constructor
    · intro h; exact Or.inl h.symm
    · rintro (h | ⟨h1, h2⟩)
      · exact h.symm
      · exfalso; exact hne0 u v huv (List.eq_nil_of_length_eq_zero h1.symm)
  by_cases hl : (R u v).length ≤ t
  · rw [pos_ge R u v t h0 hl]; simp only [Sum.inl.injEq, h0, false_and, false_or]
    constructor
    · intro h; exact ⟨by omega, h.symm⟩
    · rintro ⟨-, h⟩; exact h.symm
  by_cases ho : ord u < ord v
  · rw [pos_lt R u v t h0 (by omega) ho]; simp; omega
  · rw [pos_gt R u v t h0 (by omega) ho]; simp; omega

end

theorem mem_tel {U : Type*} (p : List U) (e : Sym2 U) :
    e ∈ trackEdgeList p ↔ ∃ (i : ℕ) (h : i + 1 < p.length), e = s(p[i], p[i + 1]) := by
  unfold trackEdgeList
  rw [List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    simp only [List.length_zip, List.length_tail] at hi
    refine ⟨i, by omega, ?_⟩
    simp [List.getElem_zip]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(p[i], p[i + 1]), ?_, rfl⟩
    apply List.mem_iff_getElem.mpr
    refine ⟨i, by simp; omega, ?_⟩
    simp [List.getElem_zip]

theorem tel_length {U : Type*} (p : List U) : (trackEdgeList p).length = p.length - 1 := by
  simp [trackEdgeList]

theorem tel_getElem {U : Type*} (p : List U) (i : ℕ) (h : i < (trackEdgeList p).length) :
    (trackEdgeList p)[i] = s(p[i]'(by rw [tel_length] at h; omega), p[i + 1]'(by rw [tel_length] at h; omega)) := by
  simp [trackEdgeList, List.getElem_zip]

theorem mem_tail_dropLast {U : Type*} (p : List U) (z : U) :
    z ∈ p.tail.dropLast ↔ ∃ (i : ℕ) (h : i + 1 < p.length), 0 < i ∧ p[i] = z := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_dropLast, List.length_tail] at hi
    refine ⟨i + 1, by omega, by omega, ?_⟩
    simp
  · rintro ⟨i, hi, h0, rfl⟩
    refine ⟨i - 1, by simp; omega, ?_⟩
    simp only [List.getElem_dropLast, List.getElem_tail]
    congr 1; omega

section
variable {W V : Type*} [Fintype W] (J : SimpleGraph W) (R : W → W → List V)
  (hrev : ∀ u v, J.Adj u v → R v u = (R u v).reverse) (hne0 : ∀ u v, J.Adj u v → R u v ≠ [])

abbrev UU := {z : W ⊕ (W × W × ℕ) // Valid J R z}

open Classical in
noncomputable def PP (u v : W) : List (UU J R) :=
  if h : J.Adj u v then (List.range ((R u v).length + 1)).map
    (fun t => ⟨pos R u v t, pos_valid J R hrev h t⟩) else []

def phi (w : W) : UU J R := ⟨Sum.inl w, trivial⟩

def HH : SimpleGraph (UU J R) := SimpleGraph.fromRel (fun a b => ∃ u v t, J.Adj u v ∧
  t < (R u v).length ∧ a.1 = pos R u v t ∧ b.1 = pos R u v (t + 1))

theorem PP_length {u v : W} (huv : J.Adj u v) : (PP J R hrev u v).length = (R u v).length + 1 := by
  simp [PP, huv]

theorem PP_get {u v : W} (huv : J.Adj u v) (t : ℕ) (ht : t < (PP J R hrev u v).length) :
    ((PP J R hrev u v)[t]).1 = pos R u v t := by
  simp [PP, huv]

theorem PP_mem {u v : W} (huv : J.Adj u v) (z : UU J R) :
    z ∈ PP J R hrev u v ↔ ∃ t, t ≤ (R u v).length ∧ z.1 = pos R u v t := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [PP_length J R hrev huv] at hi
    exact ⟨i, by omega, PP_get J R hrev huv i _⟩
  · rintro ⟨t, ht, hz⟩
    refine ⟨t, by rw [PP_length J R hrev huv]; omega, ?_⟩
    apply Subtype.ext; rw [PP_get J R hrev huv]; exact hz.symm

theorem HH_adj_pos {u v : W} (huv : J.Adj u v) (t : ℕ) (ht : t < (R u v).length) :
    (HH J R).Adj ⟨pos R u v t, pos_valid J R hrev huv t⟩ ⟨pos R u v (t + 1), pos_valid J R hrev huv (t + 1)⟩ := by
  rw [HH, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨u, v, t, huv, ht, rfl, rfl⟩⟩
  intro h
  have := pos_inj J R huv (t := t) (t' := t + 1) (by omega) (by omega) (congrArg Subtype.val h)
  omega

include hne0 in
theorem subdiv : IsSubdivisionVia J (HH J R) (phi J R) (PP J R hrev) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b h; have := congrArg Subtype.val h; simpa [phi] using this
  · intro u v huv
    have hL := PP_length J R hrev huv
    have h1 : 1 ≤ (R u v).length := List.length_pos_iff.mpr (hne0 u v huv)
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro h; rw [h] at hL; simp at hL
    · rw [List.nodup_iff_injective_getElem]
      intro i j hij
      simp only at hij
      have := congrArg Subtype.val hij
      rw [PP_get J R hrev huv, PP_get J R hrev huv] at this
      have hi : (i : ℕ) < (R u v).length + 1 := hL ▸ i.2
      have hj : (j : ℕ) < (R u v).length + 1 := hL ▸ j.2
      exact Fin.ext (pos_inj J R huv (by omega) (by omega) this)
    · rw [List.isChain_iff_getElem]
      intro i hi
      rw [hL] at hi
      have e1 : (PP J R hrev u v)[i] = ⟨pos R u v i, pos_valid J R hrev huv i⟩ :=
        Subtype.ext (PP_get J R hrev huv i _)
      have e2 : (PP J R hrev u v)[i + 1] = ⟨pos R u v (i + 1), pos_valid J R hrev huv (i + 1)⟩ :=
        Subtype.ext (PP_get J R hrev huv (i + 1) _)
      rw [e1, e2]; exact HH_adj_pos J R hrev huv i (by omega)
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      congr 1; apply Subtype.ext; rw [PP_get J R hrev huv]; simp [pos_zero, phi]
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      congr 1; apply Subtype.ext; rw [PP_get J R hrev huv]; simp only [phi]
      rw [hL, Nat.add_sub_cancel, pos_ge R u v _ (by omega) le_rfl]
    · apply List.ext_getElem
      · rw [List.length_reverse, hL, PP_length J R hrev huv.symm, len_symm J R hrev huv]
      · intro i h1' h2'
        rw [List.getElem_reverse]
        apply Subtype.ext
        rw [PP_get J R hrev huv.symm, PP_get J R hrev huv]
        rw [PP_length J R hrev huv.symm, len_symm J R hrev huv] at h1'
        rw [pos_rev J R hrev hne0 huv (by omega), hL, Nat.add_sub_cancel]
    · intro z hz hzr
      obtain ⟨i, hi, h0, rfl⟩ := (mem_tail_dropLast _ _).mp hz
      obtain ⟨w, hw⟩ := hzr
      rw [hL] at hi
      have := congrArg Subtype.val hw
      rw [PP_get J R hrev huv] at this
      simp only [phi] at this
      rcases (pos_inl J R hne0 huv (by omega) w).mp this.symm with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  · intro u v w x huv hwx hne z hz hz'
    obtain ⟨i, hi, h0, rfl⟩ := (mem_tail_dropLast _ _).mp hz
    rw [PP_length J R hrev huv] at hi
    obtain ⟨t', ht', heq⟩ := (PP_mem J R hrev hwx _).mp hz'
    rw [PP_get J R hrev huv] at heq
    rcases pos_interior J R hrev huv hwx h0 (by omega) ht' heq with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · exact hne rfl
    · exact hne Sym2.eq_swap
  · rintro ⟨z, hz⟩
    rcases z with w | ⟨u, v, t⟩
    · exact Or.inl ⟨w, rfl⟩
    · obtain ⟨huv, ho, h0, hL⟩ := hz
      right; refine ⟨u, v, huv, (PP_mem J R hrev huv _).mpr ⟨t, by omega, ?_⟩⟩
      simp only; rw [pos_lt R u v t (by omega) hL ho]
  · intro a b hab
    rw [HH, SimpleGraph.fromRel_adj] at hab
    obtain ⟨-, ⟨u, v, t, huv, ht, ha, hb⟩ | ⟨u, v, t, huv, ht, hb, ha⟩⟩ := hab
    · refine ⟨u, v, huv, ?_⟩
      show _ ∈ trackEdgeList _
      rw [mem_tel]
      refine ⟨t, by rw [PP_length J R hrev huv]; omega, ?_⟩
      congr 1
      · apply Subtype.ext; rw [PP_get J R hrev huv]; exact ha
      · apply Subtype.ext; rw [PP_get J R hrev huv]; exact hb
    · refine ⟨u, v, huv, ?_⟩
      show _ ∈ trackEdgeList _
      rw [mem_tel]
      refine ⟨t, by rw [PP_length J R hrev huv]; omega, ?_⟩
      rw [Sym2.eq_swap]
      congr 1
      · apply Subtype.ext; rw [PP_get J R hrev huv]; exact hb
      · apply Subtype.ext; rw [PP_get J R hrev huv]; exact ha

end

section
variable {W V : Type*} [Fintype W] (J : SimpleGraph W) (R : W → W → List V)
  (hrev : ∀ u v, J.Adj u v → R v u = (R u v).reverse) (hne0 : ∀ u v, J.Adj u v → R u v ≠ [])

def colU (col0 : W → ZMod 2) (z : W ⊕ (W × W × ℕ)) : ZMod 2 :=
  match z with
  | Sum.inl w => col0 w
  | Sum.inr (u, _, t) => col0 u + t

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

include hrev in
theorem colU_pos (col0 : W → ZMod 2)
    (hc : ∀ u v, J.Adj u v → col0 u + col0 v = ((R u v).length : ZMod 2))
    {u v : W} (huv : J.Adj u v) {t : ℕ} (ht : t ≤ (R u v).length) :
    colU col0 (pos R u v t) = col0 u + t := by
  have hcv : col0 v = ((R u v).length : ZMod 2) + col0 u := by
    have := hc u v huv
    linear_combination this - zmod2_add_self (col0 u)
  have hL := len_symm J R hrev huv
  have hne := ord_ne J huv
  by_cases h0 : t = 0
  · subst h0; simp [pos_zero, colU]
  by_cases hl : (R u v).length ≤ t
  · rw [pos_ge R u v t h0 hl]
    have : t = (R u v).length := by omega
    subst this; simp only [colU]; rw [hcv]; ring
  by_cases ho : ord u < ord v
  · rw [pos_lt R u v t h0 (by omega) ho]; rfl
  · rw [pos_gt R u v t h0 (by omega) ho]; simp only [colU]
    rw [hcv, Nat.cast_sub (by omega)]
    linear_combination zmod2_add_self ((R u v).length : ZMod 2) - zmod2_add_self (t : ZMod 2)

include hrev in
theorem colU_proper (col0 : W → ZMod 2)
    (hc : ∀ u v, J.Adj u v → col0 u + col0 v = ((R u v).length : ZMod 2))
    (a b : UU J R) (hab : (HH J R).Adj a b) : colU col0 a.1 ≠ colU col0 b.1 := by
  rw [HH, SimpleGraph.fromRel_adj] at hab
  have key : ∀ u v t, J.Adj u v → t < (R u v).length →
      colU col0 (pos R u v t) ≠ colU col0 (pos R u v (t + 1)) := by
    intro u v t huv ht
    rw [colU_pos J R hrev col0 hc huv (by omega), colU_pos J R hrev col0 hc huv (by omega)]
    push_cast
    intro h
    have : (1 : ZMod 2) = 0 := by linear_combination -h
    exact absurd this (by decide)
  obtain ⟨-, ⟨u, v, t, huv, ht, ha, hb⟩ | ⟨u, v, t, huv, ht, hb, ha⟩⟩ := hab
  · rw [ha, hb]; exact key u v t huv ht
  · rw [ha, hb]; exact (key u v t huv ht).symm


noncomputable def Ends (u v : W) (t : ℕ) : Sym2 (W ⊕ (W × W × ℕ)) := s(pos R u v t, pos R u v (t + 1))

include hrev hne0 in
theorem Ends_flip {u v : W} (huv : J.Adj u v) {t : ℕ} (ht : t < (R u v).length) :
    Ends R v u ((R u v).length - 1 - t) = Ends R u v t ∧
      (R v u)[(R u v).length - 1 - t]? = (R u v)[t]? := by
  constructor
  · unfold Ends
    rw [pos_rev J R hrev hne0 huv (by omega), pos_rev J R hrev hne0 huv (by omega), Sym2.eq_swap]
    congr 2 <;> omega
  · rw [hrev u v huv, List.getElem?_reverse (by omega)]; congr 1; omega

include hrev hne0 in
theorem Ends_eq {u v w x : W} (huv : J.Adj u v) (hwx : J.Adj w x) {t t' : ℕ}
    (ht : t < (R u v).length) (ht' : t' < (R w x).length)
    (h : Ends R u v t = Ends R w x t') :
    (w = u ∧ x = v ∧ t' = t) ∨ (w = v ∧ x = u ∧ t' = (R u v).length - 1 - t) := by
  have hL := len_symm J R hrev huv
  have hint : ∀ s, 0 < s → s < (R u v).length → ∀ s', s' ≤ (R w x).length →
      pos R u v s = pos R w x s' →
      (w = u ∧ x = v ∧ s' = s) ∨ (w = v ∧ x = u ∧ s' = (R u v).length - s) :=
    fun s h0 hs s' hs' hh => pos_interior J R hrev huv hwx h0 hs hs' hh
  unfold Ends at h
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases h0 : 0 < t
    · rcases hint t h0 ht t' (by omega) h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, h3⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exfalso; subst h3
        rw [pos_rev J R hrev hne0 huv (by omega)] at h2
        have := pos_inj J R huv (by omega) (by omega) h2; omega
    · have ht0 : t = 0 := by omega
      subst ht0
      by_cases h1L : 1 < (R u v).length
      · rcases hint 1 one_pos h1L (t' + 1) (by omega) h2 with ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl, h3⟩
        · exact Or.inl ⟨rfl, rfl, by omega⟩
        · exfalso
          rw [pos_rev J R hrev hne0 huv (by omega)] at h1
          have := pos_inj J R huv (by omega) (by omega) h1; omega
      · have hL1 : (R u v).length = 1 := by omega
        rw [pos_zero] at h1
        rcases (pos_inl J R hne0 hwx (by omega) u).mp h1.symm with ⟨h3, rfl⟩ | ⟨h3, -⟩
        · subst h3
          rw [pos_ge R u v 1 one_ne_zero (by omega)] at h2
          rcases (pos_inl J R hne0 hwx (by omega) v).mp h2.symm with ⟨h4, -⟩ | ⟨-, rfl⟩
          · omega
          · exact Or.inl ⟨rfl, rfl, rfl⟩
        · omega
  · -- reversed matching
    by_cases h0 : 0 < t
    · rcases hint t h0 ht (t' + 1) (by omega) h1 with ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl, h3⟩
      · exfalso
        have := pos_inj J R huv (t := t + 1) (t' := t') (by omega) (by omega) (by rw [h2])
        omega
      · right; refine ⟨rfl, rfl, by omega⟩
    · have ht0 : t = 0 := by omega
      subst ht0
      rw [pos_zero] at h1
      rcases (pos_inl J R hne0 hwx (by omega) u).mp h1.symm with ⟨h3, -⟩ | ⟨h3, hux⟩
      · omega
      · have h2' : pos R u v 1 = pos R w x t' := by simpa using h2
        by_cases h1L : 1 < (R u v).length
        · rcases pos_interior J R hrev huv hwx (t := 1) (t' := t') one_pos h1L (by omega) h2'
            with ⟨-, hxv, -⟩ | ⟨hwv, -, h4⟩
          · exact absurd (hux.trans hxv) huv.ne
          · right; refine ⟨hwv, hux.symm, by omega⟩
        · have hL1 : (R u v).length = 1 := by omega
          rw [pos_ge R u v 1 one_ne_zero (by omega)] at h2'
          rcases (pos_inl J R hne0 hwx (by omega) v).mp h2'.symm with ⟨h4, hvw⟩ | ⟨h4, hvx⟩
          · right; refine ⟨hvw.symm, hux.symm, by omega⟩
          · exact absurd (hux.trans hvx.symm) huv.ne

end

section
variable {W V : Type*} [Fintype W] (J : SimpleGraph W) (R : W → W → List V)
  (hrev : ∀ u v, J.Adj u v → R v u = (R u v).reverse) (hne0 : ∀ u v, J.Adj u v → R u v ≠ [])

include hrev hne0 in
theorem orient {u v : W} (huv : J.Adj u v) {t : ℕ} (ht : t < (R u v).length) (c : W)
    (hc : c = u ∨ c = v) : ∃ v₁ t₁, J.Adj c v₁ ∧ t₁ < (R c v₁).length ∧
      Ends R c v₁ t₁ = Ends R u v t ∧ (R c v₁)[t₁]? = (R u v)[t]? ∧ s(c, v₁) = s(u, v) := by
  rcases hc with h | h <;> rw [h]
  · exact ⟨v, t, huv, ht, rfl, rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := Ends_flip J R hrev hne0 huv ht
    refine ⟨u, (R u v).length - 1 - t, huv.symm, ?_, h1, h2, Sym2.eq_swap⟩
    rw [len_symm J R hrev huv]; omega

include hrev in
theorem mem_Ends_inl {u v : W} (huv : J.Adj u v) {t : ℕ} (ht : t < (R u v).length)
    (z : W ⊕ (W × W × ℕ)) (hz : z ∈ Ends R u v t) (w x : W) (hwx : J.Adj w x) {t' : ℕ}
    (ht' : t' < (R w x).length) (hz' : z ∈ Ends R w x t') (hne : s(u, v) ≠ s(w, x)) :
    ∃ c, z = Sum.inl c ∧ (c = u ∨ c = v) ∧ (c = w ∨ c = x) := by
  have key : ∀ s, s ≤ (R u v).length → z = pos R u v s → ∀ s', s' ≤ (R w x).length →
      z = pos R w x s' → ∃ c, z = Sum.inl c ∧ (c = u ∨ c = v) ∧ (c = w ∨ c = x) := by
    intro s hs hzs s' hs' hzs'
    by_cases hint : 0 < s ∧ s < (R u v).length
    · exfalso
      rcases pos_interior J R hrev huv hwx hint.1 hint.2 hs' (hzs.symm.trans hzs') with
        ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
      · exact hne rfl
      · exact hne Sym2.eq_swap
    · have : s = 0 ∨ s = (R u v).length := by omega
      have hz1 : ∃ c, z = Sum.inl c ∧ (c = u ∨ c = v) := by
        rcases this with rfl | rfl
        · exact ⟨u, by rw [hzs, pos_zero], Or.inl rfl⟩
        · by_cases h0 : (R u v).length = 0
          · exact ⟨u, by rw [hzs, h0, pos_zero], Or.inl rfl⟩
          · exact ⟨v, by rw [hzs, pos_ge R u v _ h0 le_rfl], Or.inr rfl⟩
      obtain ⟨c, rfl, hc⟩ := hz1
      have h2 : pos R w x s' = Sum.inl c := hzs'.symm
      by_cases h0' : s' = 0
      · subst h0'; rw [pos_zero] at h2; cases h2; exact ⟨w, rfl, hc, Or.inl rfl⟩
      by_cases hl' : (R w x).length ≤ s'
      · rw [pos_ge R w x s' h0' hl'] at h2; cases h2; exact ⟨x, rfl, hc, Or.inr rfl⟩
      · by_cases ho : ord w < ord x
        · rw [pos_lt R w x s' h0' (by omega) ho] at h2; cases h2
        · rw [pos_gt R w x s' h0' (by omega) ho] at h2; cases h2
  unfold Ends at hz hz'
  rw [Sym2.mem_iff] at hz hz'
  rcases hz with h | h <;> rcases hz' with h' | h' <;>
    exact key _ (by omega) h _ (by omega) h'

end

section
variable {W V : Type*} [Fintype W] (J : SimpleGraph W) (G : SimpleGraph V) (R : W → W → List V)
  (hpath : ∀ u v, J.Adj u v → IsInducedPath G (R u v) ∧ R v u = (R u v).reverse)
  (hdisj : ∀ u v w x, J.Adj u v → J.Adj w x → s(u, v) ≠ s(w, x) → ∀ y ∈ R u v, y ∉ R w x)
  (hfar : ∀ u v w x, J.Adj u v → J.Adj w x → u ≠ w → u ≠ x → v ≠ w → v ≠ x →
    ∀ y ∈ R u v, ∀ z ∈ R w x, ¬ G.Adj y z)
  (hnear : ∀ u v w, J.Adj u v → J.Adj u w → v ≠ w → ∀ y ∈ R u v, ∀ z ∈ R u w,
    (G.Adj y z ↔ (R u v).head? = some y ∧ (R u w).head? = some z))

theorem hrevOf (hpath : ∀ u v, J.Adj u v → IsInducedPath G (R u v) ∧ R v u = (R u v).reverse) :
    ∀ u v, J.Adj u v → R v u = (R u v).reverse := fun u v h => (hpath u v h).2

theorem hne0Of (hpath : ∀ u v, J.Adj u v → IsInducedPath G (R u v) ∧ R v u = (R u v).reverse) :
    ∀ u v, J.Adj u v → R u v ≠ [] := fun u v h => (hpath u v h).1.1

include hpath in
theorem same_branch_adj {u v : W} (huv : J.Adj u v) {t t' : ℕ} (ht : t < (R u v).length)
    (ht' : t' < (R u v).length) {y y' : V} (hy : (R u v)[t]? = some y)
    (hy' : (R u v)[t']? = some y') :
    G.Adj y y' ↔ (Ends R u v t ≠ Ends R u v t' ∧
      ∃ z, z ∈ Ends R u v t ∧ z ∈ Ends R u v t') := by
  have hrev := hrevOf J G R hpath
  have hne0 := hne0Of J G R hpath
  have hP := (hpath u v huv).1
  rw [List.getElem?_eq_some_iff] at hy hy'
  obtain ⟨_, rfl⟩ := hy; obtain ⟨_, rfl⟩ := hy'
  have hadj : G.Adj (R u v)[t] (R u v)[t'] ↔ (t + 1 = t' ∨ t' + 1 = t) := hP.2.2 ⟨t, ht⟩ ⟨t', ht'⟩
  rw [hadj]
  have hEq : Ends R u v t = Ends R u v t' ↔ t = t' := by
    constructor
    · intro h
      rcases Ends_eq J R hrev hne0 huv huv ht ht' h with ⟨-, -, h'⟩ | ⟨h', -, -⟩
      · exact h'.symm
      · exact absurd h' huv.ne
    · rintro rfl; rfl
  have hcom : (∃ z, z ∈ Ends R u v t ∧ z ∈ Ends R u v t') ↔
      (t = t' ∨ t = t' + 1 ∨ t + 1 = t' ∨ t + 1 = t' + 1) := by
    unfold Ends
    simp only [Sym2.mem_iff]
    constructor
    · rintro ⟨z, h1, h2⟩
      rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;>
        have := pos_inj J R huv (by omega) (by omega) h2 <;> omega
    · rintro (h | h | h | h)
      · exact ⟨_, Or.inl rfl, Or.inl (by rw [h])⟩
      · exact ⟨_, Or.inl rfl, Or.inr (by rw [h])⟩
      · exact ⟨_, Or.inr rfl, Or.inl (by rw [h])⟩
      · exact ⟨_, Or.inr rfl, Or.inr (by rw [h])⟩
  rw [hcom, Ne, hEq]
  omega

include hpath hdisj hfar hnear in
theorem edge_adj {u v w x : W} (huv : J.Adj u v) (hwx : J.Adj w x) {t t' : ℕ}
    (ht : t < (R u v).length) (ht' : t' < (R w x).length) {y y' : V}
    (hy : (R u v)[t]? = some y) (hy' : (R w x)[t']? = some y') :
    G.Adj y y' ↔ (Ends R u v t ≠ Ends R w x t' ∧
      ∃ z, z ∈ Ends R u v t ∧ z ∈ Ends R w x t') := by
  have hrev := hrevOf J G R hpath
  have hne0 := hne0Of J G R hpath
  by_cases hs : s(u, v) = s(w, x)
  · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact same_branch_adj J G R hpath huv ht ht' hy hy'
    · obtain ⟨h1, h2⟩ := Ends_flip J R hrev hne0 hwx ht'
      rw [← h1]
      rw [← h2] at hy'
      have hl := len_symm J R hrev hwx
      exact same_branch_adj J G R hpath huv ht (by omega) hy hy'
  · -- different branches
    have hEne : Ends R u v t ≠ Ends R w x t' := by
      intro h
      rcases Ends_eq J R hrev hne0 huv hwx ht ht' h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
      · exact hs rfl
      · exact hs Sym2.eq_swap
    have hyR : y ∈ R u v := List.mem_of_getElem? hy
    have hyR' : y' ∈ R w x := List.mem_of_getElem? hy'
    by_cases hcv : ∃ c, (c = u ∨ c = v) ∧ (c = w ∨ c = x)
    · obtain ⟨c, hc1, hc2⟩ := hcv
      obtain ⟨v₁, t₁, hcv₁, ht₁, hE₁, hR₁, hs₁⟩ := orient J R hrev hne0 huv ht c hc1
      obtain ⟨v₂, t₂, hcv₂, ht₂, hE₂, hR₂, hs₂⟩ := orient J R hrev hne0 hwx ht' c hc2
      rw [← hE₁, ← hE₂]
      rw [← hR₁] at hy; rw [← hR₂] at hy'
      have hv12 : v₁ ≠ v₂ := by
        rintro rfl; exact hs (hs₁.symm.trans hs₂)
      have hy1 : y ∈ R c v₁ := List.mem_of_getElem? hy
      have hy2 : y' ∈ R c v₂ := List.mem_of_getElem? hy'
      rw [hnear c v₁ v₂ hcv₁ hcv₂ hv12 y hy1 y' hy2]
      have hhead : ∀ v₀ t₀ y₀, J.Adj c v₀ → (R c v₀)[t₀]? = some y₀ →
          ((R c v₀).head? = some y₀ ↔ t₀ = 0) := by
        intro v₀ t₀ y₀ hcv₀ hy₀
        have hnd := (hpath c v₀ hcv₀).1.2.1
        rw [List.head?_eq_getElem?]
        constructor
        · intro h
          rw [List.getElem?_eq_some_iff] at h hy₀
          obtain ⟨h0, e0⟩ := h; obtain ⟨h1, e1⟩ := hy₀
          exact ((List.Nodup.getElem_inj_iff hnd).mp (e0.trans e1.symm)).symm
        · rintro rfl; exact hy₀
      rw [hhead v₁ t₁ y hcv₁ hy, hhead v₂ t₂ y' hcv₂ hy']
      have hmemc : ∀ v₀ t₀, J.Adj c v₀ → t₀ < (R c v₀).length →
          (Sum.inl c ∈ Ends R c v₀ t₀ ↔ t₀ = 0) := by
        intro v₀ t₀ hcv₀ ht₀
        have hne := hcv₀.ne
        have e1 : pos R c v₀ t₀ = Sum.inl c ↔ t₀ = 0 := by
          rw [pos_inl J R hne0 hcv₀ (by omega)]
          constructor
          · rintro (⟨h, -⟩ | ⟨-, h⟩)
            · exact h
            · exact absurd h hne
          · intro h; exact Or.inl ⟨h, rfl⟩
        have e2 : pos R c v₀ (t₀ + 1) = Sum.inl c ↔ False := by
          rw [pos_inl J R hne0 hcv₀ (by omega)]
          constructor
          · rintro (⟨h, -⟩ | ⟨-, h⟩)
            · omega
            · exact hne h
          · intro h; exact h.elim
        unfold Ends; rw [Sym2.mem_iff]
        rw [show (Sum.inl c = pos R c v₀ t₀) ↔ (pos R c v₀ t₀ = Sum.inl c) from eq_comm,
          show (Sum.inl c = pos R c v₀ (t₀ + 1)) ↔ (pos R c v₀ (t₀ + 1) = Sum.inl c) from eq_comm,
          e1, e2, or_false]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨by rw [hE₁, hE₂]; exact hEne, Sum.inl c, (hmemc v₁ t₁ hcv₁ ht₁).mpr h1,
          (hmemc v₂ t₂ hcv₂ ht₂).mpr h2⟩
      · rintro ⟨-, z, hz1, hz2⟩
        have hs12 : s(c, v₁) ≠ s(c, v₂) := by
          intro h; rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨-, h⟩
          · exact hv12 h
          · exact hcv₁.ne h.symm
        obtain ⟨c', rfl, hc1', hc2'⟩ := mem_Ends_inl J R hrev hcv₁ ht₁ z hz1 c v₂ hcv₂ ht₂ hz2 hs12
        have hcc : c' = c := by
          rcases hc1' with h | h
          · exact h
          · rcases hc2' with h' | h'
            · exact h'
            · exact absurd (h.symm.trans h') hv12
        subst hcc
        exact ⟨(hmemc v₁ t₁ hcv₁ ht₁).mp hz1, (hmemc v₂ t₂ hcv₂ ht₂).mp hz2⟩
    · push Not at hcv
      have hfar' : ¬ G.Adj y y' := hfar u v w x huv hwx (hcv u (Or.inl rfl)).1
        (hcv u (Or.inl rfl)).2 (hcv v (Or.inr rfl)).1 (hcv v (Or.inr rfl)).2 y hyR y' hyR'
      simp only [hfar', false_iff, not_and, not_exists]
      intro _ z hz1 hz2
      obtain ⟨c, -, hc1, hc2⟩ := mem_Ends_inl J R hrev huv ht z hz1 w x hwx ht' hz2 hs
      have := hcv c hc1
      rcases hc2 with h | h
      · exact this.1 h
      · exact this.2 h

end

section
variable {W V : Type*} [Fintype W] (J : SimpleGraph W) (G : SimpleGraph V) (R : W → W → List V)
  (hpath : ∀ u v, J.Adj u v → IsInducedPath G (R u v) ∧ R v u = (R u v).reverse)
  (hdisj : ∀ u v w x, J.Adj u v → J.Adj w x → s(u, v) ≠ s(w, x) → ∀ y ∈ R u v, y ∉ R w x)

include hpath in
theorem rep_unique {u v w x : W} (huv : J.Adj u v) (hwx : J.Adj w x) {t t' : ℕ}
    (ht : t < (R u v).length) (ht' : t' < (R w x).length) (h : Ends R u v t = Ends R w x t') :
    (R u v)[t]? = (R w x)[t']? := by
  have hrev := hrevOf J G R hpath
  have hne0 := hne0Of J G R hpath
  rcases Ends_eq J R hrev hne0 huv hwx ht ht' h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rfl
  · exact (Ends_flip J R hrev hne0 huv ht).2.symm

include hpath hdisj in
theorem rep_inj {u v w x : W} (huv : J.Adj u v) (hwx : J.Adj w x) {t t' : ℕ}
    (ht : t < (R u v).length) (ht' : t' < (R w x).length) {y : V}
    (hy : (R u v)[t]? = some y) (hy' : (R w x)[t']? = some y) : Ends R u v t = Ends R w x t' := by
  have hrev := hrevOf J G R hpath
  have hne0 := hne0Of J G R hpath
  have hs : s(u, v) = s(w, x) := by
    by_contra hne
    exact hdisj u v w x huv hwx hne y (List.mem_of_getElem? hy) (List.mem_of_getElem? hy')
  have nd : ∀ a b, J.Adj a b → ∀ i j : ℕ, (R a b)[i]? = some y → (R a b)[j]? = some y → i = j := by
    intro a b hab i j hi hj
    rw [List.getElem?_eq_some_iff] at hi hj
    obtain ⟨hi1, e1⟩ := hi; obtain ⟨hj1, e2⟩ := hj
    exact (List.Nodup.getElem_inj_iff (hpath a b hab).1.2.1).mp (e1.trans e2.symm)
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [nd u v huv t t' hy hy']
  · obtain ⟨h1, h2⟩ := Ends_flip J R hrev hne0 huv ht
    rw [← h1, nd v u hwx t' _ hy' (h2.trans hy)]

theorem memN_head (hdisj : ∀ u v w x, J.Adj u v → J.Adj w x → s(u, v) ≠ s(w, x) → ∀ y ∈ R u v, y ∉ R w x)
    {u v : W} (huv : J.Adj u v) {y : V} (hy : y ∈ R u v) (hN : y ∈ appN J R u) :
    (R u v).head? = some y := by
  obtain ⟨w, huw, hh⟩ := hN
  by_cases hvw : v = w
  · subst hvw; exact hh
  · exfalso
    have hne : s(u, v) ≠ s(u, w) := by
      intro he
      rcases Sym2.eq_iff.mp he with ⟨-, h⟩ | ⟨h, -⟩
      · exact hvw h
      · exact huw.ne h
    exact hdisj u v u w huv huw hne y hy (List.mem_of_head? hh)

include hpath in
theorem head_appN {u v : W} (huv : J.Adj u v) {y : V} (hy : (R u v)[0]? = some y) :
    y ∈ appN J R u := ⟨v, huv, by rw [List.head?_eq_getElem?]; exact hy⟩

include hpath in
theorem last_appN {u v : W} (huv : J.Adj u v) {y : V}
    (hy : (R u v)[(R u v).length - 1]? = some y) : y ∈ appN J R v := by
  refine ⟨u, huv.symm, ?_⟩
  rw [(hpath u v huv).2, List.head?_reverse, List.getLast?_eq_getElem?]; exact hy


theorem track_to_path {U : Type*} (H : SimpleGraph U) (f : Sym2 U → V)
    (hA : ∀ a b c d, H.Adj a b → H.Adj c d →
      (G.Adj (f s(a, b)) (f s(c, d)) ↔ s(a, b) ≠ s(c, d) ∧ (a = c ∨ a = d ∨ b = c ∨ b = d)))
    (hB : ∀ a b c d, H.Adj a b → H.Adj c d → f s(a, b) = f s(c, d) → s(a, b) = s(c, d))
    (p : List U) (hp : IsTrack H p) (h2 : 2 ≤ p.length) :
    IsInducedPath G ((trackEdgeList p).map f) := by
  obtain ⟨-, hnd, hch⟩ := hp
  rw [List.isChain_iff_getElem] at hch
  have hlen : ((trackEdgeList p).map f).length = p.length - 1 := by
    rw [List.length_map, tel_length]
  have hget : ∀ i (hi : i < ((trackEdgeList p).map f).length),
      ((trackEdgeList p).map f)[i] = f s(p[i]'(by rw [hlen] at hi; omega),
        p[i + 1]'(by rw [hlen] at hi; omega)) := by
    intro i hi
    rw [List.getElem_map, tel_getElem]
  have hinj : ∀ i j (hi : i + 1 < p.length) (hj : j + 1 < p.length),
      s(p[i], p[i + 1]) = s(p[j], p[j + 1]) → i = j := by
    intro i j hi hj h
    rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact (List.Nodup.getElem_inj_iff hnd).mp h1
    · have e1 := (List.Nodup.getElem_inj_iff hnd).mp h1
      have e2 := (List.Nodup.getElem_inj_iff hnd).mp h2
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro h; have := congrArg List.length h; rw [hlen] at this; simp at this; omega
  · rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    simp only at hij
    rw [hget, hget] at hij
    have hi' : i + 1 < p.length := by rw [hlen] at hi; omega
    have hj' : j + 1 < p.length := by rw [hlen] at hj; omega
    exact Fin.ext (hinj i j hi' hj' (hB _ _ _ _ (hch i hi') (hch j hj') hij))
  · intro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [List.get_eq_getElem]
    rw [hget, hget]
    have hi' : i + 1 < p.length := by rw [hlen] at hi; omega
    have hj' : j + 1 < p.length := by rw [hlen] at hj; omega
    rw [hA _ _ _ _ (hch i hi') (hch j hj')]
    have hne : s(p[i], p[i + 1]) ≠ s(p[j], p[j + 1]) ↔ i ≠ j := by
      constructor
      · intro h e; subst e; exact h rfl
      · intro h e; exact h (hinj i j hi' hj' e)
    rw [hne]
    have g := fun a b (ha : a < p.length) (hb : b < p.length) =>
      (List.Nodup.getElem_inj_iff hnd (i := a) (hi := ha) (j := b) (hj := hb))
    rw [g, g, g, g]
    omega

end

theorem map_val_inj {α : Type*} {P : α → Prop} {e e' : Sym2 {a // P a}}
    (h : e.map Subtype.val = e'.map Subtype.val) : e = e' :=
  Sym2.map.injective Subtype.val_injective h

theorem mem_map_val {α : Type*} {P : α → Prop} (c : {a // P a}) (e : Sym2 {a // P a}) :
    c ∈ e ↔ c.1 ∈ e.map Subtype.val := by
  rw [Sym2.mem_map]
  constructor
  · intro h; exact ⟨c, h, rfl⟩
  · rintro ⟨a, ha, h⟩; rwa [← Subtype.ext h]

section
variable {W V : Type*} [Fintype W] (J : SimpleGraph W) (G : SimpleGraph V) (R : W → W → List V)

def EdgeRep (e : Sym2 (UU J R)) (y : V) : Prop :=
  ∃ u v t, J.Adj u v ∧ t < (R u v).length ∧ e.map Subtype.val = Ends R u v t ∧ (R u v)[t]? = some y

variable (hpath : ∀ u v, J.Adj u v → IsInducedPath G (R u v) ∧ R v u = (R u v).reverse)
  (hdisj : ∀ u v w x, J.Adj u v → J.Adj w x → s(u, v) ≠ s(w, x) → ∀ y ∈ R u v, y ∉ R w x)
  (hfar : ∀ u v w x, J.Adj u v → J.Adj w x → u ≠ w → u ≠ x → v ≠ w → v ≠ x →
    ∀ y ∈ R u v, ∀ z ∈ R w x, ¬ G.Adj y z)
  (hnear : ∀ u v w, J.Adj u v → J.Adj u w → v ≠ w → ∀ y ∈ R u v, ∀ z ∈ R u w,
    (G.Adj y z ↔ (R u v).head? = some y ∧ (R u w).head? = some z))

theorem ed_rep {u v : W} (huv : J.Adj u v) {t : ℕ} (ht : t < (R u v).length)
    (hrev : ∀ u v, J.Adj u v → R v u = (R u v).reverse) :
    EdgeRep J R s(⟨pos R u v t, pos_valid J R hrev huv t⟩, ⟨pos R u v (t + 1), pos_valid J R hrev huv (t + 1)⟩)
      (R u v)[t] :=
  ⟨u, v, t, huv, ht, by simp [Ends], List.getElem?_eq_getElem ht⟩

theorem HH_rep (hrev : ∀ u v, J.Adj u v → R v u = (R u v).reverse) {a b : UU J R}
    (hab : (HH J R).Adj a b) : ∃ y, EdgeRep J R s(a, b) y := by
  rw [HH, SimpleGraph.fromRel_adj] at hab
  rcases hab.2 with ⟨u, v, t, huv, ht, ha, hb⟩ | ⟨u, v, t, huv, ht, hb, ha⟩
  · exact ⟨(R u v)[t], u, v, t, huv, ht, by simp [Ends, ha, hb], List.getElem?_eq_getElem ht⟩
  · exact ⟨(R u v)[t], u, v, t, huv, ht, by simp [Ends, ha, hb, Sym2.eq_swap],
      List.getElem?_eq_getElem ht⟩

theorem rep_edge (hrev : ∀ u v, J.Adj u v → R v u = (R u v).reverse) {e : Sym2 (UU J R)} {y : V}
    (h : EdgeRep J R e y) : e ∈ (HH J R).edgeSet := by
  obtain ⟨u, v, t, huv, ht, he, -⟩ := h
  have : e = s(⟨pos R u v t, pos_valid J R hrev huv t⟩, ⟨pos R u v (t + 1), pos_valid J R hrev huv (t + 1)⟩) :=
    map_val_inj (by rw [he]; simp [Ends])
  rw [this]; exact HH_adj_pos J R hrev huv t ht

theorem rep_app {e : Sym2 (UU J R)} {y : V} (h : EdgeRep J R e y) : y ∈ appVerts J R := by
  obtain ⟨u, v, t, huv, ht, -, hy⟩ := h
  exact ⟨u, v, huv, List.mem_of_getElem? hy⟩

include hpath in
theorem rep_uniq {e : Sym2 (UU J R)} {y y' : V} (h : EdgeRep J R e y) (h' : EdgeRep J R e y') :
    y = y' := by
  obtain ⟨u, v, t, huv, ht, he, hy⟩ := h
  obtain ⟨w, x, t', hwx, ht', he', hy'⟩ := h'
  have := rep_unique J G R hpath huv hwx ht ht' (he.symm.trans he')
  rw [hy, hy'] at this; exact Option.some_inj.mp this

include hpath hdisj in
theorem rep_inj' {e e' : Sym2 (UU J R)} {y : V} (h : EdgeRep J R e y) (h' : EdgeRep J R e' y) :
    e = e' := by
  obtain ⟨u, v, t, huv, ht, he, hy⟩ := h
  obtain ⟨w, x, t', hwx, ht', he', hy'⟩ := h'
  exact map_val_inj (by rw [he, he']; exact rep_inj J G R hpath hdisj huv hwx ht ht' hy hy')

theorem rep_exists (hrev : ∀ u v, J.Adj u v → R v u = (R u v).reverse) {y : V}
    (hy : y ∈ appVerts J R) : ∃ e, EdgeRep J R e y := by
  obtain ⟨u, v, huv, hm⟩ := hy
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hm
  exact ⟨_, ed_rep J R huv ht hrev⟩

include hpath hdisj hfar hnear in
theorem rep_adj {e e' : Sym2 (UU J R)} {y y' : V} (h : EdgeRep J R e y) (h' : EdgeRep J R e' y') :
    G.Adj y y' ↔ (e ≠ e' ∧ ∃ z, z ∈ e ∧ z ∈ e') := by
  obtain ⟨u, v, t, huv, ht, he, hy⟩ := h
  obtain ⟨w, x, t', hwx, ht', he', hy'⟩ := h'
  rw [edge_adj J G R hpath hdisj hfar hnear huv hwx ht ht' hy hy', ← he, ← he']
  apply and_congr
  · exact not_congr ⟨map_val_inj, fun h => by rw [h]⟩
  · constructor
    · rintro ⟨z, hz, hz'⟩
      obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hz
      exact ⟨a, ha, (mem_map_val a e').mpr hz'⟩
    · rintro ⟨z, hz, hz'⟩
      exact ⟨z.1, (mem_map_val z e).mp hz, (mem_map_val z e').mp hz'⟩

end
end S58hB

end


open StrongPerfectGraph.LineGraph

namespace S58qB

theorem pmap_val {α : Type*} {p : α → Prop} : ∀ (l : List α) (h : ∀ a ∈ l, p a),
    (l.pmap Subtype.mk h).map Subtype.val = l
  | [], _ => rfl
  | a :: l, h => by simp only [List.pmap, List.map_cons, pmap_val l]

theorem tel_map {α β : Type*} (f : α → β) : ∀ l : List α,
    trackEdgeList (l.map f) = (trackEdgeList l).map (Sym2.map f)
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have ih := tel_map f (b :: l)
    simp only [List.map_cons] at ih ⊢
    rw [S9b_tel_cons_cons, S9b_tel_cons_cons, ih]
    simp

theorem subdiv_iso {W U U' : Type*} {J : SimpleGraph W} {H : SimpleGraph U} {H' : SimpleGraph U'}
    {φ : W → U} {P : W → W → List U} (hS : IsSubdivisionVia J H φ P) (ι : H ≃g H') :
    IsSubdivisionVia J H' (fun w => ι (φ w)) (fun u v => (P u v).map ι) := by
  obtain ⟨hinj, htr, hdisj, hcov, hedge⟩ := hS
  have hii : Function.Injective ι := ι.injective
  refine ⟨fun a b h => hinj (hii h), fun u v huv => ?_, ?_, ?_, ?_⟩
  · obtain ⟨⟨hne, hnd, hch⟩, hh, hl, hr, hint⟩ := htr u v huv
    refine ⟨⟨by simpa using hne, hnd.map hii, ?_⟩, by simp [List.head?_map, hh],
      by simp [List.getLast?_map, hl], by simp only [hr, List.map_reverse], ?_⟩
    · exact List.isChain_map_of_isChain _ (fun a b h => ι.map_adj_iff.mpr h) hch
    · intro z hz
      rw [← List.map_tail, ← List.map_dropLast, List.mem_map] at hz
      obtain ⟨a, ha, rfl⟩ := hz
      rintro ⟨w, hw⟩
      exact hint a ha ⟨w, hii hw⟩
  · intro u v w x huv hwx hne z hz hz'
    rw [← List.map_tail, ← List.map_dropLast, List.mem_map] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    rw [List.mem_map] at hz'
    obtain ⟨b, hb, hba⟩ := hz'
    rw [hii hba] at hb
    exact hdisj u v w x huv hwx hne a ha hb
  · intro z
    rcases hcov (ι.symm z) with ⟨w, hw⟩ | ⟨u, v, huv, hm⟩
    · left; exact ⟨w, by simp [hw]⟩
    · right; exact ⟨u, v, huv, List.mem_map.2 ⟨_, hm, by simp⟩⟩
  · intro a b hab
    obtain ⟨u, v, huv, he⟩ := hedge (ι.symm a) (ι.symm b) (ι.symm.map_adj_iff.mpr hab)
    refine ⟨u, v, huv, ?_⟩
    show s(a, b) ∈ trackEdgeList ((P u v).map ι)
    rw [tel_map]
    exact List.mem_map.2 ⟨_, he, by simp⟩

theorem branch_iso {U U' : Type*} {H : SimpleGraph U} {H' : SimpleGraph U'} (ι : H ≃g H') {v : U}
    (h : IsBranchVertex H v) : IsBranchVertex H' (ι v) := by
  obtain ⟨s, hs, hadj⟩ := h
  refine ⟨s.map ι.toEquiv.toEmbedding, by simpa using hs, fun x hx => ?_⟩
  rw [Finset.mem_map] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  exact ι.map_adj_iff.mpr (hadj a ha)

theorem deg_pull {W U U' : Type*} {J : SimpleGraph W} {H : SimpleGraph U} {H' : SimpleGraph U'}
    (ι : H ≃g H') (h : IsDegenerateAppearance J H') : IsDegenerateAppearance J H := by
  rcases h with ⟨hK, a, b, c, d, hnd, ha, hb, hc, hd, h1, h2, h3, h4⟩ | ⟨hK, hK', ⟨κ⟩⟩
  · left
    refine ⟨hK, ι.symm a, ι.symm b, ι.symm c, ι.symm d, ?_, branch_iso ι.symm ha,
      branch_iso ι.symm hb, branch_iso ι.symm hc, branch_iso ι.symm hd,
      ι.symm.map_adj_iff.mpr h1, ι.symm.map_adj_iff.mpr h2, ι.symm.map_adj_iff.mpr h3,
      ι.symm.map_adj_iff.mpr h4⟩
    have := hnd.map ι.symm.injective
    simpa using this
  · exact Or.inr ⟨hK, hK', ⟨ι.trans κ⟩⟩

theorem k33_branch (v : Fin 3 ⊕ Fin 3) :
    IsBranchVertex (completeBipartiteGraph (Fin 3) (Fin 3)) v := by
  rcases v with i | i
  · exact ⟨{Sum.inr 0, Sum.inr 1, Sum.inr 2}, by decide, by simp⟩
  · exact ⟨{Sum.inl 0, Sum.inl 1, Sum.inl 2}, by decide, by simp⟩

section
open S58hB
variable {W V : Type*} [Fintype W] {J : SimpleGraph W} {R : W → W → List V}

theorem inl_pos {a u v : W} {t : ℕ} (h : Sum.inl a = pos R u v t) (ht : t < (R u v).length)
    (huv : u ≠ v) : t = 0 ∧ a = u := by
  by_cases h0 : t = 0
  · subst h0; rw [pos_zero] at h; exact ⟨rfl, Sum.inl.inj h⟩
  · by_cases ho : ord u < ord v
    · rw [pos_lt R u v t h0 ht ho] at h; exact absurd h (by simp)
    · rw [pos_gt R u v t h0 ht ho] at h; exact absurd h (by simp)

theorem inl_pos1 {b u v : W} {t : ℕ} (h : Sum.inl b = pos R u v (t + 1))
    (ht : t < (R u v).length) : t + 1 = (R u v).length ∧ b = v := by
  by_cases hl : t + 1 < (R u v).length
  · by_cases ho : ord u < ord v
    · rw [pos_lt R u v _ (by omega) hl ho] at h; exact absurd h (by simp)
    · rw [pos_gt R u v _ (by omega) hl ho] at h; exact absurd h (by simp)
  · rw [pos_ge R u v _ (by omega) (by omega)] at h; exact ⟨by omega, Sum.inl.inj h⟩

theorem HH_inl (hrev : ∀ u v, J.Adj u v → R v u = (R u v).reverse) {a b : W}
    (h : (HH J R).Adj (phi J R a) (phi J R b)) : (R a b).length = 1 := by
  rw [HH, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨u, v, t, huv, ht, h1, h2⟩ | ⟨u, v, t, huv, ht, h1, h2⟩
  · obtain ⟨rfl, rfl⟩ := inl_pos h1 ht huv.ne
    obtain ⟨hl, rfl⟩ := inl_pos1 h2 ht
    omega
  · obtain ⟨rfl, rfl⟩ := inl_pos h1 ht huv.ne
    obtain ⟨hl, rfl⟩ := inl_pos1 h2 ht
    rw [len_symm J R hrev huv]; omega

theorem branch_phi (hrev : ∀ u v, J.Adj u v → R v u = (R u v).reverse)
    (hne0 : ∀ u v, J.Adj u v → R u v ≠ []) (z : UU J R) (hz : IsBranchVertex (HH J R) z) :
    ∃ w, z = phi J R w := by
  have hS := subdiv J R hrev hne0
  rcases hS.2.2.2.1 z with ⟨w, hw⟩ | ⟨u, v, huv, hm⟩
  · exact ⟨w, hw.symm⟩
  · by_contra hcon
    have hr : z ∉ Set.range (phi J R) := by
      rintro ⟨w, hw⟩; exact hcon ⟨w, hw.symm⟩
    exact S58qF.int_nonbranch hS huv (S58qF.int_of_mem hS huv hm hr) hz

end

open S58hB in
theorem app_bridge {m : ℕ} {V : Type*} [Fintype V] (J : SimpleGraph (Fin m)) (G : SimpleGraph V)
    (R : Fin m → Fin m → List V) (hR : SPGT.IsAppearance J G R) (hnd : ¬ SPGT.IsDegenerateApp J R) :
    HasNondegenerateAppearance J G := by
  classical
  obtain ⟨hpath, hdisj, hfar, hnear, col0, hcol0⟩ := hR
  have hrev := hrevOf J G R hpath
  have hne0 := hne0Of J G R hpath
  have hfin : Finite (UU J R) := by
    let g : UU J R → Fin m ⊕ (Fin m × Fin m × Fin (Fintype.card V + 1)) := fun z =>
      Sum.map id (fun q => (q.1, q.2.1, (⟨min q.2.2 (Fintype.card V), by omega⟩ : Fin _))) z.1
    refine Finite.of_injective g ?_
    rintro ⟨w | ⟨u, v, t⟩, hz⟩ ⟨w' | ⟨u', v', t'⟩, hz'⟩ h
    · apply Subtype.ext; simpa [g] using h
    · simp [g] at h
    · simp [g] at h
    · apply Subtype.ext
      simp only [g, Sum.map_inr, id, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨huv, -, -, htL⟩ := hz
      obtain ⟨huv', -, -, htL'⟩ := hz'
      have l1 := (hpath u v huv).1.2.1.length_le_card
      have l2 := (hpath u' v' huv').1.2.1.length_le_card
      obtain ⟨rfl, rfl, h3⟩ := h
      have : t = t' := by
        rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)] at h3; exact h3
      show (Sum.inr (_, _, t) : Fin m ⊕ (Fin m × Fin m × ℕ)) = Sum.inr (_, _, t')
      rw [this]
  let _ : Fintype (UU J R) := Fintype.ofFinite _
  let ε : UU J R ≃ Fin (Fintype.card (UU J R)) := Fintype.equivFin _
  let H : SimpleGraph (Fin (Fintype.card (UU J R))) := (HH J R).map ε.toEmbedding
  let ι : HH J R ≃g H := SimpleGraph.Iso.map ε (HH J R)
  have hS := subdiv J R hrev hne0
  have hbip0 : (HH J R).IsBipartite := by
    have := (SimpleGraph.Coloring.mk (fun z : UU J R => colU col0 z.1)
      (fun {a b} hab => colU_proper J R hrev col0 hcol0 a b hab)).colorable
    simpa using this
  have hex : ∀ e : (HH J R).edgeSet, ∃ y, EdgeRep J R e.1 y := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h a b => exact HH_rep J R hrev he
  let f : (HH J R).edgeSet → V := fun e => Classical.choose (hex e)
  have hf : ∀ e, EdgeRep J R e.1 (f e) := fun e => Classical.choose_spec (hex e)
  have hinj : Function.Injective f := by
    intro e1 e2 h
    have h1 := hf e1
    rw [h] at h1
    exact Subtype.ext (rep_inj' J G R hpath hdisj h1 (hf e2))
  have hemb0 : Nonempty ((HH J R).lineGraph ↪g G) := by
    refine ⟨⟨⟨f, hinj⟩, ?_⟩⟩
    intro e1 e2
    simp only [Function.Embedding.coeFn_mk]
    rw [SimpleGraph.lineGraph_adj_iff_exists, rep_adj J G R hpath hdisj hfar hnear (hf e1) (hf e2),
      Ne, Ne, Subtype.ext_iff]
  obtain ⟨f2⟩ := S9A_lg_emb (A := H) (B := HH J R) ι.symm ι.symm.injective
    (fun a b h => ι.symm.map_adj_iff.mpr h)
  obtain ⟨f0⟩ := hemb0
  refine ⟨_, H, ⟨_, _, subdiv_iso hS ι⟩, hbip0.of_hom ι.symm.toHom, ?_, ⟨f2.trans f0⟩⟩
  intro hdeg
  apply hnd
  rcases deg_pull ι hdeg with ⟨hK, a, b, c, d, hnd4, ha, hb, hc, hd, h1, h2, h3, h4⟩ |
    ⟨hK, hK', ⟨κ⟩⟩
  · obtain ⟨wa, rfl⟩ := branch_phi hrev hne0 a ha
    obtain ⟨wb, rfl⟩ := branch_phi hrev hne0 b hb
    obtain ⟨wc, rfl⟩ := branch_phi hrev hne0 c hc
    obtain ⟨wd, rfl⟩ := branch_phi hrev hne0 d hd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd4
    obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6, -⟩ := hnd4
    left
    refine ⟨hK, wa, wb, wc, wd, fun h => n1 (by rw [h]), fun h => n2 (by rw [h]),
      fun h => n3 (by rw [h]), fun h => n4 (by rw [h]), fun h => n5 (by rw [h]),
      fun h => n6 (by rw [h]), HH_inl hrev h1, HH_inl hrev h2, HH_inl hrev h3, HH_inl hrev h4⟩
  · right
    refine ⟨hK, hK', fun u v huv => ?_⟩
    have hL : 1 ≤ (R u v).length := List.length_pos_iff.mpr (hne0 u v huv)
    by_contra hne1
    let z : UU J R := ⟨pos R u v 1, pos_valid J R hrev huv 1⟩
    have hzb : IsBranchVertex (HH J R) z := by
      have := branch_iso κ.symm (k33_branch (κ z))
      simpa using this
    obtain ⟨w, hw⟩ := branch_phi hrev hne0 z hzb
    have hz1 := congrArg Subtype.val hw
    simp only [z, phi] at hz1
    by_cases ho : ord u < ord v
    · rw [pos_lt R u v 1 (by omega) (by omega) ho] at hz1; exact absurd hz1 (by simp)
    · rw [pos_gt R u v 1 (by omega) (by omega) ho] at hz1; exact absurd hz1 (by simp)

theorem get_val {α : Type*} {p : α → Prop} (l : List (Subtype p)) (l' : List α)
    (h : l.map Subtype.val = l') (i : ℕ) (hi : i < l.length) :
    (l[i]).1 = l'[i]'(by rw [← h]; simpa) := by
  subst h; simp

theorem enl_bridge {W : Type*} {m : ℕ} (J : SimpleGraph W) (J' : SimpleGraph (Fin m))
    (h : SPGT.IsEnlargement J J') : IsEnlargement J J' := by
  classical
  obtain ⟨⟨hc, hconn⟩, φ, T, hinj, htr, hdisj, a, b, hab, hunused⟩ := h
  refine ⟨⟨by simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hc ⊢; omega,
    fun S hS => ?_⟩, ?_⟩
  · have := hconn S.toFinset (by rwa [Set.ncard_eq_toFinset_card'] at hS)
    rwa [Set.coe_toFinset] at this
  have hadj_of : ∀ u v, J.Adj u v → ∀ x y, s(x, y) ∈ trackEdgeList (T u v) → J'.Adj x y := by
    intro u v huv x y he
    obtain ⟨i, hi, he⟩ := (S58qF.mem_tel _ _).1 he
    have hadj := List.isChain_iff_getElem.mp (htr u v huv).1.2.2 i hi
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm
  let K : J'.Subgraph :=
    { verts := {z | z ∈ Set.range φ ∨ ∃ u v, J.Adj u v ∧ z ∈ T u v}
      Adj := fun x y => ∃ u v, J.Adj u v ∧ s(x, y) ∈ trackEdgeList (T u v)
      adj_sub := by
        rintro x y ⟨u, v, huv, he⟩
        exact hadj_of u v huv x y he
      edge_vert := by
        rintro x y ⟨u, v, huv, he⟩
        exact Or.inr ⟨u, v, huv, (S58qF.mem_of_tel he).1⟩
      symm := ⟨fun x y ⟨u, v, huv, he⟩ => ⟨u, v, huv, by rwa [Sym2.eq_swap]⟩⟩ }
  refine ⟨K, ?_, ?_⟩
  · intro hK
    have hKab : K.Adj a b := by rw [hK]; exact hab
    obtain ⟨u, v, huv, he⟩ := hKab
    obtain ⟨i, hi, he⟩ := (S58qF.mem_tel _ _).1 he
    apply hunused u v huv i hi
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [h1, h2]; exact ⟨List.getElem?_eq_getElem _, List.getElem?_eq_getElem _⟩
    · right; rw [h1, h2]; exact ⟨List.getElem?_eq_getElem _, List.getElem?_eq_getElem _⟩
  let φ' : W → K.verts := fun w => ⟨φ w, Or.inl ⟨w, rfl⟩⟩
  let P' : W → W → List K.verts := fun u v =>
    if h : J.Adj u v then (T u v).pmap Subtype.mk (fun z hz => Or.inr ⟨u, v, h, hz⟩) else []
  have hPv : ∀ u v, J.Adj u v → (P' u v).map Subtype.val = T u v := by
    intro u v huv
    simp only [P', dif_pos huv]
    exact pmap_val _ _
  have hlen : ∀ u v, J.Adj u v → (P' u v).length = (T u v).length := by
    intro u v huv; rw [← hPv u v huv, List.length_map]
  have hmem : ∀ u v, J.Adj u v → ∀ z : K.verts, z ∈ P' u v ↔ z.1 ∈ T u v := by
    intro u v huv z
    rw [← hPv u v huv, List.mem_map]
    constructor
    · intro hz; exact ⟨z, hz, rfl⟩
    · rintro ⟨z', hz', h⟩; rwa [← Subtype.ext h]
  have hint : ∀ u v, J.Adj u v → ∀ z : K.verts, z ∈ (P' u v).tail.dropLast →
      z.1 ∈ (T u v).tail.dropLast := by
    intro u v huv z hz
    have := List.mem_map_of_mem (f := Subtype.val) hz
    rwa [List.map_dropLast, List.map_tail, hPv u v huv] at this
  refine ⟨φ', P', fun x y h => hinj (congrArg Subtype.val h), fun u v huv => ?_, ?_, ?_, ?_⟩
  · obtain ⟨⟨hne, hnd, hch⟩, hh, hl, hr, hin⟩ := htr u v huv
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro h0; apply hne; rw [← hPv u v huv, h0]; rfl
    · exact List.Nodup.of_map Subtype.val (by rw [hPv u v huv]; exact hnd)
    · rw [List.isChain_iff_getElem]
      intro i hi
      show K.Adj _ _
      refine ⟨u, v, huv, (S58qF.mem_tel _ _).2 ⟨i, by rw [← hlen u v huv]; exact hi, ?_⟩⟩
      rw [get_val _ _ (hPv u v huv), get_val _ _ (hPv u v huv)]
    · have : ((P' u v).head?).map Subtype.val = some (φ u) := by
        rw [← List.head?_map, hPv u v huv, hh]
      obtain ⟨z, hz, hz'⟩ := Option.map_eq_some_iff.mp this
      rw [hz]; exact congrArg some (Subtype.ext hz')
    · have : ((P' u v).getLast?).map Subtype.val = some (φ v) := by
        rw [← List.getLast?_map, hPv u v huv, hl]
      obtain ⟨z, hz, hz'⟩ := Option.map_eq_some_iff.mp this
      rw [hz]; exact congrArg some (Subtype.ext hz')
    · apply List.map_injective_iff.mpr Subtype.val_injective
      rw [hPv v u huv.symm, List.map_reverse, hPv u v huv, hr]
    · rintro z hz ⟨w, hw⟩
      exact hin z.1 (hint u v huv z hz) ⟨w, congrArg Subtype.val hw⟩
  · intro u v w x huv hwx hne z hz hz'
    exact hdisj u v w x huv hwx hne z.1 (hint u v huv z hz) ((hmem w x hwx z).1 hz')
  · intro z
    rcases z.2 with ⟨w, hw⟩ | ⟨u, v, huv, hm⟩
    · left; exact ⟨w, Subtype.ext hw⟩
    · right; exact ⟨u, v, huv, (hmem u v huv z).2 hm⟩
  · intro x y hxy
    obtain ⟨u, v, huv, he⟩ := hxy
    refine ⟨u, v, huv, ?_⟩
    show s(x, y) ∈ trackEdgeList (P' u v)
    rw [← hPv u v huv, tel_map, List.mem_map] at he
    obtain ⟨e, he1, he2⟩ := he
    have : e = s(x, y) := S58hB.map_val_inj (by rw [he2]; simp)
    rwa [← this]

theorem nondeg_enlargement_bridge_pf {W V : Type*} [Fintype V] (J : SimpleGraph W)
    (G : SimpleGraph V) (h : SPGT.EnlargementAppearsNondeg J G) :
    HasNondegenerateEnlargementAppearance J G := by
  obtain ⟨m, J', R', hE, hA, hnd⟩ := h
  exact ⟨m, J', enl_bridge J J' hE, app_bridge J' G R' hA hnd⟩

end S58qB

theorem solution {W V : Type*} [Fintype V] (J : SimpleGraph W) (G : SimpleGraph V)
    (h : SPGT.EnlargementAppearsNondeg J G) :
    StrongPerfectGraph.LineGraph.HasNondegenerateEnlargementAppearance J G :=
  S58qB.nondeg_enlargement_bridge_pf J G h
