-- Prove2me | solution 1 for PivotADO.OneHop.moore_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:17:54.552296+00:00
-- url     : https://prove2.me/submissions/34e3674f-4017-44a2-b2bb-70c20b7e6c16

import Definitions.hex_ad.hex_48.Def_PivotADO_OneHop_Geometry

set_option autoImplicit false
open scoped Classical

namespace PivotADO.OneHop.SolMoore

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

theorem detour {g : ℕ} (hg : G.egirth = (g : ℕ∞)) {x y : V} (hxy : G.Adj x y)
    (w : G.Walk x y) (hw : s(x, y) ∉ w.edges) : g ≤ w.length + 1 := by
  have hp := w.bypass_isPath
  have hne : s(y, x) ∉ w.bypass.edges := by
    intro h
    exact hw (by rw [Sym2.eq_swap]; exact w.edges_bypass_subset_edges h)
  have hc : (Walk.cons hxy.symm w.bypass).IsCycle :=
    (Walk.cons_isCycle_iff _ _).2 ⟨hp, hne⟩
  have h1 := egirth_le_length hc
  rw [hg] at h1
  have h2 : g ≤ (Walk.cons hxy.symm w.bypass).length := by exact_mod_cast h1
  simp only [Walk.length_cons] at h2
  have := w.length_bypass_le_length
  omega

theorem path_unique {g : ℕ} (hg : G.egirth = (g : ℕ∞)) :
    ∀ {u v : V} (p q : G.Walk u v), p.IsPath → q.IsPath → p.length + q.length < g → p = q := by
  intro u v p
  induction p with
  | nil =>
    intro q _ hq _
    exact (Walk.isPath_iff_eq_nil.1 hq).symm
  | @cons u a v h p' ih =>
    intro q hp hq hlen
    cases q with
    | nil =>
      exact absurd (Walk.isPath_iff_eq_nil.1 hp) (by simp)
    | @cons _ b _ h' q' =>
      rw [Walk.cons_isPath_iff] at hp hq
      by_cases hab : a = b
      · subst hab
        have := ih q' hp.1 hq.1 (by simp only [Walk.length_cons] at hlen; omega)
        rw [this]
      · exfalso
        let W : G.Walk u a := (Walk.cons h' q').append p'.reverse
        have hW : s(u, a) ∉ W.edges := by
          simp only [W, Walk.edges_append, Walk.edges_cons, Walk.edges_reverse, List.mem_append,
            List.mem_cons, List.mem_reverse, not_or]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · intro he
            rcases Sym2.eq_iff.1 he with ⟨_, h2⟩ | ⟨h1, h2⟩
            · exact hab h2
            · exact G.ne_of_adj h h2.symm
          · intro he; exact hq.2 (q'.fst_mem_support_of_mem_edges he)
          · intro he; exact hp.2 (p'.fst_mem_support_of_mem_edges he)
        have := detour hg h W hW
        simp only [W, Walk.length_append, Walk.length_cons, Walk.length_reverse] at this hlen
        omega

/-- Vertices reachable from `u` by a path of length `R`. -/
noncomputable def lvl (G : SimpleGraph V) [Fintype V] (u : V) (R : ℕ) : Finset V :=
  Finset.univ.filter (fun v => ∃ p : G.Walk u v, p.IsPath ∧ p.length = R)

theorem L1 {g : ℕ} (hg : G.egirth = (g : ℕ∞)) {u x y : V} (p : G.Walk u x) (hp : p.IsPath)
    (hlen : 2 * p.length + 1 < g) (hyx : G.Adj y x) (hy : y ∈ p.support) :
    y = p.getVert (p.length - 1) := by
  let q := p.takeUntil y hy
  let W := q.concat hyx
  have hb := path_unique hg p W.bypass hp W.bypass_isPath (by
    have h0 : W.bypass.length ≤ W.length := W.length_bypass_le_length
    have h0' : q.length ≤ p.length := p.length_takeUntil_le_length hy
    have h0'' : W.length = q.length + 1 := by simp [W]
    omega)
  have h1 : p.length ≤ q.length + 1 := by
    have := W.length_bypass_le_length
    rw [← hb] at this
    simpa [W] using this
  have h2 : q.length ≤ p.length := p.length_takeUntil_le_length hy
  have h3 : p.getVert q.length = y := p.getVert_length_takeUntil hy
  have hne : q.length ≠ p.length := by
    intro he
    have : y = x := by
      rw [← h3, he, Walk.getVert_length]
    exact G.ne_of_adj hyx this
  have : q.length = p.length - 1 := by omega
  rw [← h3, this]

theorem L2 {g : ℕ} (hg : G.egirth = (g : ℕ∞)) {u x y : V} (py : G.Walk u y) (hpy : py.IsPath)
    (px : G.Walk u x) (hxy : G.Adj x y) (hlen : px.length + 1 = py.length)
    (hg2 : 2 * py.length < g) : x = py.penultimate := by
  let W := px.concat hxy
  have hb := path_unique hg W.bypass py W.bypass_isPath hpy (by
    have := W.length_bypass_le_length
    simp only [W, Walk.length_concat] at *
    omega)
  have hWl : W.length ≤ W.bypass.length := by
    rw [hb]; simp [W, hlen]
  have hW := W.bypass_eq_self_of_length_le_length_bypass hWl
  rw [hW] at hb
  rw [← hb]
  simp [W]

theorem step [Fintype V] {g d : ℕ} (hg : G.egirth = (g : ℕ∞)) (hd : G.IsRegularOfDegree d)
    (u : V) (R : ℕ) (hR : 2 * (R + 1) < g) :
    (lvl G u R).card * (d - 1) ≤ (lvl G u (R + 1)).card := by
  have := Finset.card_mul_le_card_mul (s := lvl G u R) (t := lvl G u (R + 1)) (r := G.Adj)
    (m := d - 1) (n := 1) ?_ ?_
  · simpa using this
  · intro x hx
    simp only [lvl, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨p, hp, hpl⟩ := hx
    have hsub : G.neighborFinset x \ {p.getVert (p.length - 1)} ⊆
        (lvl G u (R + 1)).bipartiteAbove G.Adj x := by
      intro y hy
      simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at hy
      simp only [Finset.bipartiteAbove, lvl, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, hy.1⟩
      have hys : y ∉ p.support := by
        intro hys
        exact hy.2 (L1 hg p hp (by omega) hy.1.symm hys)
      exact ⟨p.concat hy.1, hp.concat hys hy.1, by simp [hpl]⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_le_card_sdiff_add_card (s := G.neighborFinset x)
      (t := {p.getVert (p.length - 1)})
    rw [card_neighborFinset_eq_degree, hd x, Finset.card_singleton] at h2
    omega
  · intro y hy
    simp only [lvl, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨py, hpy, hpyl⟩ := hy
    have hsub : (lvl G u R).bipartiteBelow G.Adj y ⊆ {py.penultimate} := by
      intro x hx
      simp only [Finset.bipartiteBelow, lvl, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨⟨px, _, hpxl⟩, hxy⟩ := hx
      rw [Finset.mem_singleton]
      exact L2 hg py hpy px hxy (by omega) (by omega)
    simpa using Finset.card_le_card hsub

theorem lvl_lower [Fintype V] {g d : ℕ} (hg : G.egirth = (g : ℕ∞)) (hd : G.IsRegularOfDegree d)
    (u : V) : ∀ R : ℕ, 2 * R < g → (d - 1) ^ R ≤ (lvl G u R).card := by
  intro R
  induction R with
  | zero =>
    intro _
    simp only [pow_zero, Finset.one_le_card]
    exact ⟨u, by simp [lvl]⟩
  | succ R ih =>
    intro hR
    have := step hg hd u R hR
    have := ih (by omega)
    calc (d - 1) ^ (R + 1) = (d - 1) ^ R * (d - 1) := pow_succ _ _
      _ ≤ (lvl G u R).card * (d - 1) := Nat.mul_le_mul_right _ ‹_›
      _ ≤ _ := ‹_›

theorem clause1 [Fintype V] {g d : ℕ} (hd : G.IsRegularOfDegree d) (hg : G.egirth = (g : ℕ∞))
    (ℓ : ℕ) (hℓ : 2 * ℓ + 1 ≤ g) : (d - 1) ^ ℓ ≤ Fintype.card V := by
  have hne : ¬ G.IsAcyclic := by
    rw [← egirth_eq_top, hg]; exact ENat.natCast_ne_top g
  simp only [IsAcyclic, not_forall, not_not] at hne
  obtain ⟨u, _, _⟩ := hne
  calc (d - 1) ^ ℓ ≤ (lvl G u ℓ).card := lvl_lower hg hd u ℓ (by omega)
    _ ≤ Finset.univ.card := Finset.card_le_univ _
    _ = Fintype.card V := Finset.card_univ

end PivotADO.OneHop.SolMoore

open PivotADO.OneHop

theorem solution {V : Type*} [Fintype V] (G : SimpleGraph V) (d g : ℕ)
    (hd : G.IsRegularOfDegree d) (hg : G.egirth = (g : ℕ∞)) :
    (∀ ℓ : ℕ, 2 * ℓ + 1 ≤ g → (d - 1) ^ ℓ ≤ Fintype.card V) ∧
    (3 ≤ d → (g : ℝ) ≤ 2 * Real.logb ((d : ℝ) - 1) (Fintype.card V : ℝ) + 2) := by
  refine ⟨fun ℓ hℓ => PivotADO.OneHop.SolMoore.clause1 hd hg ℓ hℓ, fun hd3 => ?_⟩
  have hg3 : 3 ≤ g := by
    have := G.three_le_egirth
    rw [hg] at this
    exact_mod_cast this
  set ℓ := (g - 1) / 2 with hℓdef
  have hℓ : 2 * ℓ + 1 ≤ g := by omega
  have hn := PivotADO.OneHop.SolMoore.clause1 hd hg ℓ hℓ
  have hb : (1 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
    linarith
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hnR : ((d : ℝ) - 1) ^ ℓ ≤ (Fintype.card V : ℝ) := by
    rw [← hcast]; exact_mod_cast hn
  have hpos : 0 < ((d : ℝ) - 1) ^ ℓ := by positivity
  have hlog : (ℓ : ℝ) ≤ Real.logb ((d : ℝ) - 1) (Fintype.card V : ℝ) := by
    have := Real.logb_le_logb_of_le hb hpos hnR
    rwa [Real.logb_pow, Real.logb_self_eq_one hb, mul_one] at this
  have hgℓ : (g : ℝ) ≤ 2 * (ℓ : ℝ) + 2 := by
    have : g ≤ 2 * ℓ + 2 := by omega
    exact_mod_cast this
  linarith
