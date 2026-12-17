-- Prove2me | solution 1 for ParSparseBlossom.lemma_S29
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:00:29.590878+00:00
-- url     : https://prove2.me/submissions/6c02b68d-977f-4e06-8c4b-d08aa62f2527

import Mathlib
import Definitions.hex_87.hex_76.Def_ParSparseBlossom_ParallelDecoder

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

open ParSparseBlossom
open WGraph


namespace PSBS29

variable {V : Type*} (W : WGraph V)

lemma walkLength_append {u v x : V} (p : W.G.Walk u v) (q : W.G.Walk v x) :
    W.walkLength (p.append q) = W.walkLength p + W.walkLength q := by
  simp [WGraph.walkLength, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append]

lemma vdist_triangle (u v x : V) : W.vdist u x ≤ W.vdist u v + W.vdist v x := by
  unfold WGraph.vdist
  rw [ENNReal.iInf_add]
  refine le_iInf fun p => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun q => ?_
  calc (⨅ r : W.G.Walk u x, ENNReal.ofReal (W.walkLength r))
      ≤ ENNReal.ofReal (W.walkLength (p.append q)) := iInf_le _ _
    _ = ENNReal.ofReal (W.walkLength p + W.walkLength q) := by rw [walkLength_append]
    _ ≤ ENNReal.ofReal (W.walkLength p) + ENNReal.ofReal (W.walkLength q) := ENNReal.ofReal_add_le

lemma vdist_self (u : V) : W.vdist u u = 0 := by
  apply le_antisymm _ bot_le
  calc W.vdist u u ≤ ENNReal.ofReal (W.walkLength (SimpleGraph.Walk.nil : W.G.Walk u u)) :=
        iInf_le _ _
    _ = 0 := by simp [WGraph.walkLength]

lemma vdist_le_edge (e : W.G.edgeSet) {u u' : V} (hu : u ∈ (e : Sym2 V))
    (hu' : u' ∈ (e : Sym2 V)) : W.vdist u u' ≤ ENNReal.ofReal (W.w e) := by
  by_cases h : u = u'
  · subst h; rw [vdist_self]; exact bot_le
  · have he : (e : Sym2 V) = s(u, u') := (Sym2.mem_and_mem_iff h).mp ⟨hu, hu'⟩
    have hadj : W.G.Adj u u' := by
      have h2 := e.2
      rw [he] at h2
      exact h2
    calc W.vdist u u'
        ≤ ENNReal.ofReal (W.walkLength (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)) :=
          iInf_le _ _
      _ = ENNReal.ofReal (W.w e) := by simp [WGraph.walkLength, he]

/-- `d_E(e, e') ≤ d_V(u, v) + (w(e) + w(e'))/2` for `u ∈ e`, `v ∈ e'`, `e ≠ e'`. -/
lemma edist_le (e e' : W.G.edgeSet) (hne : e ≠ e') {u v : V} (hu : u ∈ (e : Sym2 V))
    (hv : v ∈ (e' : Sym2 V)) :
    W.edist e e' ≤ W.vdist u v + ENNReal.ofReal ((W.w e + W.w e') / 2) := by
  classical
  unfold WGraph.edist
  rw [if_neg hne]
  gcongr
  exact (iInf₂_le u hu).trans (iInf₂_le v hv)

/-- `d_V(u, v) ≤ d_E(e, e') + w(e) + w(e') - (w(e)+w(e'))/2`, in the form
`d_V(u,v) ≤ d_E(e,e') + (w(e) + w(e'))/2`. -/
lemma vdist_le (e e' : W.G.edgeSet) (hne : e ≠ e') {u v : V} (hu : u ∈ (e : Sym2 V))
    (hv : v ∈ (e' : Sym2 V)) (hpos : W.PosWeights) :
    W.vdist u v ≤ W.edist e e' + ENNReal.ofReal ((W.w e + W.w e') / 2) := by
  classical
  have hwe := hpos e e.2
  have hwe' := hpos e' e'.2
  unfold WGraph.edist
  rw [if_neg hne]
  have key : ∀ a ∈ (e : Sym2 V), ∀ b ∈ (e' : Sym2 V),
      W.vdist u v ≤ W.vdist a b + ENNReal.ofReal (W.w e) + ENNReal.ofReal (W.w e') := by
    intro a ha b hb
    calc W.vdist u v ≤ W.vdist u a + W.vdist a v := vdist_triangle W _ _ _
      _ ≤ W.vdist u a + (W.vdist a b + W.vdist b v) := by gcongr; exact vdist_triangle W _ _ _
      _ ≤ ENNReal.ofReal (W.w e) + (W.vdist a b + ENNReal.ofReal (W.w e')) := by
          gcongr
          · exact vdist_le_edge W e hu ha
          · exact vdist_le_edge W e' hb hv
      _ = W.vdist a b + ENNReal.ofReal (W.w e) + ENNReal.ofReal (W.w e') := by ring
  have hsum : ENNReal.ofReal (W.w e) + ENNReal.ofReal (W.w e') =
      ENNReal.ofReal ((W.w e + W.w e') / 2) + ENNReal.ofReal ((W.w e + W.w e') / 2) := by
    rw [← ENNReal.ofReal_add hwe.le hwe'.le, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring
  have hm : W.vdist u v ≤ (⨅ (a : V) (_ : a ∈ (e : Sym2 V)) (b : V) (_ : b ∈ (e' : Sym2 V)),
      W.vdist a b) + (ENNReal.ofReal (W.w e) + ENNReal.ofReal (W.w e')) := by
    rw [ENNReal.iInf_add]
    refine le_iInf fun a => ?_
    rw [ENNReal.iInf_add]
    refine le_iInf fun ha => ?_
    rw [ENNReal.iInf_add]
    refine le_iInf fun b => ?_
    rw [ENNReal.iInf_add]
    refine le_iInf fun hb => ?_
    rw [← add_assoc]
    exact key a ha b hb
  rw [hsum, ← add_assoc] at hm
  exact hm

end PSBS29

open PSBS29 in
/-- Lemma S29 (arXiv:2609.12262v1, p. 32), conversion between edge clusters and vertex clusters:
let `N_{k,i}` be a level-`k` error cluster (a `(d^E_k, b^E_k)_E`-cluster in `N_k`) and
`D̂_k = (D ∪ V_bd) ∩ ⋃_{e ∈ N_k} ∂e`. Then `P(N_{k,i}) = (D ∪ V_bd) ∩ ⋃_{e ∈ N_{k,i}} ∂e` is a
`(d^E_k + w_max, b^E_k - w_max)_V`-cluster in `D̂_k`. -/
theorem solution {V : Type*} [Fintype V] (W : WGraph V) (hpos : W.PosWeights)
    (dE bE : ℕ → ℝ) (D : Set V) (N : Set W.G.edgeSet) (k : ℕ) (C : Set W.G.edgeSet)
    (hC : W.IsErrCluster dE bE N k C) :
    W.VIsCluster (W.hatD dE bE D N k) (dE k + W.wmax) (bE k - W.wmax) (W.assocP D C) := by
  obtain ⟨_, hne, hCsub, hdiam, hsep⟩ := hC
  have hbdd : BddAbove (Set.range fun e : W.G.edgeSet => W.w e) := (Set.finite_range _).bddAbove
  have hwle : ∀ e : W.G.edgeSet, W.w e ≤ W.wmax := fun e => le_ciSup hbdd e
  refine ⟨?_, ?_, ?_⟩
  · rintro u ⟨hu1, e, he, hue⟩
    exact ⟨hu1, e, hCsub he, hue⟩
  · rintro u ⟨_, e, he, hue⟩ v ⟨_, e', he', hve⟩
    by_cases hee : e = e'
    · subst hee
      have hd0 : 0 ≤ dE k := by
        have h := hdiam e he e he
        have h0 : W.edist e e = 0 := by unfold WGraph.edist; simp
        rw [h0] at h
        simpa using h.2
      have h1 := vdist_le_edge W e hue hve
      refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1, ?_⟩
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rw [ENNReal.toReal_ofReal (hpos e e.2).le] at h2
      linarith [hwle e]
    · have h1 := vdist_le W e e' hee hue hve hpos
      obtain ⟨hfin, hle⟩ := hdiam e he e' he'
      have hX : (W.w e + W.w e') / 2 ≤ W.wmax := by linarith [hwle e, hwle e']
      have hX0 : 0 ≤ (W.w e + W.w e') / 2 := by linarith [hpos e e.2, hpos e' e'.2]
      have hfin2 : W.edist e e' + ENNReal.ofReal ((W.w e + W.w e') / 2) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩
      refine ⟨ne_top_of_le_ne_top hfin2 h1, ?_⟩
      have h2 := ENNReal.toReal_mono hfin2 h1
      rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hX0] at h2
      linarith
  · rintro u ⟨⟨hu1, e'', he'', hue''⟩, hunot⟩ v ⟨_, e, he, hve⟩
    have he''C : e'' ∉ C := by
      intro hc; exact hunot ⟨hu1, e'', hc, hue''⟩
    have hne' : e'' ≠ e := by intro h; rw [h] at he''C; exact he''C he
    intro hDLE
    apply hsep e'' ⟨he'', he''C⟩ e he
    obtain ⟨hfin, hle⟩ := hDLE
    have h1 := edist_le W e'' e hne' hue'' hve
    have hX : (W.w e'' + W.w e) / 2 ≤ W.wmax := by linarith [hwle e'', hwle e]
    have hX0 : 0 ≤ (W.w e'' + W.w e) / 2 := by linarith [hpos e'' e''.2, hpos e e.2]
    have hfin2 : W.vdist u v + ENNReal.ofReal ((W.w e'' + W.w e) / 2) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩
    refine ⟨ne_top_of_le_ne_top hfin2 h1, ?_⟩
    have h2 := ENNReal.toReal_mono hfin2 h1
    rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hX0] at h2
    linarith
