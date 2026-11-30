-- Prove2me | solution 1 for PhaseEncodedQGE.Supplement.five_cycle_defect_bins
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T06:53:30.711977+00:00
-- url     : https://prove2.me/submissions/ad979473-6485-4362-8137-489a2435d2ff

import Mathlib
import Definitions.hex_e4.hex_21.Def_PhaseEncodedQGE_Profile
import Definitions.hex_1c.hex_53.Def_PhaseEncodedQGE_Supplement_ClassValue
import Definitions.hex_47.hex_24.Def_PhaseEncodedQGE_Supplement_GraphCounts

section -- Baseline


set_option autoImplicit false

section
set_option autoImplicit false

section TwoCountsPacket
open scoped BigOperators
open Classical in
attribute [local instance] Classical.propDecidable

namespace PhaseEncodedQGE.Supplement.TwoCounts

private theorem pair_count {n : ℕ} (G : SimpleGraph (Fin n)) (u v w : Fin n) (huv : u ≠ v) :
    kdef G {u, v} w =
      (if u ∈ nbrs G w then 1 else 0) + (if v ∈ nbrs G w then 1 else 0) := by
  classical
  let s := nbrs G w
  have hset : s ∩ {u, v} = ({u, v} : Finset (Fin n)).filter (· ∈ s) := by
    ext x
    simp [and_comm]
  change (s ∩ {u, v}).card = (if u ∈ s then 1 else 0) + (if v ∈ s then 1 else 0)
  rw [hset]
  by_cases hu : u ∈ s <;> by_cases hv : v ∈ s <;> simp [Finset.filter_insert, Finset.filter_singleton, hu, hv, huv]

private theorem indicator_sum {n : ℕ} (s : Finset (Fin n)) (x : ℝ) :
    (∑ w : Fin n, if w ∈ s then x else 0) = (s.card : ℝ) * x := by
  classical
  have hs : (Finset.univ : Finset (Fin n)).filter (· ∈ s) = s := by
    ext w
    simp
  rw [Finset.sum_ite, hs]
  simp [nsmul_eq_mul]

private theorem inside_sum {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) (huv : u ≠ v)
    (f : ℕ → ℝ) :
    (∑ w ∈ ({u, v} : Finset (Fin n)), f (kdef G {u, v} w)) = 2 * f (adjBit G u v) := by
  classical
  rw [Finset.sum_pair huv, pair_count G u v u huv, pair_count G u v v huv]
  by_cases h : G.Adj u v
  · have h' : G.Adj v u := h.symm
    simp [nbrs, adjBit, h, h', two_mul]
  · have h' : ¬ G.Adj v u := fun h' => h h'.symm
    simp [nbrs, adjBit, h, h', two_mul]

private theorem total_sum {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (u v : Fin n) (huv : u ≠ v) (f : ℕ → ℝ) :
    (∑ w : Fin n, f (kdef G {u, v} w)) =
      (n : ℝ) * f 0 + 6 * (f 1 - f 0) + (codegree G u v : ℝ) * (f 2 - 2 * f 1 + f 0) := by
  classical
  let U := nbrs G u
  let V := nbrs G v
  have hp (w : Fin n) : f (kdef G {u, v} w) =
      f 0 + (if w ∈ U then f 1 - f 0 else 0) + (if w ∈ V then f 1 - f 0 else 0) +
        (if w ∈ U ∩ V then f 2 - 2 * f 1 + f 0 else 0) := by
    have hu : u ∈ nbrs G w ↔ w ∈ U := by simp [U, nbrs, G.adj_comm w u]
    have hv : v ∈ nbrs G w ↔ w ∈ V := by simp [V, nbrs, G.adj_comm w v]
    rw [pair_count G u v w huv]
    simp only [hu, hv, Finset.mem_inter]
    by_cases h₁ : w ∈ U <;> by_cases h₂ : w ∈ V <;> simp [h₁, h₂] <;> ring
  have hu : U.card = 3 := hG u
  have hv : V.card = 3 := hG v
  have hUV : (U ∩ V).card = codegree G u v := rfl
  simp_rw [hp, Finset.sum_add_distrib, indicator_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hu, hv, hUV]
  push_cast
  ring

theorem two_defect_template {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (u v : Fin n) (huv : u ≠ v) (f : ℕ → ℝ) (t : ℝ) :
    t⁻¹ * ∑ w ∈ Finset.univ \ ({u, v} : Finset (Fin n)), f (kdef G {u, v} w) -
      t * ∑ w ∈ ({u, v} : Finset (Fin n)), f (kdef G {u, v} w) =
      classValue f t n (adjBit G u v) (codegree G u v) := by
  classical
  have hin := inside_sum G u v huv f
  have ht := total_sum G hG u v huv f
  have hs := Finset.sum_sdiff (Finset.subset_univ ({u, v} : Finset (Fin n)))
    (f := fun w => f (kdef G {u, v} w))
  have hout :
      (∑ w ∈ Finset.univ \ ({u, v} : Finset (Fin n)), f (kdef G {u, v} w)) =
        (n : ℝ) * f 0 + 6 * (f 1 - f 0) + (codegree G u v : ℝ) * (f 2 - 2 * f 1 + f 0) -
          2 * f (adjBit G u v) := by rw [hin, ht] at hs; linarith
  rw [hout, hin]
  by_cases h : G.Adj u v <;> simp only [classValue, adjBit, h, if_true, if_false, Nat.cast_zero, Nat.cast_one] <;>
    simp only [div_eq_mul_inv] <;> ring

end PhaseEncodedQGE.Supplement.TwoCounts

end TwoCountsPacket

section PairGeometryPacket
open scoped ENat BigOperators

namespace PhaseEncodedQGE.Supplement.GirthPairs

theorem triangle_excluded {V : Type*} (G : SimpleGraph V) (hg : 5 ≤ G.girth)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) : False := by
  let path : G.Walk u u := .cons huv (.cons hvw (.cons hwu .nil))
  have hc : path.IsCycle := by
    apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    simp [path, SimpleGraph.Walk.isPath_def, Ne.symm huv.ne, hvw.ne, hwu.ne]
  have hl := G.girth_le_length hc
  change G.girth ≤ 3 at hl
  omega

theorem square_excluded {V : Type*} (G : SimpleGraph V) (hg : 5 ≤ G.girth)
    {u v x y : V} (huv : u ≠ v) (hxy : x ≠ y)
    (hux : G.Adj u x) (hvx : G.Adj v x) (hvy : G.Adj v y) (huy : G.Adj u y) : False := by
  let path : G.Walk u u := .cons hux (.cons hvx.symm (.cons hvy (.cons huy.symm .nil)))
  have hc : path.IsCycle := by
    apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    simp [path, SimpleGraph.Walk.isPath_def, hvy.ne, hxy,
      Ne.symm hux.ne, Ne.symm hvx.ne, Ne.symm huy.ne, Ne.symm huv]
  have hl := G.girth_le_length hc
  change G.girth ≤ 4 at hl
  omega

theorem codegree_le_one {n : ℕ} (G : SimpleGraph (Fin n)) (hg : 5 ≤ G.girth)
    {u v : Fin n} (huv : u ≠ v) : codegree G u v ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  simp only [Finset.mem_inter, nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  exact square_excluded G hg huv hxy hx.1 hx.2 hy.2 hy.1

theorem codegree_zero_of_adj {n : ℕ} (G : SimpleGraph (Fin n)) (hg : 5 ≤ G.girth)
    {u v : Fin n} (huv : G.Adj u v) : codegree G u v = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  simp only [Finset.mem_inter, nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  exact triangle_excluded G hg huv hw.2 hw.1.symm

private theorem extreme_sum {V : Type*} (s : Finset V) (f : V → ℕ) :
    (∑ v ∈ s, ((if f v = 0 then 1 else 0) + (if f v = 3 then 1 else 0) : ℝ)) =
      ((s.filter fun v => f v = 0).card : ℝ) + ((s.filter fun v => f v = 3).card : ℝ) := by
  classical
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  simp

open Classical in
theorem pair_extremal_formula {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (u v : Fin n) (huv : u ≠ v) :
    (Ein G {u,v} = if G.Adj u v then 0 else 2) ∧
    ((Eout G {u,v} : ℤ) = (n : ℤ) - 8 + 2 * (adjBit G u v : ℤ) + (codegree G u v : ℤ)) := by
  classical
  let h := fun j : ℕ => ((if j = 0 then 1 else 0) + (if j = 3 then 1 else 0) : ℝ)
  have hn (s : Finset (Fin n)) :
      (∑ v₁ ∈ s, h (kdef G {u,v} v₁)) =
        ((s.filter fun v₁ => kdef G {u,v} v₁ = 0).card : ℝ) +
        ((s.filter fun v₁ => kdef G {u,v} v₁ = 3).card : ℝ) := extreme_sum s _
  have hin : (∑ v₁ ∈ ({u,v} : Finset (Fin n)), h (kdef G {u,v} v₁)) = (Ein G {u,v} : ℝ) := by
    rw [hn]; simp [Ein,qin]
  have hout : (∑ v₁ ∈ Finset.univ \ ({u,v} : Finset (Fin n)), h (kdef G {u,v} v₁)) =
      (Eout G {u,v} : ℝ) := by rw [hn]; simp [Eout,qout]
  have h1 := TwoCounts.two_defect_template G hG u v huv h 1
  have h2 := TwoCounts.two_defect_template G hG u v huv h 2
  rw [hin, hout] at h1 h2
  have he : (Ein G {u,v} : ℝ) = 2 * h (adjBit G u v) := by
    norm_num [classValue,h] at h1 h2 ⊢
    linarith
  have ho : (Eout G {u,v} : ℝ) =
      (n : ℝ) - 8 + 2 * (adjBit G u v : ℝ) + (codegree G u v : ℝ) := by
    norm_num [classValue,h] at h1 h2
    linarith
  refine ⟨?_, ?_⟩
  · by_cases ha : G.Adj u v <;> simp [adjBit,ha,h] at he ⊢ <;> exact_mod_cast he
  · exact_mod_cast ho

end PhaseEncodedQGE.Supplement.GirthPairs

end PairGeometryPacket

section PairCensusPacket
open scoped ENat BigOperators

namespace PhaseEncodedQGE.Supplement.GirthPairs

open Classical in
attribute [local instance] Classical.propDecidable

private def pairs (n : ℕ) : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2

private noncomputable def key {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) : ℤ × ℤ :=
  (Ein G D, Eout G D)

private def edgeKey (n : ℕ) : ℤ × ℤ := (0, (n : ℤ) - 6)
private def nearKey (n : ℕ) : ℤ × ℤ := (2, (n : ℤ) - 7)
private def farKey (n : ℕ) : ℤ × ℤ := (2, (n : ℤ) - 8)

private theorem common_iff_codegree_one {n : ℕ} (G : SimpleGraph (Fin n)) (hg : 5 ≤ G.girth)
    (u v : Fin n) (huv : u ≠ v) :
    (∃ w : Fin n, ({u,v} : Finset (Fin n)) ⊆ nbrs G w) ↔ codegree G u v = 1 := by
  have hle := codegree_le_one G hg huv
  constructor
  · rintro ⟨w,hw⟩
    have hu : G.Adj w u := by simpa [nbrs] using hw (by simp : u ∈ ({u,v} : Finset _))
    have hv : G.Adj w v := by simpa [nbrs] using hw (by simp : v ∈ ({u,v} : Finset _))
    have hp : 0 < codegree G u v :=
      Finset.card_pos.mpr ⟨w, by simp [nbrs, hu.symm,hv.symm]⟩
    omega
  · intro h
    have hp : 0 < (nbrs G u ∩ nbrs G v).card := by change 0 < codegree G u v; omega
    obtain ⟨w,hw⟩ := Finset.card_pos.mp hp
    have hAdj : G.Adj u w ∧ G.Adj v w := by simpa [nbrs] using hw
    exact ⟨w, by simp [Finset.insert_subset_iff,nbrs,hAdj.1.symm,hAdj.2.symm]⟩

private theorem pair_key {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G) (hg : 5 ≤ G.girth)
    (u v : Fin n) (huv : u ≠ v) :
    key G {u,v} = if G.Adj u v then edgeKey n
      else if (∃ w : Fin n, ({u,v} : Finset (Fin n)) ⊆ nbrs G w) then nearKey n else farKey n := by
  obtain ⟨hi,ho⟩ := pair_extremal_formula G hG u v huv
  have hk := codegree_le_one G hg huv
  by_cases ha : G.Adj u v
  · rw [if_pos ha]
    have hz := codegree_zero_of_adj G hg ha
    norm_num [key,edgeKey,hi,ho,adjBit,ha,hz] <;> omega
  · rw [if_neg ha]
    by_cases hw : ∃ w : Fin n, ({u,v} : Finset (Fin n)) ⊆ nbrs G w
    · have he := (common_iff_codegree_one G hg u v huv).mp hw
      rw [if_pos hw]
      norm_num [key,nearKey,hi,ho,adjBit,ha,he] <;> omega
    · have he : codegree G u v ≠ 1 := fun he => hw ((common_iff_codegree_one G hg u v huv).mpr he)
      have hz : codegree G u v = 0 := by omega
      rw [if_neg hw]
      norm_num [key,farKey,hi,ho,adjBit,ha,hz] <;> omega

private theorem by_edge_key {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (hg : 5 ≤ G.girth) (u v : Fin n) (huv : u ≠ v) :
    key G {u,v} = edgeKey n ↔ G.Adj u v := by
  rw [pair_key G hG hg u v huv]
  by_cases ha : G.Adj u v
  · simp [ha]
  · by_cases hw : ∃ w : Fin n, ({u,v} : Finset (Fin n)) ⊆ nbrs G w <;>
      simp [ha,hw,edgeKey,nearKey,farKey]

private theorem by_near_key {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (hg : 5 ≤ G.girth) (u v : Fin n) (huv : u ≠ v) :
    key G {u,v} = nearKey n ↔ ∃ w : Fin n, ({u,v} : Finset (Fin n)) ⊆ nbrs G w := by
  rw [pair_key G hG hg u v huv]
  by_cases ha : G.Adj u v
  · have hc : ¬ ∃ w : Fin n, ({u,v} : Finset (Fin n)) ⊆ nbrs G w := by
      rw [common_iff_codegree_one G hg u v huv, codegree_zero_of_adj G hg ha]
      decide
    simp [ha,hc,edgeKey,nearKey]
  · by_cases hw : ∃ w : Fin n, ({u,v} : Finset (Fin n)) ⊆ nbrs G w <;>
      simp [ha,hw,nearKey,farKey] <;> omega

private noncomputable def fiber {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℤ × ℤ) :
    Finset (Finset (Fin n)) := (pairs n).filter fun D => key G D = p

private theorem pair_card {n : ℕ} {D : Finset (Fin n)} (hD : D ∈ pairs n) : D.card = 2 :=
  (Finset.mem_powersetCard.mp hD).2

private theorem edge_fiber_card {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (hg : 5 ≤ G.girth) : (fiber G (edgeKey n)).card = G.edgeFinset.card := by
  classical
  symm
  refine Finset.card_bij (fun e _ => e.toFinset) ?_ ?_ ?_
  · intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
        intro he
        have ha : G.Adj u v := by simpa using he
        rw [Sym2.toFinset_mk_eq]
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,Finset.card_pair ha.ne⟩,
          (by_edge_key G hG hg u v ha.ne).mpr ha⟩
  · intro e _ e' _ h
    apply Sym2.ext
    intro z
    simpa only [← Sym2.mem_toFinset,h]
  · intro D hD
    obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp (pair_card (Finset.mem_filter.mp hD).1)
    have ha := (by_edge_key G hG hg u v huv).mp (Finset.mem_filter.mp hD).2
    refine ⟨s(u,v),by simpa using ha,Sym2.toFinset_mk_eq⟩

private theorem near_fiber_card {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (hg : 5 ≤ G.girth) : (fiber G (nearKey n)).card = 3 * n := by
  classical
  let wedges := (Finset.univ : Finset (Fin n)).sigma fun w => (nbrs G w).powersetCard 2
  have hb : wedges.card = (fiber G (nearKey n)).card := by
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · rintro ⟨w,D⟩ h
      have hm : D ⊆ nbrs G w ∧ D.card = 2 := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp h).2
      obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp hm.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hm.2⟩,
        (by_near_key G hG hg u v huv).mpr ⟨w,hm.1⟩⟩
    · rintro ⟨w,D⟩ hw ⟨w',D'⟩ hw' he
      change D = D' at he
      subst D'
      have hm : D ⊆ nbrs G w ∧ D.card = 2 := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hw).2
      have hm' : D ⊆ nbrs G w' := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hw').2).1
      obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp hm.2
      have hi : w ∈ nbrs G u ∩ nbrs G v := by
        have hu : G.Adj w u := by simpa [nbrs] using hm.1 (by simp : u ∈ ({u,v} : Finset _))
        have hv : G.Adj w v := by simpa [nbrs] using hm.1 (by simp : v ∈ ({u,v} : Finset _))
        simp [nbrs,hu.symm,hv.symm]
      have hi' : w' ∈ nbrs G u ∩ nbrs G v := by
        have hu : G.Adj w' u := by simpa [nbrs] using hm' (by simp : u ∈ ({u,v} : Finset _))
        have hv : G.Adj w' v := by simpa [nbrs] using hm' (by simp : v ∈ ({u,v} : Finset _))
        simp [nbrs,hu.symm,hv.symm]
      have hEq := Finset.card_le_one.mp (codegree_le_one G hg huv) w hi w' hi'
      cases hEq
      rfl
    · intro D hD
      obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp (pair_card (Finset.mem_filter.mp hD).1)
      obtain ⟨w,hw⟩ := (by_near_key G hG hg u v huv).mp (Finset.mem_filter.mp hD).2
      exact ⟨⟨w,{u,v}⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,Finset.mem_powersetCard.mpr
        ⟨hw,Finset.card_pair huv⟩⟩,rfl⟩
  have hc : wedges.card = 3 * n := by
    dsimp [wedges]
    rw [Finset.card_sigma]
    have hcard (w : Fin n) : (nbrs G w).card = 3 := hG w
    simp [Finset.card_powersetCard,hcard,Nat.choose,Nat.mul_comm]
  exact hb.symm.trans hc


private theorem key_support {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G) (hg : 5 ≤ G.girth)
    {D : Finset (Fin n)} (hD : D ∈ pairs n) :
    key G D = edgeKey n ∨ key G D = nearKey n ∨ key G D = farKey n := by
  obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp (pair_card hD)
  rw [pair_key G hG hg u v huv]
  split_ifs <;> simp

private theorem edge_count_rat {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G) :
    (G.edgeFinset.card : ℚ) = 3 * (n : ℚ) / 2 := by
  classical
  have hd (v : Fin n) : G.degree v = 3 := by
    have he : G.neighborFinset v = nbrs G v := by ext w; simp [nbrs]
    rw [SimpleGraph.degree,he]
    exact hG v
  have h := G.sum_degrees_eq_twice_card_edges
  simp only [hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have h' : (n : ℚ) * 3 = 2 * (G.edgeFinset.card : ℚ) := by exact_mod_cast h
  linarith

private theorem hist_count_fiber {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℤ × ℤ) :
    ((extremalHist G 2).map (fun q => ((q.1 : ℤ),(q.2 : ℤ)))).count p = (fiber G p).card := by
  classical
  rw [extremalHist,Multiset.map_map,Multiset.count_map]
  let T := (pairs n).filter (fun D => p = key G D)
  change T.card = (fiber G p).card
  congr 1
  ext D
  simp [T,fiber,eq_comm]

private theorem key_fibers_disjoint {n : ℕ} (G : SimpleGraph (Fin n)) {p q : ℤ × ℤ}
    (h : p ≠ q) : Disjoint (fiber G p) (fiber G q) := by
  apply Finset.disjoint_left.mpr
  intro D hp hq
  exact h ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)

private theorem total_of_fibers {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G) (hg : 5 ≤ G.girth) :
    (fiber G (edgeKey n)).card + (fiber G (nearKey n)).card + (fiber G (farKey n)).card =
      n.choose 2 := by
  classical
  let E := fiber G (edgeKey n)
  let N := fiber G (nearKey n)
  let F := fiber G (farKey n)
  have hE_N : Disjoint E N := key_fibers_disjoint G (by simp [edgeKey,nearKey])
  have hE_F : Disjoint E F := key_fibers_disjoint G (by simp [edgeKey,farKey])
  have hN_F : Disjoint N F := key_fibers_disjoint G (by simp [nearKey,farKey])
  have hun : E ∪ N ∪ F = pairs n := by
    ext D
    simp only [E,N,F,Finset.mem_union,fiber,Finset.mem_filter]
    constructor
    · tauto
    · intro hD
      rcases key_support G hG hg hD with hE | hN | hF
      · exact Or.inl (Or.inl ⟨hD,hE⟩)
      · exact Or.inl (Or.inr ⟨hD,hN⟩)
      · exact Or.inr ⟨hD,hF⟩
  have hd : Disjoint (E ∪ N) F := Finset.disjoint_union_left.mpr ⟨hE_F,hN_F⟩
  change E.card + N.card + F.card = _
  rw [← Finset.card_union_of_disjoint hE_N, ← Finset.card_union_of_disjoint hd, hun]
  simp [pairs,Finset.card_powersetCard]

/-- The complete two-defect histogram clause of the companion theorem. -/
theorem a16_pair_histogram (n : ℕ) (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (hg : (5 : ℕ∞) ≤ G.girth) :
    ((((extremalHist G 2).map (fun p => ((p.1 : ℤ), (p.2 : ℤ)))).count (0, (n : ℤ) - 6) : ℚ) =
          3 * (n : ℚ) / 2 ∧
        (((extremalHist G 2).map (fun p => ((p.1 : ℤ), (p.2 : ℤ)))).count (2, (n : ℤ) - 7) : ℚ) =
          3 * (n : ℚ) ∧
        (((extremalHist G 2).map (fun p => ((p.1 : ℤ), (p.2 : ℤ)))).count (2, (n : ℤ) - 8) : ℚ) =
          ((n.choose 2 : ℕ) : ℚ) - 9 * (n : ℚ) / 2 ∧
        ∀ p : ℤ × ℤ, p ≠ (0, (n : ℤ) - 6) → p ≠ (2, (n : ℤ) - 7) → p ≠ (2, (n : ℤ) - 8) →
          ((extremalHist G 2).map (fun p => ((p.1 : ℤ), (p.2 : ℤ)))).count p = 0) := by
  classical
  have h5 : 5 ≤ G.girth := by exact_mod_cast hg
  have hE := edge_fiber_card G hG h5
  have hN := near_fiber_card G hG h5
  have ht := total_of_fibers G hG h5
  have htQ : ((fiber G (edgeKey n)).card : ℚ) + (fiber G (nearKey n)).card +
      (fiber G (farKey n)).card = (n.choose 2 : ℕ) := by exact_mod_cast ht
  change ((((extremalHist G 2).map (fun p => ((p.1 : ℤ), (p.2 : ℤ)))).count (edgeKey n) : ℚ) =
        3 * (n : ℚ) / 2 ∧
      (((extremalHist G 2).map (fun p => ((p.1 : ℤ), (p.2 : ℤ)))).count (nearKey n) : ℚ) =
        3 * (n : ℚ) ∧
      (((extremalHist G 2).map (fun p => ((p.1 : ℤ), (p.2 : ℤ)))).count (farKey n) : ℚ) =
        ((n.choose 2 : ℕ) : ℚ) - 9 * (n : ℚ) / 2 ∧
      ∀ p : ℤ × ℤ, p ≠ edgeKey n → p ≠ nearKey n → p ≠ farKey n →
        ((extremalHist G 2).map (fun p => ((p.1 : ℤ), (p.2 : ℤ)))).count p = 0)
  simp only [hist_count_fiber]
  have hEQ : ((fiber G (edgeKey n)).card : ℚ) = 3 * (n : ℚ)/2 := by
    rw [hE]; exact edge_count_rat G hG
  have hNQ : ((fiber G (nearKey n)).card : ℚ) = 3 * (n : ℚ) := by exact_mod_cast hN
  refine ⟨hEQ,hNQ,by linarith,?_⟩
  intro p hpe hpn hpf
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro D hD
  obtain ⟨hP,hK⟩ := Finset.mem_filter.mp hD
  rcases key_support G hG h5 hP with e | near | far
  · exact hpe (hK.symm.trans e)
  · exact hpn (hK.symm.trans near)
  · exact hpf (hK.symm.trans far)


/-- The two-defect extremal histogram depends only on the common vertex count. -/
theorem a16_pair_histogram_same_size (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : IsCubic G) (hGirth : (5 : ℕ∞) ≤ G.girth) (H : SimpleGraph (Fin n)) (hH : IsCubic H)
    (hHirth : (5 : ℕ∞) ≤ H.girth) : extremalHist G 2 = extremalHist H 2 := by
  classical
  let embed := fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ))
  have hinj : Function.Injective embed := by
    intro p q h
    apply Prod.ext
    · exact Int.ofNat.inj (congrArg Prod.fst h)
    · exact Int.ofNat.inj (congrArg Prod.snd h)
  apply Multiset.map_injective hinj
  apply Multiset.ext.mpr
  intro p
  obtain ⟨g₀,g₁,g₂,gother⟩ := a16_pair_histogram n G hG hGirth
  obtain ⟨h₀,h₁,h₂,hother⟩ := a16_pair_histogram n H hH hHirth
  by_cases he : p = (0, (n : ℤ) - 6)
  · subst p
    exact_mod_cast g₀.trans h₀.symm
  · by_cases hn : p = (2, (n : ℤ) - 7)
    · subst p
      exact_mod_cast g₁.trans h₁.symm
    · by_cases hf : p = (2, (n : ℤ) - 8)
      · subst p
        exact_mod_cast g₂.trans h₂.symm
      · exact (gother p he hn hf).trans (hother p he hn hf).symm


/-- No cycle edge set can be counted at a length strictly below girth. -/
theorem cycle_count_zero_below_girth {n : ℕ} (G : SimpleGraph (Fin n)) (length : ℕ)
    (h : length < G.girth) : cycleCount G length = 0 := by
  classical
  unfold cycleCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro edges he
  obtain ⟨u,w,hw,hl,_⟩ := (Finset.mem_filter.mp he).2
  have hg := G.girth_le_length hw
  rw [hl] at hg
  exact (not_lt_of_ge hg) h

end PhaseEncodedQGE.Supplement.GirthPairs

end PairCensusPacket

end

section
open scoped BigOperators ENat
open PhaseEncodedQGE PhaseEncodedQGE.Supplement

namespace PhaseEncodedQGE.Supplement.GirthTriples

theorem defect_degree_sum {n : ℕ} (G : SimpleGraph (Fin n))
    (D : Finset (Fin n)) (j : Fin n) :
    kdef G D j = ∑ v ∈ D, adjBit G j v := by
  classical
  have h : nbrs G j ∩ D = D.filter (fun v => G.Adj j v) := by
    ext x
    simp [nbrs, and_comm]
  rw [kdef, h, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : G.Adj j v <;> simp [adjBit, hv]

theorem defect_degree_le_card {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (j : Fin n) :
    kdef G D j ≤ D.card :=
  Finset.card_le_card Finset.inter_subset_right

theorem defect_degree_sum_cubic {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (D : Finset (Fin n)) : ∑ j, kdef G D j = 3 * D.card := by
  classical
  simp_rw [defect_degree_sum]
  rw [Finset.sum_comm]
  have hs (v : Fin n) : (∑ j : Fin n, adjBit G j v) = 3 := by
    calc
      _ = ∑ j : Fin n, adjBit G v j := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [adjBit, G.adj_comm j v]
      _ = kdef G Finset.univ v := (defect_degree_sum G Finset.univ v).symm
      _ = 3 := by simpa [kdef,degree] using hG v
  simp [hs, mul_comm]

theorem weight_partition {V : Type*} (s : Finset V) (f : V → ℕ) (g : ℕ → ℤ)
    (hf : ∀ j ∈ s, f j ≤ 3) :
    ∑ j ∈ s, g (f j) =
      (s.filter fun j => f j = 0).card * g 0 +
      (s.filter fun j => f j = 1).card * g 1 +
      (s.filter fun j => f j = 2).card * g 2 +
      (s.filter fun j => f j = 3).card * g 3 := by
  calc
    _ = ∑ j ∈ s, ((if f j = 0 then g 0 else 0) + (if f j = 1 then g 1 else 0) +
                   (if f j = 2 then g 2 else 0) + (if f j = 3 then g 3 else 0)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have bound := hf j hj
      interval_cases f j <;> simp
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem outside_total_and_incidences {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    {D : Finset (Fin n)} (hD : D.card = 3) :
    ((qout G D 0 : ℤ) + qout G D 1 + qout G D 2 + qout G D 3 = (n : ℤ) - 3) ∧
    ((qout G D 1 : ℤ) + 2 * qout G D 2 + 3 * qout G D 3 +
      (∑ j ∈ D, kdef G D j : ℕ) = 9) := by
  classical
  let S := Finset.univ \ D
  have hs (j : Fin n) (_ : j ∈ S) : kdef G D j ≤ 3 :=
    (defect_degree_le_card G D j).trans_eq hD
  have hpartition := weight_partition S (kdef G D) (fun _ => 1) hs
  have hc : S.card + 3 = n := by
    dsimp [S]
    rw [← hD, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin]
  have hS : (S.card : ℤ) = (n : ℤ) - 3 := by omega
  have hg := weight_partition S (kdef G D) (fun k => (k : ℤ)) hs
  have hAll := defect_degree_sum_cubic G hG D
  have hAdd := Finset.sum_sdiff (f := kdef G D) (Finset.subset_univ D)
  change (∑ j ∈ S, kdef G D j) + (∑ j ∈ D, kdef G D j) = (∑ j, kdef G D j) at hAdd
  have hAddZ : ((∑ j ∈ S, kdef G D j : ℕ) : ℤ) + (∑ j ∈ D, kdef G D j : ℕ) = 9 := by
    rw [hAll, hD] at hAdd
    exact_mod_cast hAdd
  refine ⟨?_,?_⟩
  · simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hpartition
    change (S.card : ℤ) = (qout G D 0 : ℤ) + qout G D 1 + qout G D 2 + qout G D 3 at hpartition
    exact hpartition.symm.trans hS
  · have hge : ((∑ j ∈ S, kdef G D j : ℕ) : ℤ) =
        (qout G D 1 : ℤ) + 2 * qout G D 2 + 3 * qout G D 3 := by
      rw [Nat.cast_sum]
      simpa only [qout, S, Nat.cast_zero, mul_zero, zero_add, Nat.cast_one,
        mul_one, Nat.cast_ofNat, mul_comm, zero_mul, one_mul] using hg
    rw [hge] at hAddZ
    exact hAddZ

/-- The three-defect outside formulas in terms of the inner incidence count and the two
upper outside degree counts. Both readings use integers before subtraction. -/
theorem outside_formula {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    {D : Finset (Fin n)} (hD : D.card = 3) :
    let e := (∑ j ∈ D, kdef G D j : ℕ)
    let R := (qout G D 2 : ℤ) + 3 * qout G D 3
    let w := R - 2 * qout G D 3
    (Eout G D : ℤ) = (n : ℤ) - 12 + e + R ∧
    oddOut G D = (-((n : ℤ) - 12 + e) - w, 3 * w - 9 + e) := by
  have ⟨h0,h1⟩ := outside_total_and_incidences G hG hD
  dsimp only [Eout, oddOut]
  simp only [Nat.cast_add]
  refine ⟨by omega, Prod.ext (by omega) (by omega)⟩

noncomputable def edgeNumber {n : ℕ} (G : SimpleGraph (Fin n)) (a b c : Fin n) : ℕ :=
  adjBit G a b + adjBit G a c + adjBit G b c

theorem triple_inside {n : ℕ} (G : SimpleGraph (Fin n)) (hg : 5 ≤ G.girth)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let D : Finset (Fin n) := {a,b,c}
    let e := edgeNumber G a b c
    e ≤ 2 ∧ (∑ j ∈ D, kdef G D j) = 2 * e ∧
    Ein G D = (if e = 0 then 3 else if e = 1 then 1 else 0) ∧
    oddIn G D = (if e = 0 then (-3,0) else if e = 1 then (-1,-2) else (0,-1)) := by
  classical
  let D : Finset (Fin n) := {a,b,c}
  have ha : a ∉ ({b,c} : Finset (Fin n)) := by simp [hab,hac]
  have hb : b ∉ ({c} : Finset (Fin n)) := by simp [hbc]
  have k (j : Fin n) : kdef G D j = adjBit G j a + (adjBit G j b + adjBit G j c) := by
    simp only [defect_degree_sum, D, Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton]
  have qa (r : ℕ) :
      qin G D r = (if kdef G D a = r then 1 else 0) +
        ((if kdef G D b = r then 1 else 0) + (if kdef G D c = r then 1 else 0)) := by
    simp only [qin, Finset.card_filter, D, Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton]
  let e := edgeNumber G a b c
  have dose : (∑ j ∈ D, kdef G D j) = kdef G D a + (kdef G D b + kdef G D c) := by
    change (∑ j ∈ ({a,b,c} : Finset (Fin n)), kdef G D j) = _
    rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton]
  change e ≤ 2 ∧ (∑ j ∈ D, kdef G D j) = 2 * e ∧
    Ein G D = (if e = 0 then 3 else if e = 1 then 1 else 0) ∧
    oddIn G D = (if e = 0 then (-3,0) else if e = 1 then (-1,-2) else (0,-1))
  rw [dose]
  simp only [Ein, oddIn, qa, k]
  have hba : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
  have hca : G.Adj c a ↔ G.Adj a c := G.adj_comm c a
  have hcb : G.Adj c b ↔ G.Adj b c := G.adj_comm c b
  by_cases eab : G.Adj a b <;> by_cases eac : G.Adj a c <;> by_cases ebc : G.Adj b c
  · exact (GirthPairs.triangle_excluded G hg eab ebc eac.symm).elim
  all_goals norm_num [e, edgeNumber, adjBit, hba,hca,hcb,eab,eac,ebc]

end PhaseEncodedQGE.Supplement.GirthTriples

end

section
open scoped BigOperators ENat
open PhaseEncodedQGE PhaseEncodedQGE.Supplement

namespace PhaseEncodedQGE.Supplement.GirthTriples

open Classical in
noncomputable def exteriorWitnesses {n : ℕ} (G : SimpleGraph (Fin n))
    (D : Finset (Fin n)) (u v : Fin n) : Finset (Fin n) :=
  (Finset.univ \ D).filter (fun x => G.Adj u x ∧ G.Adj v x)

theorem exterior_le_one {n : ℕ} (G : SimpleGraph (Fin n)) (hg : 5 ≤ G.girth)
    (D : Finset (Fin n)) {u v : Fin n} (hne : u ≠ v) :
    (exteriorWitnesses G D u v).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  simp only [exteriorWitnesses, Finset.mem_filter] at hx hy
  by_contra hxy
  exact GirthPairs.square_excluded G hg hne hxy hx.2.1 hx.2.2 hy.2.2 hy.2.1

theorem exterior_zero_adj {n : ℕ} (G : SimpleGraph (Fin n)) (hg : 5 ≤ G.girth)
    (D : Finset (Fin n)) {u v : Fin n} (he : G.Adj u v) :
    (exteriorWitnesses G D u v).card = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  simp only [exteriorWitnesses, Finset.mem_filter] at hx
  exact GirthPairs.triangle_excluded G hg he hx.2.2 hx.2.1.symm

theorem exterior_zero_inside_neighbor {n : ℕ} (G : SimpleGraph (Fin n)) (hg : 5 ≤ G.girth)
    {D : Finset (Fin n)} {u v x : Fin n} (hne : u ≠ v) (hx : x ∈ D)
    (hu : G.Adj u x) (hv : G.Adj v x) : (exteriorWitnesses G D u v).card = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y hy
  simp only [exteriorWitnesses, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hy
  exact GirthPairs.square_excluded G hg hne (fun e : x = y => hy.1 (e ▸ hx)) hu hv hy.2.2 hy.2.1

/-- A two-neighbor outside vertex contributes one pair witness and a
three-neighbor vertex contributes three, one for each pair of defects. -/
theorem exterior_count_pairs {n : ℕ} (G : SimpleGraph (Fin n)) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let D : Finset (Fin n) := {a,b,c}
    qout G D 2 + 3 * qout G D 3 =
      (exteriorWitnesses G D a b).card + (exteriorWitnesses G D a c).card +
      (exteriorWitnesses G D b c).card := by
  classical
  let D : Finset (Fin n) := {a,b,c}
  let S := Finset.univ \ D
  have ha : a ∉ ({b,c} : Finset (Fin n)) := by simp [hab,hac]
  have hb : b ∉ ({c} : Finset (Fin n)) := by simp [hbc]
  have sz : D.card = 3 := Finset.card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩
  have k (j : Fin n) : kdef G D j = adjBit G j a + (adjBit G j b + adjBit G j c) := by
    simp only [defect_degree_sum, D, Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton]
  let f (m : ℕ) : ℤ := if m = 2 then 1 else if m = 3 then 3 else 0
  have hh := weight_partition S (kdef G D) f
    (fun j _ => (defect_degree_le_card G D j).trans_eq sz)
  have hsum : (∑ j ∈ S, f (kdef G D j)) = (qout G D 2 : ℤ) + 3 * qout G D 3 := by
    norm_num [f, qout, S, mul_comm] at hh ⊢
    exact hh
  have point (j : Fin n) :
      f (kdef G D j) =
        ((if G.Adj a j ∧ G.Adj b j then 1 else 0) +
         (if G.Adj a j ∧ G.Adj c j then 1 else 0) +
         (if G.Adj b j ∧ G.Adj c j then 1 else 0) : ℤ) := by
    rw [k]
    simp only [adjBit, G.adj_comm j a, G.adj_comm j b, G.adj_comm j c]
    by_cases hja : G.Adj a j <;> by_cases hjb : G.Adj b j <;> by_cases hjc : G.Adj c j
    all_goals norm_num [hja,hjb,hjc,f]
  have summed :=
    Finset.sum_congr (s₁ := S) rfl (fun j _ => point j)
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at summed
  rw [hsum] at summed
  change (qout G D 2 : ℤ) + 3 * qout G D 3 =
    (exteriorWitnesses G D a b).card + (exteriorWitnesses G D a c).card +
    (exteriorWitnesses G D b c).card at summed
  exact_mod_cast summed

theorem overlap_bounds {n : ℕ} (G : SimpleGraph (Fin n)) (hg : 5 ≤ G.girth)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let D : Finset (Fin n) := {a,b,c}
    let e := edgeNumber G a b c
    let R := qout G D 2 + 3 * qout G D 3
    R ≤ 3 - e ∧ (e = 2 → R = 0) := by
  classical
  let D : Finset (Fin n) := {a,b,c}
  have am : a ∈ D := by simp [D]
  have bm : b ∈ D := by simp [D]
  have cm : c ∈ D := by simp [D]
  let ab := (exteriorWitnesses G D a b).card
  let ac := (exteriorWitnesses G D a c).card
  let bc := (exteriorWitnesses G D b c).card
  have hab1 : ab ≤ 1 := exterior_le_one G hg D hab
  have hac1 : ac ≤ 1 := exterior_le_one G hg D hac
  have hbc1 : bc ≤ 1 := exterior_le_one G hg D hbc
  have zero_ab (h : G.Adj a b) : ab = 0 := exterior_zero_adj G hg D h
  have zero_ac (h : G.Adj a c) : ac = 0 := exterior_zero_adj G hg D h
  have zero_bc (h : G.Adj b c) : bc = 0 := exterior_zero_adj G hg D h
  have through_a (h₁ : G.Adj a b) (h₂ : G.Adj a c) : bc = 0 :=
    exterior_zero_inside_neighbor G hg hbc am h₁.symm h₂.symm
  have through_b (h₁ : G.Adj a b) (h₂ : G.Adj b c) : ac = 0 :=
    exterior_zero_inside_neighbor G hg hac bm h₁ h₂.symm
  have through_c (h₁ : G.Adj a c) (h₂ : G.Adj b c) : ab = 0 :=
    exterior_zero_inside_neighbor G hg hab cm h₁ h₂
  change qout G D 2 + 3 * qout G D 3 ≤ 3 - edgeNumber G a b c ∧
    (edgeNumber G a b c = 2 → qout G D 2 + 3 * qout G D 3 = 0)
  have hr : qout G D 2 + 3 * qout G D 3 = ab + ac + bc :=
    exterior_count_pairs G hab hac hbc
  rw [hr]
  by_cases eab : G.Adj a b <;> by_cases eac : G.Adj a c <;> by_cases ebc : G.Adj b c
  all_goals
    norm_num [edgeNumber,adjBit,eab,eac,ebc]
  all_goals first
    | rw [zero_ab eab, zero_ac eac, through_a eab eac]; decide
    | rw [zero_ab eab, zero_bc ebc, through_b eab ebc]; decide
    | rw [zero_ac eac, zero_bc ebc, through_c eac ebc]; decide
    | rw [zero_ab eab, zero_ac eac, zero_bc ebc]
    | rw [zero_ab eab]; omega
    | rw [zero_ac eac]; omega
    | rw [zero_bc ebc]; omega
    | omega

end PhaseEncodedQGE.Supplement.GirthTriples

end

section
open scoped BigOperators ENat
open PhaseEncodedQGE PhaseEncodedQGE.Supplement

namespace PhaseEncodedQGE.Supplement.GirthTriples

noncomputable def tripleExtremalKey {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) :
    ℤ × ℤ := (Ein G D, Eout G D)

noncomputable def tripleOddKey {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) :
    (ℤ × ℤ) × (ℤ × ℤ) := (oddIn G D, oddOut G D)

/-- Joint support of the two readings. In the independent case, a common center
moves the odd-reading offset from three to one. -/
theorem triple_joint_support {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G) (hg : 5 ≤ G.girth)
    {D : Finset (Fin n)} (hD : D.card = 3) :
    (tripleExtremalKey G D = (0,(n : ℤ) - 8) ∧
      tripleOddKey G D = ((0,-1),(-((n : ℤ) - 8),-5))) ∨
    (∃ w : ℤ, 0 ≤ w ∧ w ≤ 2 ∧
      tripleExtremalKey G D = (1,(n : ℤ) - 10 + w) ∧
      tripleOddKey G D = ((-1,-2),(-((n : ℤ) - 10) - w,3*w - 7))) ∨
    (∃ r s : ℤ, 0 ≤ r ∧ r ≤ 3 ∧ (s = 0 ∨ s = 1 ∧ r = 3) ∧
      s = qout G D 3 ∧
      tripleExtremalKey G D = (3,(n : ℤ) - 12 + r) ∧
      tripleOddKey G D = ((-3,0),(-((n : ℤ) - 12) - (r-2*s),3*(r-2*s) - 9))) := by
  classical
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hD
  let D : Finset (Fin n) := {a,b,c}
  let e := edgeNumber G a b c
  let R := qout G D 2 + 3 * qout G D 3
  let s := qout G D 3
  have he : e ≤ 2 := (triple_inside G hg hab hac hbc).1
  have hi : (∑ j ∈ D, kdef G D j) = 2 * e := (triple_inside G hg hab hac hbc).2.1
  have hein : Ein G D = (if e = 0 then 3 else if e = 1 then 1 else 0) :=
    (triple_inside G hg hab hac hbc).2.2.1
  have hoddin : oddIn G D = (if e = 0 then (-3,0) else if e = 1 then (-1,-2) else (0,-1)) :=
    (triple_inside G hg hab hac hbc).2.2.2
  have hb : R ≤ 3 - e := (overlap_bounds G hg hab hac hbc).1
  have hz : e = 2 → R = 0 := (overlap_bounds G hg hab hac hbc).2
  have hsR : 3*s ≤ R := by dsimp [R,s]; omega
  have hE : (Eout G D : ℤ) = (n : ℤ) - 12 + 2 * (e : ℤ) + (R : ℤ) := by
    have h := (outside_formula G hG hD).1
    change (Eout G D : ℤ) = (n : ℤ) - 12 + (∑ j ∈ D, kdef G D j : ℕ) +
      ((qout G D 2 : ℤ) + 3 * qout G D 3) at h
    rw [hi] at h
    simpa [R,Nat.cast_add,Nat.cast_mul] using h
  have hO : oddOut G D =
      (-((n : ℤ) - 12 + 2 * (e : ℤ)) - ((R : ℤ) - 2*(s : ℤ)),
        3*((R : ℤ) - 2*(s : ℤ)) - 9 + 2 * (e : ℤ)) := by
    have h := (outside_formula G hG hD).2
    change oddOut G D =
      (-((n : ℤ)-12+(∑ j ∈ D,kdef G D j : ℕ))-((qout G D 2 : ℤ)+3*qout G D 3-2*qout G D 3),
         3*((qout G D 2 : ℤ)+3*qout G D 3-2*qout G D 3)-9+(∑ j ∈ D,kdef G D j : ℕ)) at h
    rw [hi] at h
    simpa [R,s,Nat.cast_add,Nat.cast_mul] using h
  change (tripleExtremalKey G D = (0,(n : ℤ) - 8) ∧
      tripleOddKey G D = ((0,-1),(-((n : ℤ) - 8),-5))) ∨
    (∃ w : ℤ, 0 ≤ w ∧ w ≤ 2 ∧
      tripleExtremalKey G D = (1,(n : ℤ) - 10 + w) ∧
      tripleOddKey G D = ((-1,-2),(-((n : ℤ) - 10) - w,3*w - 7))) ∨
    (∃ r s : ℤ, 0 ≤ r ∧ r ≤ 3 ∧ (s = 0 ∨ s = 1 ∧ r = 3) ∧
      s = qout G D 3 ∧
      tripleExtremalKey G D = (3,(n : ℤ) - 12 + r) ∧
      tripleOddKey G D = ((-3,0),(-((n : ℤ) - 12) - (r-2*s),3*(r-2*s) - 9)))
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with e0 | e1 | e2
  · refine Or.inr (Or.inr ⟨(R : ℤ),(s : ℤ),by omega,by omega,?_,rfl,?_,?_⟩)
    · omega
    · rw [tripleExtremalKey, hein, hE, e0]
      norm_num
    · rw [tripleOddKey, hoddin, hO, e0]
      norm_num
  · have hs0 : s = 0 := by omega
    refine Or.inr (Or.inl ⟨(R : ℤ),by omega,by omega,?_,?_⟩)
    · rw [tripleExtremalKey, hein, hE, e1]
      norm_num
      omega
    · rw [tripleOddKey, hoddin, hO, e1, hs0]
      norm_num
      constructor <;> omega
  · have hR0 : R = 0 := hz e2
    have hs0 : s = 0 := by omega
    refine Or.inl ⟨?_,?_⟩
    · rw [tripleExtremalKey, hein, hE, e2, hR0]
      norm_num
      omega
    · rw [tripleOddKey, hoddin, hO, e2, hR0, hs0]
      norm_num
      omega

private def triples (n : ℕ) : Finset (Finset (Fin n)) := Finset.univ.powersetCard 3

open Classical in
theorem extremal_count_filter {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℤ × ℤ) :
    ((extremalHist G 3).map (fun q => ((q.1 : ℤ),(q.2 : ℤ)))).count p =
      ((triples n).filter (fun D => tripleExtremalKey G D = p)).card := by
  rw [extremalHist, Multiset.map_map, Multiset.count_map]
  let A := (triples n).filter (fun D => p = tripleExtremalKey G D)
  change A.card = ((triples n).filter (fun D => tripleExtremalKey G D = p)).card
  congr 1
  ext D
  simp [A,eq_comm]

open Classical in
theorem odd_count_filter {n : ℕ} (G : SimpleGraph (Fin n)) (p : (ℤ × ℤ) × (ℤ × ℤ)) :
    (oddHist G 3).count p = ((triples n).filter (fun D => tripleOddKey G D = p)).card := by
  rw [oddHist, Multiset.count_map]
  let A := (triples n).filter (fun D => p = tripleOddKey G D)
  change A.card = ((triples n).filter (fun D => tripleOddKey G D = p)).card
  congr 1
  ext D
  simp [A,eq_comm]

theorem a16_three_extremal_support (n : ℕ) (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (hg : (5 : ℕ∞) ≤ G.girth) :
    ∀ p : ℤ × ℤ, p ≠ (0, (n : ℤ) - 8) → p ≠ (1, (n : ℤ) - 10) → p ≠ (1, (n : ℤ) - 9) →
      p ≠ (1, (n : ℤ) - 8) → p ≠ (3, (n : ℤ) - 12) → p ≠ (3, (n : ℤ) - 11) →
      p ≠ (3, (n : ℤ) - 10) → p ≠ (3, (n : ℤ) - 9) →
      ((extremalHist G 3).map (fun q => ((q.1 : ℤ),(q.2 : ℤ)))).count p = 0 := by
  classical
  have hg' : 5 ≤ G.girth := by exact_mod_cast hg
  intro p h0 h10 h11 h12 h30 h31 h32 h33
  rw [extremal_count_filter]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro D hD
  have hs : D.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hD).1).2
  have hk := (Finset.mem_filter.mp hD).2
  rcases triple_joint_support G hG hg' hs with ⟨he,_⟩ | ⟨w,hw0,hw2,he,_⟩ | ⟨r,s,hr0,hr3,_,_,he,_⟩
  · exact h0 (hk.symm.trans he)
  · have eq := hk.symm.trans he
    interval_cases w <;> norm_num at eq
    · exact h10 eq
    · exact h11 (eq.trans (Prod.ext rfl (show _ = (n : ℤ) - 9 by ring)))
    · exact h12 (eq.trans (Prod.ext rfl (show _ = (n : ℤ) - 8 by ring)))
  · have eq := hk.symm.trans he
    interval_cases r <;> norm_num at eq
    · exact h30 eq
    · exact h31 (eq.trans (Prod.ext rfl (show _ = (n : ℤ) - 11 by ring)))
    · exact h32 (eq.trans (Prod.ext rfl (show _ = (n : ℤ) - 10 by ring)))
    · exact h33 (eq.trans (Prod.ext rfl (show _ = (n : ℤ) - 9 by ring)))

theorem a16_three_odd_support (n : ℕ) (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (hg : (5 : ℕ∞) ≤ G.girth) :
    ∀ p : (ℤ × ℤ) × (ℤ × ℤ), p ≠ ((0, -1), (-((n : ℤ) - 8), -5)) →
      (∀ w : ℤ, 0 ≤ w → w ≤ 2 → p ≠ ((-1, -2), (-((n : ℤ) - 10) - w, 3 * w - 7))) →
      (∀ w : ℤ, 0 ≤ w → w ≤ 3 → p ≠ ((-3, 0), (-((n : ℤ) - 12) - w, 3 * w - 9))) →
      (oddHist G 3).count p = 0 := by
  classical
  have hg' : 5 ≤ G.girth := by exact_mod_cast hg
  intro p h0 h1 h3
  rw [odd_count_filter]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro D hD
  have hs : D.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hD).1).2
  have hk := (Finset.mem_filter.mp hD).2
  rcases triple_joint_support G hG hg' hs with ⟨_,ho⟩ | ⟨w,hw0,hw2,_,ho⟩ | ⟨r,s,hr0,hr3,hcase,_,_,ho⟩
  · exact h0 (hk.symm.trans ho)
  · exact h1 w hw0 hw2 (hk.symm.trans ho)
  · have hw0 : 0 ≤ r - 2*s := by rcases hcase with hs | ⟨hs,hr⟩ <;> omega
    have hw3 : r - 2*s ≤ 3 := by rcases hcase with hs | ⟨hs,hr⟩ <;> omega
    exact h3 _ hw0 hw3 (hk.symm.trans ho)

end PhaseEncodedQGE.Supplement.GirthTriples

end

section
open scoped BigOperators ENat
open PhaseEncodedQGE PhaseEncodedQGE.Supplement

namespace PhaseEncodedQGE.Supplement.GirthTriples

theorem erase_subset_nbrs_iff {n : ℕ} (G : SimpleGraph (Fin n))
    {D : Finset (Fin n)} (sz : D.card = 3) {j : Fin n} (hj : j ∈ D) :
    D.erase j ⊆ nbrs G j ↔ kdef G D j = 2 := by
  classical
  have hsubset : nbrs G j ∩ D ⊆ D.erase j := by
    intro x hx
    have hn := (Finset.mem_inter.mp hx).1
    have hne : x ≠ j := by
      intro e
      subst x
      simp [nbrs] at hn
    exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_inter.mp hx).2⟩
  have hcard : (D.erase j).card = 2 := by rw [Finset.card_erase_of_mem hj,sz]
  constructor
  · intro h
    have heq : nbrs G j ∩ D = D.erase j := by
      exact Finset.Subset.antisymm hsubset (fun x hxe =>
        Finset.mem_inter.mpr ⟨h hxe,Finset.mem_of_mem_erase hxe⟩)
    simpa [kdef, heq] using hcard
  · intro hv
    have heq : nbrs G j ∩ D = D.erase j :=
      Finset.eq_of_subset_of_card_le hsubset (by rw [hcard, ← kdef, hv])
    exact heq ▸ Finset.inter_subset_left

theorem path_center_unique {n : ℕ} (G : SimpleGraph (Fin n)) (hg : 5 ≤ G.girth)
    {D : Finset (Fin n)} (sz : D.card = 3) {x y : Fin n} (hx : x ∈ D) (hy : y ∈ D)
    (ex : D.erase x ⊆ nbrs G x) (ey : D.erase y ⊆ nbrs G y) : x = y := by
  classical
  by_contra hne
  have hyx : y ∈ D.erase x := Finset.mem_erase.mpr ⟨fun e => hne e.symm, hy⟩
  have hpos : 0 < ((D.erase x).erase y).card := by
    rw [Finset.card_erase_of_mem hyx, Finset.card_erase_of_mem hx, sz]
    decide
  obtain ⟨z,hz⟩ := Finset.card_pos.mp hpos
  have hz1 := Finset.mem_erase.mp hz
  have hzD := Finset.mem_erase.mp hz1.2
  have exy : G.Adj x y := by simpa [nbrs] using ex hyx
  have eyz : G.Adj y z := by
    simpa [nbrs] using ey (Finset.mem_erase.mpr ⟨hz1.1,hzD.2⟩)
  have exz : G.Adj x z := by simpa [nbrs] using ex hz1.2
  exact GirthPairs.triangle_excluded G hg exy eyz exz.symm

theorem path_center_iff_inside_zero {n : ℕ} (G : SimpleGraph (Fin n)) (hg : 5 ≤ G.girth)
    {D : Finset (Fin n)} (sz : D.card = 3) :
    (∃ j ∈ D, kdef G D j = 2) ↔ Ein G D = 0 := by
  classical
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp sz
  let D : Finset (Fin n) := {a,b,c}
  have ha : a ∉ ({b,c} : Finset (Fin n)) := by simp [hab,hac]
  have hb : b ∉ ({c} : Finset (Fin n)) := by simp [hbc]
  have k (j : Fin n) : kdef G D j = adjBit G j a + (adjBit G j b + adjBit G j c) := by
    simp only [defect_degree_sum, D, Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton]
  have hin := (triple_inside G hg hab hac hbc).2.2.1
  change (∃ j ∈ ({a,b,c} : Finset (Fin n)), kdef G D j = 2) ↔ Ein G D = 0
  rw [hin]
  simp only [Finset.mem_insert, Finset.mem_singleton, or_and_right, exists_or, exists_eq_left, k]
  have hba := G.adj_comm b a
  have hca := G.adj_comm c a
  have hcb := G.adj_comm c b
  by_cases eab : G.Adj a b <;> by_cases eac : G.Adj a c <;> by_cases ebc : G.Adj b c
  · exact (GirthPairs.triangle_excluded G hg eab ebc eac.symm).elim
  all_goals norm_num [edgeNumber, adjBit, hba,hca,hcb,eab,eac,ebc]

theorem path_triples_card {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G) (hg : 5 ≤ G.girth) :
    ((Finset.univ.powersetCard 3 : Finset (Finset (Fin n))).filter (fun D => Ein G D = 0)).card = 3 * n := by
  classical
  let wedges := (Finset.univ : Finset (Fin n)).sigma (fun w => (nbrs G w).powersetCard 2)
  let paths := (Finset.univ.powersetCard 3 : Finset (Finset (Fin n))).filter fun D => Ein G D = 0
  have outside (w : Fin n) (s : Finset (Fin n)) (hs : s ⊆ nbrs G w) : w ∉ s := by
    intro hw
    simpa [nbrs] using hs hw
  have hf : wedges.card = paths.card := by
    refine Finset.card_bij (fun p _ => insert p.1 p.2) ?_ ?_ ?_
    · rintro ⟨w,s⟩ hm
      have ⟨hsub,hs⟩ := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hm).2
      have hnot := outside w s hsub
      have hcard : (insert w s).card = 3 := by rw [Finset.card_insert_of_notMem hnot, hs]
      have hcenter := (erase_subset_nbrs_iff G hcard (Finset.mem_insert_self w s)).mp
        (by rwa [Finset.erase_insert hnot])
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hcard⟩,
        (path_center_iff_inside_zero G hg hcard).mp ⟨w,Finset.mem_insert_self _ _,hcenter⟩⟩
    · rintro ⟨x,s⟩ hxs ⟨y,t⟩ hyt equal
      change insert x s = insert y t at equal
      have ⟨hs,sc⟩ := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hxs).2
      have ⟨ht,_⟩ := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hyt).2
      have sz : (insert x s).card = 3 := by rw [Finset.card_insert_of_notMem (outside x s hs),sc]
      have ex : (insert x s).erase x ⊆ nbrs G x := by rwa [Finset.erase_insert (outside x s hs)]
      have ey : (insert x s).erase y ⊆ nbrs G y := by
        rw [equal, Finset.erase_insert (outside y t ht)]
        exact ht
      have hxy := path_center_unique G hg sz (Finset.mem_insert_self x s)
          (equal ▸ (Finset.mem_insert_self y t)) ex ey
      subst y
      have eqLeaves := congrArg (fun v : Finset (Fin n) => v.erase x) equal
      rw [Finset.erase_insert (outside x s hs),Finset.erase_insert (outside x t ht)] at eqLeaves
      subst t
      rfl
    · intro D hd
      have ⟨hm,h0⟩ := Finset.mem_filter.mp hd
      have sz := (Finset.mem_powersetCard.mp hm).2
      obtain ⟨w,hw,hk⟩ := (path_center_iff_inside_zero G hg sz).mpr h0
      refine ⟨⟨w,D.erase w⟩,Finset.mem_sigma.mpr ⟨Finset.mem_univ _,Finset.mem_powersetCard.mpr ?_⟩,
        Finset.insert_erase hw⟩
      exact ⟨(erase_subset_nbrs_iff G sz hw).mpr hk, by rw [Finset.card_erase_of_mem hw,sz]⟩
  have hcard (w : Fin n) : (nbrs G w).card = 3 := hG w
  have hw : wedges.card = 3*n := by
    simp [wedges,Finset.card_sigma,Finset.card_powersetCard,hcard,Nat.mul_comm]
  exact hf.symm.trans hw

theorem a16_path_bins (n : ℕ) (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (hg : (5 : ℕ∞) ≤ G.girth) :
    (((extremalHist G 3).map (fun q => ((q.1 : ℤ),(q.2 : ℤ)))).count (0, (n : ℤ)-8) : ℚ) = 3*(n : ℚ) ∧
    ((oddHist G 3).count ((0,-1),(-((n : ℤ)-8),-5)) : ℚ) = 3*(n : ℚ) := by
  classical
  have hg' : 5 ≤ G.girth := by exact_mod_cast hg
  have hcard := path_triples_card G hG hg'
  have E (D : Finset (Fin n)) (hs : D.card = 3) :
      tripleExtremalKey G D = (0,(n : ℤ)-8) ↔ Ein G D = 0 := by
    constructor
    · intro h
      have eq : (Ein G D : ℤ) = 0 := congrArg (fun p : ℤ × ℤ => p.1) h
      exact_mod_cast eq
    · intro h
      rcases triple_joint_support G hG hg' hs with ⟨he,_⟩ | ⟨w,_,_,he,_⟩ | ⟨r,s,_,_,_,_,he,_⟩
      · exact he
      all_goals
        have hs' := congrArg Prod.fst he
        simp [tripleExtremalKey,h] at hs'
  have O (D : Finset (Fin n)) (hs : D.card = 3) :
      tripleOddKey G D = ((0,-1),(-((n : ℤ)-8),-5)) ↔ Ein G D = 0 := by
    rcases triple_joint_support G hG hg' hs with ⟨he,ho⟩ | ⟨w,_,_,he,ho⟩ | ⟨r,s,_,_,_,_,he,ho⟩
    all_goals
      have he' := congrArg Prod.fst he
      simp [ho,tripleExtremalKey] at he' ⊢
      omega
  have extCard : ((extremalHist G 3).map (fun q => ((q.1 : ℤ),(q.2 : ℤ)))).count (0, (n : ℤ)-8) = 3*n := by
    rw [extremal_count_filter, ← hcard]
    congr 1
    ext D
    rw [Finset.mem_filter,Finset.mem_filter]
    let S := (Finset.univ : Finset (Fin n)).powersetCard 3
    change (D ∈ S ∧ _) ↔ (D ∈ S ∧ _)
    by_cases hm : D ∈ S
    · simpa only [hm,true_and] using E D (Finset.mem_powersetCard.mp hm).2
    · exact iff_of_false (fun h => hm h.1) (fun h => hm h.1)
  have oddCard : (oddHist G 3).count ((0,-1),(-((n : ℤ)-8),-5)) = 3*n := by
    rw [odd_count_filter, ← hcard]
    congr 1
    ext D
    rw [Finset.mem_filter,Finset.mem_filter]
    let S := (Finset.univ : Finset (Fin n)).powersetCard 3
    change (D ∈ S ∧ _) ↔ (D ∈ S ∧ _)
    by_cases hm : D ∈ S
    · simpa only [hm,true_and] using O D (Finset.mem_powersetCard.mp hm).2
    · exact iff_of_false (fun h => hm h.1) (fun h => hm h.1)
  exact ⟨by exact_mod_cast extCard, by exact_mod_cast oddCard⟩

end PhaseEncodedQGE.Supplement.GirthTriples

end

section
open scoped BigOperators ENat
open PhaseEncodedQGE PhaseEncodedQGE.Supplement

namespace PhaseEncodedQGE.Supplement.GirthTriples

theorem star_iff_full_outside {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    {D : Finset (Fin n)} (sz : D.card = 3) :
    (0 < qout G D 3) ↔ ∃ j, D = nbrs G j := by
  classical
  change 0 < ((Finset.univ \ D).filter (fun j => kdef G D j = 3)).card ↔ _
  rw [Finset.card_pos]
  constructor
  · rintro ⟨j, hj⟩
    have k := (Finset.mem_filter.mp hj).2
    have H : nbrs G j ∩ D = nbrs G j :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by
        change (nbrs G j).card ≤ kdef G D j
        rw [k]
        exact le_of_eq (hG j))
    have inclusion : nbrs G j ⊆ D := H ▸ Finset.inter_subset_right
    exact ⟨j, (Finset.eq_of_subset_of_card_le inclusion (by rw [sz]; exact (hG j).ge)).symm⟩
  · rintro ⟨j,rfl⟩
    refine ⟨j,Finset.mem_filter.mpr ⟨?_,?_⟩⟩
    · simp [nbrs]
    · simpa [kdef,degree] using hG j

theorem star_independent_bin {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G) (hg : 5 ≤ G.girth)
    {D : Finset (Fin n)} (sz : D.card = 3) (hs : 0 < qout G D 3) : Ein G D = 3 := by
  classical
  obtain ⟨w,rfl⟩ := (star_iff_full_outside G hG sz).mp hs
  let N := nbrs G w
  have inZero (j : Fin n) (hj : j ∈ N) : kdef G N j = 0 := by
    rw [defect_degree_sum]
    apply Finset.sum_eq_zero
    intro v hv
    have hwj : G.Adj w j := by simpa [N,nbrs] using hj
    have hwv : G.Adj w v := by simpa [N,nbrs] using hv
    have no : ¬ G.Adj j v := fun h => GirthPairs.triangle_excluded G hg hwj h hwv.symm
    simp [adjBit,no]
  have h0 : N.filter (fun j => kdef G N j = 0) = N :=
    Finset.filter_eq_self.mpr inZero
  have h3 : N.filter (fun j => kdef G N j = 3) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hk := Finset.mem_filter.mp hj
    rw [inZero j hk.1] at hk
    omega
  change (N.filter (fun j => kdef G N j = 0)).card + (N.filter (fun j => kdef G N j = 3)).card = 3
  rw [h0,h3,Finset.card_empty,add_zero]
  exact hG w

theorem star_triples_card {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G) (hg : 5 ≤ G.girth) :
    (((Finset.univ : Finset (Fin n)).powersetCard 3).filter (fun D => 0 < qout G D 3)).card = n := by
  classical
  let F := ((Finset.univ : Finset (Fin n)).powersetCard 3).filter (fun D => 0 < qout G D 3)
  have size (w : Fin n) : (nbrs G w).card = 3 := hG w
  have count : (Finset.univ : Finset (Fin n)).card = F.card := by
    refine Finset.card_bij (fun w _ => nbrs G w) ?_ ?_ ?_
    · intro w _
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,size w⟩,
        (star_iff_full_outside G hG (size w)).mpr ⟨w,rfl⟩⟩
    · intro u _ v _ same
      by_contra hne
      have bound := GirthPairs.codegree_le_one G hg hne
      change (nbrs G u ∩ nbrs G v).card ≤ 1 at bound
      rw [← same, Finset.inter_self, size] at bound
      omega
    · intro D hD
      have m := Finset.mem_filter.mp hD
      obtain ⟨w,hw⟩ := (star_iff_full_outside G hG (Finset.mem_powersetCard.mp m.1).2).mp m.2
      exact ⟨w,Finset.mem_univ _,hw.symm⟩
  simpa [Finset.card_univ] using count.symm

end PhaseEncodedQGE.Supplement.GirthTriples

end

section
open scoped BigOperators ENat
open PhaseEncodedQGE PhaseEncodedQGE.Supplement

namespace PhaseEncodedQGE.Supplement.GirthTriples

private def indExt (n : ℕ) (r : ℤ) : ℤ × ℤ := (3, (n : ℤ) - 12 + r)
private def indOdd (n : ℕ) (w : ℤ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((-3, 0), (-((n : ℤ) - 12) - w, 3 * w - 9))

/-- Vertex neighborhoods move from offset three in the extremal histogram
to offset one in the odd-reading histogram. The other triples in these bins
retain their offsets. -/
private theorem independent_shift {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : IsCubic G) (hg : 5 ≤ G.girth) {D : Finset (Fin n)} (hD : D.card = 3) :
    (tripleExtremalKey G D = indExt n 3 ↔ tripleOddKey G D = indOdd n 3 ∨ 0 < qout G D 3) ∧
    (tripleOddKey G D = indOdd n 1 ↔ tripleExtremalKey G D = indExt n 1 ∨ 0 < qout G D 3) ∧
    (0 < qout G D 3 → tripleExtremalKey G D = indExt n 3 ∧ tripleOddKey G D = indOdd n 1) := by
  rcases triple_joint_support G hG hg hD with ⟨he,ho⟩ | ⟨w,_,_,he,ho⟩ | ⟨r,s,_,_,hs,hsq,he,ho⟩
  · have hNo : ¬ 0 < qout G D 3 := by
      intro hh
      have h3 := star_independent_bin G hG hg hD hh
      have e : (Ein G D : ℤ) = 0 := congrArg (fun p : ℤ × ℤ => p.1) he
      omega
    simp [hNo, he, ho, indExt, indOdd]
  · have hNo : ¬ 0 < qout G D 3 := by
      intro hh
      have h3 := star_independent_bin G hG hg hD hh
      have e : (Ein G D : ℤ) = 1 := congrArg (fun p : ℤ × ℤ => p.1) he
      omega
    simp [hNo, he, ho, indExt, indOdd]
  · rcases hs with hs | ⟨hs,hr⟩
    · have z : ¬ 0 < qout G D 3 := by omega
      rw [hs] at ho
      rw [he,ho]
      simp only [indExt,indOdd,Prod.mk.injEq,true_and,or_false,z,IsEmpty.forall_iff]
      constructor
      · omega
      · constructor
        · omega
        · trivial
    · have hp : 0 < qout G D 3 := by omega
      rw [hr] at he
      rw [hs,hr] at ho
      norm_num at he ho
      simp [he,ho,indExt,indOdd,hp]

private theorem card_partition {α : Type*} (S : Finset α) (P Q R : α → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (covers : ∀ x ∈ S, R x ↔ P x ∨ Q x)
    (separate : ∀ x ∈ S, P x → Q x → False) :
    (S.filter R).card = (S.filter P).card + (S.filter Q).card := by
  classical
  have disj : Disjoint (S.filter P) (S.filter Q) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact separate x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  rw [← Finset.card_union_of_disjoint disj]
  congr 1
  ext x
  simp only [Finset.mem_union,Finset.mem_filter]
  by_cases h : x ∈ S
  · simp only [h,true_and]
    exact covers x h
  · simp [h]

theorem a16_star_adjustments (n : ℕ) (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (hg : (5 : ℕ∞) ≤ G.girth) :
    (oddHist G 3).count (indOdd n 1) =
      (((extremalHist G 3).map (fun p => ((p.1 : ℤ), (p.2 : ℤ)))).count (indExt n 1)) + n ∧
    (oddHist G 3).count (indOdd n 3) + n =
      ((extremalHist G 3).map (fun p => ((p.1 : ℤ), (p.2 : ℤ)))).count (indExt n 3) := by
  classical
  have hg' : 5 ≤ G.girth := by exact_mod_cast hg
  let T := (Finset.univ : Finset (Fin n)).powersetCard 3
  let Star (D : Finset (Fin n)) := 0 < qout G D 3
  have size (D : Finset (Fin n)) (h : D ∈ T) : D.card = 3 :=
    (Finset.mem_powersetCard.mp h).2
  have ns : (T.filter Star).card = n := star_triples_card G hG hg'
  have cover1 (D : Finset (Fin n)) (h : D ∈ T) :
      (tripleOddKey G D = indOdd n 1) ↔ tripleExtremalKey G D = indExt n 1 ∨ Star D :=
    (independent_shift G hG hg' (size D h)).2.1
  have disj1 (D : Finset (Fin n)) (h : D ∈ T)
      (H : tripleExtremalKey G D = indExt n 1) (hs : Star D) : False := by
    have J := ((independent_shift G hG hg' (size D h)).2.2 hs).1
    have E := congrArg (fun p : ℤ × ℤ => p.2) (H.symm.trans J)
    simp only [indExt] at E
    omega
  have cover3 (D : Finset (Fin n)) (h : D ∈ T) :
      (tripleExtremalKey G D = indExt n 3) ↔ tripleOddKey G D = indOdd n 3 ∨ Star D :=
    (independent_shift G hG hg' (size D h)).1
  have disj3 (D : Finset (Fin n)) (h : D ∈ T)
      (H : tripleOddKey G D = indOdd n 3) (hs : Star D) : False := by
    have J := ((independent_shift G hG hg' (size D h)).2.2 hs).2
    have E := congrArg (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.2.1) (H.symm.trans J)
    simp only [indOdd] at E
    omega
  constructor
  · rw [odd_count_filter,extremal_count_filter]
    have h := card_partition T _ Star _ cover1 disj1
    rw [ns] at h
    exact h
  · rw [odd_count_filter,extremal_count_filter]
    have h := card_partition T _ Star _ cover3 disj3
    rw [ns] at h
    exact h.symm

end PhaseEncodedQGE.Supplement.GirthTriples

end

section
open scoped BigOperators ENat
open PhaseEncodedQGE PhaseEncodedQGE.Supplement

namespace PhaseEncodedQGE.Supplement.GirthTriples

theorem a16_one_edge_reading_conversion (n : ℕ) (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (hg : (5 : ℕ∞) ≤ G.girth) (w : ℤ) :
    (oddHist G 3).count ((-1,-2),(-((n : ℤ)-10)-w,3*w-7)) =
      ((extremalHist G 3).map (fun p => ((p.1 : ℤ), (p.2 : ℤ)))).count (1,(n : ℤ)-10+w) := by
  classical
  have hg' : 5 ≤ G.girth := by exact_mod_cast hg
  rw [odd_count_filter, extremal_count_filter]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro D hD
  have hCard := (Finset.mem_powersetCard.mp
    (show D ∈ ((Finset.univ : Finset (Fin n)).powersetCard 3) from hD)).2
  rcases triple_joint_support G hG hg' hCard with ⟨he,ho⟩ | ⟨r,_,_,he,ho⟩ | ⟨r,s,_,_,_,_,he,ho⟩
  · simp [he,ho]
  · rw [he,ho]
    simp only [Prod.mk.injEq,true_and]
    omega
  · simp [he,ho]

theorem a16_independent_unchanged (n : ℕ) (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (hg : (5 : ℕ∞) ≤ G.girth) (w : ℤ) (h₁ : w ≠ 1) (h₃ : w ≠ 3) :
    (oddHist G 3).count ((-3,0),(-((n : ℤ)-12)-w,3*w-9)) =
      ((extremalHist G 3).map (fun p => ((p.1 : ℤ), (p.2 : ℤ)))).count (3,(n : ℤ)-12+w) := by
  classical
  have hg' : 5 ≤ G.girth := by exact_mod_cast hg
  rw [odd_count_filter, extremal_count_filter]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro D hD
  have hCard := (Finset.mem_powersetCard.mp
    (show D ∈ ((Finset.univ : Finset (Fin n)).powersetCard 3) from hD)).2
  rcases triple_joint_support G hG hg' hCard with ⟨he,ho⟩ | ⟨r,_,_,he,ho⟩ | ⟨r,s,_,_,hs,_,he,ho⟩
  · simp [he,ho]
  · simp [he,ho]
  · rw [he,ho]
    simp only [Prod.mk.injEq,true_and]
    rcases hs with hs | ⟨hs,hr⟩ <;> omega

end PhaseEncodedQGE.Supplement.GirthTriples

end

section
open scoped ENat
open PhaseEncodedQGE PhaseEncodedQGE.Supplement

namespace PhaseEncodedQGE.Supplement.GirthTriples

/-- The exact odd-reading table follows from the exact extremal table. The
only multiplicity adjustment is the relocation of vertex neighborhoods. -/
theorem odd_table_of_extremal_table :
  (
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      PhaseEncodedQGE.IsCubic G →
        (5 : ℕ∞) ≤ ↑G.girth →
          (↑(Multiset.count ((0 : ℤ), ↑n - (8 : ℤ))
                    (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                (3 : ℚ) * ↑n ∧
              ↑(Multiset.count ((1 : ℤ), ↑n - (10 : ℤ))
                      (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                  (3 / 2 : ℚ) * ↑n * (↑n - (14 : ℚ)) + (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) ∧
                ↑(Multiset.count ((1 : ℤ), ↑n - (9 : ℤ))
                        (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                    (12 : ℚ) * ↑n - (10 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) ∧
                  ↑(Multiset.count ((1 : ℤ), ↑n - (8 : ℤ))
                          (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                      (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) ∧
                    ↑(Multiset.count ((3 : ℤ), ↑n - (12 : ℤ))
                            (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                        ↑(n.choose (3 : ℕ)) - (9 / 2 : ℚ) * ↑n ^ (2 : ℕ) + (41 : ℚ) * ↑n -
                            (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) -
                          (2 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) ∧
                      ↑(Multiset.count ((3 : ℤ), ↑n - (11 : ℤ))
                              (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                          (3 : ℚ) * ↑n ^ (2 : ℕ) - (48 : ℚ) * ↑n +
                              (10 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) +
                            (6 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) ∧
                        ↑(Multiset.count ((3 : ℤ), ↑n - (10 : ℤ))
                                (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                            (12 : ℚ) * ↑n - (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) -
                              (6 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) ∧
                          ↑(Multiset.count ((3 : ℤ), ↑n - (9 : ℤ))
                                  (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2))
                                    (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                              ↑n + (2 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) ∧
                            ∀ (p : ℤ × ℤ),
                              p ≠ ((0 : ℤ), ↑n - (8 : ℤ)) →
                                p ≠ ((1 : ℤ), ↑n - (10 : ℤ)) →
                                  p ≠ ((1 : ℤ), ↑n - (9 : ℤ)) →
                                    p ≠ ((1 : ℤ), ↑n - (8 : ℤ)) →
                                      p ≠ ((3 : ℤ), ↑n - (12 : ℤ)) →
                                        p ≠ ((3 : ℤ), ↑n - (11 : ℤ)) →
                                          p ≠ ((3 : ℤ), ↑n - (10 : ℤ)) →
                                            p ≠ ((3 : ℤ), ↑n - (9 : ℤ)) →
                                              Multiset.count p
                                                  (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2))
                                                    (PhaseEncodedQGE.extremalHist G (3 : ℕ))) =
                                                (0 : ℕ)) →
            ↑(Multiset.count (((0 : ℤ), (-1 : ℤ)), -(↑n - (8 : ℤ)), (-5 : ℤ)) (PhaseEncodedQGE.oddHist G (3 : ℕ))) =
                (3 : ℚ) * ↑n ∧
              ↑(Multiset.count (((-1 : ℤ), (-2 : ℤ)), -(↑n - (10 : ℤ)) - (0 : ℤ), (3 : ℤ) * (0 : ℤ) - (7 : ℤ))
                      (PhaseEncodedQGE.oddHist G (3 : ℕ))) =
                  (3 / 2 : ℚ) * ↑n * (↑n - (14 : ℚ)) + (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) ∧
                ↑(Multiset.count (((-1 : ℤ), (-2 : ℤ)), -(↑n - (10 : ℤ)) - (1 : ℤ), (3 : ℤ) * (1 : ℤ) - (7 : ℤ))
                        (PhaseEncodedQGE.oddHist G (3 : ℕ))) =
                    (12 : ℚ) * ↑n - (10 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) ∧
                  ↑(Multiset.count (((-1 : ℤ), (-2 : ℤ)), -(↑n - (10 : ℤ)) - (2 : ℤ), (3 : ℤ) * (2 : ℤ) - (7 : ℤ))
                          (PhaseEncodedQGE.oddHist G (3 : ℕ))) =
                      (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) ∧
                    ↑(Multiset.count (((-3 : ℤ), (0 : ℤ)), -(↑n - (12 : ℤ)) - (0 : ℤ), (3 : ℤ) * (0 : ℤ) - (9 : ℤ))
                            (PhaseEncodedQGE.oddHist G (3 : ℕ))) =
                        ↑(n.choose (3 : ℕ)) - (9 / 2 : ℚ) * ↑n ^ (2 : ℕ) + (41 : ℚ) * ↑n -
                            (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) -
                          (2 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) ∧
                      ↑(Multiset.count (((-3 : ℤ), (0 : ℤ)), -(↑n - (12 : ℤ)) - (1 : ℤ), (3 : ℤ) * (1 : ℤ) - (9 : ℤ))
                              (PhaseEncodedQGE.oddHist G (3 : ℕ))) =
                          (3 : ℚ) * ↑n ^ (2 : ℕ) - (48 : ℚ) * ↑n +
                                (10 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) +
                              (6 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) +
                            ↑n ∧
                        ↑(Multiset.count (((-3 : ℤ), (0 : ℤ)), -(↑n - (12 : ℤ)) - (2 : ℤ), (3 : ℤ) * (2 : ℤ) - (9 : ℤ))
                                (PhaseEncodedQGE.oddHist G (3 : ℕ))) =
                            (12 : ℚ) * ↑n - (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) -
                              (6 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) ∧
                          ↑(Multiset.count (((-3 : ℤ), (0 : ℤ)), -(↑n - (12 : ℤ)) - (3 : ℤ), (3 : ℤ) * (3 : ℤ) - (9 : ℤ))
                                  (PhaseEncodedQGE.oddHist G (3 : ℕ))) =
                              (2 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) ∧
                            ∀ (p : (ℤ × ℤ) × ℤ × ℤ),
                              p ≠ (((0 : ℤ), (-1 : ℤ)), -(↑n - (8 : ℤ)), (-5 : ℤ)) →
                                (∀ (w : ℤ),
                                    (0 : ℤ) ≤ w →
                                      w ≤ (2 : ℤ) →
                                        p ≠ (((-1 : ℤ), (-2 : ℤ)), -(↑n - (10 : ℤ)) - w, (3 : ℤ) * w - (7 : ℤ))) →
                                  (∀ (w : ℤ),
                                      (0 : ℤ) ≤ w →
                                        w ≤ (3 : ℤ) →
                                          p ≠ (((-3 : ℤ), (0 : ℤ)), -(↑n - (12 : ℤ)) - w, (3 : ℤ) * w - (9 : ℤ))) →
                                    Multiset.count p (PhaseEncodedQGE.oddHist G (3 : ℕ)) = (0 : ℕ)
  ) := by
  intro n G hG hg table
  rcases table with ⟨_, h10,h11,h12,h30,h31,h32,h33,_⟩
  have shifts := a16_star_adjustments n G hG hg
  let E := ((extremalHist G 3).map (fun p => ((p.1 : ℤ), (p.2 : ℤ))))
  have sh1 : ((oddHist G 3).count ((-3,0),(-((n : ℤ)-12)-1,3*1-9)) : ℚ) =
      (E.count (3,(n : ℤ)-12+1) : ℚ) + (n : ℚ) := by
    have h : (oddHist G 3).count ((-3,0),(-((n : ℤ)-12)-1,3*1-9)) =
        E.count (3,(n : ℤ)-12+1) + n := shifts.1
    exact_mod_cast h
  have sh3 : ((oddHist G 3).count ((-3,0),(-((n : ℤ)-12)-3,3*3-9)) : ℚ) + (n : ℚ) =
      (E.count (3,(n : ℤ)-12+3) : ℚ) := by
    have h : (oddHist G 3).count ((-3,0),(-((n : ℤ)-12)-3,3*3-9)) + n =
        E.count (3,(n : ℤ)-12+3) := shifts.2
    exact_mod_cast h
  refine ⟨(a16_path_bins n G hG hg).2,?_,?_,?_,?_,?_,?_,?_,a16_three_odd_support n G hG hg⟩
  · calc
      _ = (E.count (1,(n : ℤ)-10+0) : ℚ) := by
        exact_mod_cast (a16_one_edge_reading_conversion n G hG hg (0 : ℤ))
      _ = _ := by
        rw [(show (n : ℤ)-10+0 = (n : ℤ)-10 by ring)]
        exact h10
  · calc
      _ = (E.count (1,(n : ℤ)-10+1) : ℚ) := by
        exact_mod_cast (a16_one_edge_reading_conversion n G hG hg (1 : ℤ))
      _ = _ := by
        rw [(show (n : ℤ)-10+1 = (n : ℤ)-9 by ring)]
        exact h11
  · calc
      _ = (E.count (1,(n : ℤ)-10+2) : ℚ) := by
        exact_mod_cast (a16_one_edge_reading_conversion n G hG hg (2 : ℤ))
      _ = _ := by
        rw [(show (n : ℤ)-10+2 = (n : ℤ)-8 by ring)]
        exact h12
  · calc
      _ = (E.count (3,(n : ℤ)-12+0) : ℚ) := by
        exact_mod_cast (a16_independent_unchanged n G hG hg (0 : ℤ) (by decide) (by decide))
      _ = _ := by
        rw [(show (n : ℤ)-12+0 = (n : ℤ)-12 by ring)]
        exact h30
  · rw [(show (n : ℤ)-12+1 = (n : ℤ)-11 by ring)] at sh1
    rw [sh1]
    exact congrArg (· + (n : ℚ)) h31
  · calc
      _ = (E.count (3,(n : ℤ)-12+2) : ℚ) := by
        exact_mod_cast (a16_independent_unchanged n G hG hg (2 : ℤ) (by decide) (by decide))
      _ = _ := by
        rw [(show (n : ℤ)-12+2 = (n : ℤ)-10 by ring)]
        exact h32
  · rw [(show (n : ℤ)-12+3 = (n : ℤ)-9 by ring)] at sh3
    change (E.count (3,(n : ℤ)-9) : ℚ) = (n : ℚ) + 2 * (cycleCount G 6 : ℚ) at h33
    rw [h33] at sh3
    linarith

end PhaseEncodedQGE.Supplement.GirthTriples

end

section
open scoped ENat
open PhaseEncodedQGE PhaseEncodedQGE.Supplement

namespace PhaseEncodedQGE.Supplement.GirthTriples

/-- All of the odd readings and consequences follow from the exact extremal table. -/
theorem a16_iff_extremal_table :
  (
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        PhaseEncodedQGE.IsCubic G →
          (5 : ℕ∞) ≤ ↑G.girth →
            (↑(Multiset.count ((0 : ℤ), ↑n - (6 : ℤ))
                      (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (2 : ℕ)))) =
                  (3 : ℚ) * ↑n / (2 : ℚ) ∧
                ↑(Multiset.count ((2 : ℤ), ↑n - (7 : ℤ))
                        (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (2 : ℕ)))) =
                    (3 : ℚ) * ↑n ∧
                  ↑(Multiset.count ((2 : ℤ), ↑n - (8 : ℤ))
                          (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (2 : ℕ)))) =
                      ↑(n.choose (2 : ℕ)) - (9 : ℚ) * ↑n / (2 : ℚ) ∧
                    ∀ (p : ℤ × ℤ),
                      p ≠ ((0 : ℤ), ↑n - (6 : ℤ)) →
                        p ≠ ((2 : ℤ), ↑n - (7 : ℤ)) →
                          p ≠ ((2 : ℤ), ↑n - (8 : ℤ)) →
                            Multiset.count p
                                (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (2 : ℕ))) =
                              (0 : ℕ)) ∧
              (↑(Multiset.count ((0 : ℤ), ↑n - (8 : ℤ))
                        (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                    (3 : ℚ) * ↑n ∧
                  ↑(Multiset.count ((1 : ℤ), ↑n - (10 : ℤ))
                          (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                      (3 / 2 : ℚ) * ↑n * (↑n - (14 : ℚ)) + (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) ∧
                    ↑(Multiset.count ((1 : ℤ), ↑n - (9 : ℤ))
                            (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                        (12 : ℚ) * ↑n - (10 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) ∧
                      ↑(Multiset.count ((1 : ℤ), ↑n - (8 : ℤ))
                              (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                          (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) ∧
                        ↑(Multiset.count ((3 : ℤ), ↑n - (12 : ℤ))
                                (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                            ↑(n.choose (3 : ℕ)) - (9 / 2 : ℚ) * ↑n ^ (2 : ℕ) + (41 : ℚ) * ↑n -
                                (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) -
                              (2 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) ∧
                          ↑(Multiset.count ((3 : ℤ), ↑n - (11 : ℤ))
                                  (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2))
                                    (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                              (3 : ℚ) * ↑n ^ (2 : ℕ) - (48 : ℚ) * ↑n +
                                  (10 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) +
                                (6 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) ∧
                            ↑(Multiset.count ((3 : ℤ), ↑n - (10 : ℤ))
                                    (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2))
                                      (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                                (12 : ℚ) * ↑n - (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) -
                                  (6 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) ∧
                              ↑(Multiset.count ((3 : ℤ), ↑n - (9 : ℤ))
                                      (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2))
                                        (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                                  ↑n + (2 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) ∧
                                ∀ (p : ℤ × ℤ),
                                  p ≠ ((0 : ℤ), ↑n - (8 : ℤ)) →
                                    p ≠ ((1 : ℤ), ↑n - (10 : ℤ)) →
                                      p ≠ ((1 : ℤ), ↑n - (9 : ℤ)) →
                                        p ≠ ((1 : ℤ), ↑n - (8 : ℤ)) →
                                          p ≠ ((3 : ℤ), ↑n - (12 : ℤ)) →
                                            p ≠ ((3 : ℤ), ↑n - (11 : ℤ)) →
                                              p ≠ ((3 : ℤ), ↑n - (10 : ℤ)) →
                                                p ≠ ((3 : ℤ), ↑n - (9 : ℤ)) →
                                                  Multiset.count p
                                                      (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2))
                                                        (PhaseEncodedQGE.extremalHist G (3 : ℕ))) =
                                                    (0 : ℕ)) ∧
                (↑(Multiset.count (((0 : ℤ), (-1 : ℤ)), -(↑n - (8 : ℤ)), (-5 : ℤ)) (PhaseEncodedQGE.oddHist G (3 : ℕ))) =
                      (3 : ℚ) * ↑n ∧
                    ↑(Multiset.count (((-1 : ℤ), (-2 : ℤ)), -(↑n - (10 : ℤ)) - (0 : ℤ), (3 : ℤ) * (0 : ℤ) - (7 : ℤ))
                            (PhaseEncodedQGE.oddHist G (3 : ℕ))) =
                        (3 / 2 : ℚ) * ↑n * (↑n - (14 : ℚ)) + (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) ∧
                      ↑(Multiset.count (((-1 : ℤ), (-2 : ℤ)), -(↑n - (10 : ℤ)) - (1 : ℤ), (3 : ℤ) * (1 : ℤ) - (7 : ℤ))
                              (PhaseEncodedQGE.oddHist G (3 : ℕ))) =
                          (12 : ℚ) * ↑n - (10 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) ∧
                        ↑(Multiset.count (((-1 : ℤ), (-2 : ℤ)), -(↑n - (10 : ℤ)) - (2 : ℤ), (3 : ℤ) * (2 : ℤ) - (7 : ℤ))
                                (PhaseEncodedQGE.oddHist G (3 : ℕ))) =
                            (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) ∧
                          ↑(Multiset.count (((-3 : ℤ), (0 : ℤ)), -(↑n - (12 : ℤ)) - (0 : ℤ), (3 : ℤ) * (0 : ℤ) - (9 : ℤ))
                                  (PhaseEncodedQGE.oddHist G (3 : ℕ))) =
                              ↑(n.choose (3 : ℕ)) - (9 / 2 : ℚ) * ↑n ^ (2 : ℕ) + (41 : ℚ) * ↑n -
                                  (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) -
                                (2 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) ∧
                            ↑(Multiset.count (((-3 : ℤ), (0 : ℤ)), -(↑n - (12 : ℤ)) - (1 : ℤ), (3 : ℤ) * (1 : ℤ) - (9 : ℤ))
                                    (PhaseEncodedQGE.oddHist G (3 : ℕ))) =
                                (3 : ℚ) * ↑n ^ (2 : ℕ) - (48 : ℚ) * ↑n +
                                      (10 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) +
                                    (6 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) +
                                  ↑n ∧
                              ↑(Multiset.count
                                      (((-3 : ℤ), (0 : ℤ)), -(↑n - (12 : ℤ)) - (2 : ℤ), (3 : ℤ) * (2 : ℤ) - (9 : ℤ))
                                      (PhaseEncodedQGE.oddHist G (3 : ℕ))) =
                                  (12 : ℚ) * ↑n - (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) -
                                    (6 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) ∧
                                ↑(Multiset.count
                                        (((-3 : ℤ), (0 : ℤ)), -(↑n - (12 : ℤ)) - (3 : ℤ), (3 : ℤ) * (3 : ℤ) - (9 : ℤ))
                                        (PhaseEncodedQGE.oddHist G (3 : ℕ))) =
                                    (2 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) ∧
                                  ∀ (p : (ℤ × ℤ) × ℤ × ℤ),
                                    p ≠ (((0 : ℤ), (-1 : ℤ)), -(↑n - (8 : ℤ)), (-5 : ℤ)) →
                                      (∀ (w : ℤ),
                                          (0 : ℤ) ≤ w →
                                            w ≤ (2 : ℤ) →
                                              p ≠ (((-1 : ℤ), (-2 : ℤ)), -(↑n - (10 : ℤ)) - w, (3 : ℤ) * w - (7 : ℤ))) →
                                        (∀ (w : ℤ),
                                            (0 : ℤ) ≤ w →
                                              w ≤ (3 : ℤ) →
                                                p ≠ (((-3 : ℤ), (0 : ℤ)), -(↑n - (12 : ℤ)) - w, (3 : ℤ) * w - (9 : ℤ))) →
                                          Multiset.count p (PhaseEncodedQGE.oddHist G (3 : ℕ)) = (0 : ℕ)) ∧
                  ∀ (H : SimpleGraph (Fin n)),
                    PhaseEncodedQGE.IsCubic H →
                      (5 : ℕ∞) ≤ ↑H.girth →
                        PhaseEncodedQGE.extremalHist G (2 : ℕ) = PhaseEncodedQGE.extremalHist H (2 : ℕ) ∧
                          (PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ) =
                                PhaseEncodedQGE.Supplement.cycleCount H (5 : ℕ) →
                              PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ) =
                                  PhaseEncodedQGE.Supplement.cycleCount H (6 : ℕ) →
                                PhaseEncodedQGE.extremalHist G (3 : ℕ) = PhaseEncodedQGE.extremalHist H (3 : ℕ) ∧
                                  PhaseEncodedQGE.oddHist G (3 : ℕ) = PhaseEncodedQGE.oddHist H (3 : ℕ)) ∧
                            (PhaseEncodedQGE.extremalHist G (3 : ℕ) = PhaseEncodedQGE.extremalHist H (3 : ℕ) →
                                PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ) =
                                    PhaseEncodedQGE.Supplement.cycleCount H (5 : ℕ) ∧
                                  PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ) =
                                    PhaseEncodedQGE.Supplement.cycleCount H (6 : ℕ)) ∧
                              (PhaseEncodedQGE.oddHist G (3 : ℕ) = PhaseEncodedQGE.oddHist H (3 : ℕ) →
                                  PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ) =
                                      PhaseEncodedQGE.Supplement.cycleCount H (5 : ℕ) ∧
                                    PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ) =
                                      PhaseEncodedQGE.Supplement.cycleCount H (6 : ℕ)) ∧
                                ((7 : ℕ∞) ≤ ↑G.girth →
                                  (7 : ℕ∞) ≤ ↑H.girth →
                                    PhaseEncodedQGE.extremalHist G (3 : ℕ) = PhaseEncodedQGE.extremalHist H (3 : ℕ) ∧
                                      PhaseEncodedQGE.oddHist G (3 : ℕ) = PhaseEncodedQGE.oddHist H (3 : ℕ))) ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        PhaseEncodedQGE.IsCubic G →
          (5 : ℕ∞) ≤ ↑G.girth →
            ↑(Multiset.count ((0 : ℤ), ↑n - (8 : ℤ))
                    (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                (3 : ℚ) * ↑n ∧
              ↑(Multiset.count ((1 : ℤ), ↑n - (10 : ℤ))
                      (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                  (3 / 2 : ℚ) * ↑n * (↑n - (14 : ℚ)) + (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) ∧
                ↑(Multiset.count ((1 : ℤ), ↑n - (9 : ℤ))
                        (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                    (12 : ℚ) * ↑n - (10 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) ∧
                  ↑(Multiset.count ((1 : ℤ), ↑n - (8 : ℤ))
                          (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                      (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) ∧
                    ↑(Multiset.count ((3 : ℤ), ↑n - (12 : ℤ))
                            (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                        ↑(n.choose (3 : ℕ)) - (9 / 2 : ℚ) * ↑n ^ (2 : ℕ) + (41 : ℚ) * ↑n -
                            (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) -
                          (2 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) ∧
                      ↑(Multiset.count ((3 : ℤ), ↑n - (11 : ℤ))
                              (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                          (3 : ℚ) * ↑n ^ (2 : ℕ) - (48 : ℚ) * ↑n +
                              (10 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) +
                            (6 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) ∧
                        ↑(Multiset.count ((3 : ℤ), ↑n - (10 : ℤ))
                                (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                            (12 : ℚ) * ↑n - (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) -
                              (6 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) ∧
                          ↑(Multiset.count ((3 : ℤ), ↑n - (9 : ℤ))
                                  (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2))
                                    (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                              ↑n + (2 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) ∧
                            ∀ (p : ℤ × ℤ),
                              p ≠ ((0 : ℤ), ↑n - (8 : ℤ)) →
                                p ≠ ((1 : ℤ), ↑n - (10 : ℤ)) →
                                  p ≠ ((1 : ℤ), ↑n - (9 : ℤ)) →
                                    p ≠ ((1 : ℤ), ↑n - (8 : ℤ)) →
                                      p ≠ ((3 : ℤ), ↑n - (12 : ℤ)) →
                                        p ≠ ((3 : ℤ), ↑n - (11 : ℤ)) →
                                          p ≠ ((3 : ℤ), ↑n - (10 : ℤ)) →
                                            p ≠ ((3 : ℤ), ↑n - (9 : ℤ)) →
                                              Multiset.count p
                                                  (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2))
                                                    (PhaseEncodedQGE.extremalHist G (3 : ℕ))) =
                                                (0 : ℕ)
  ) := by
  classical
  constructor
  · intro h n G hG hg
    exact (h n G hG hg).2.1
  · intro table n G hG hg
    have B := table n G hG hg
    have C := odd_table_of_extremal_table n G hG hg B
    refine ⟨GirthPairs.a16_pair_histogram n G hG hg, B, C, ?_⟩
    intro H hH hh
    have BH := table n H hH hh
    have CH := odd_table_of_extremal_table n H hH hh BH
    rcases B with ⟨g0,g10,g11,g12,g30,g31,g32,g33,grest⟩
    rcases BH with ⟨h0,h10,h11,h12,h30,h31,h32,h33,hrest⟩
    rcases C with ⟨i0,i10,i11,i12,i30,i31,i32,i33,irest⟩
    rcases CH with ⟨j0,j10,j11,j12,j30,j31,j32,j33,jrest⟩
    let embed := fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ))
    have hinj : Function.Injective embed := by
      intro p q hp
      apply Prod.ext
      · exact Int.ofNat.inj (congrArg Prod.fst hp)
      · exact Int.ofNat.inj (congrArg Prod.snd hp)
    have classified (e5 : cycleCount G 5 = cycleCount H 5) (e6 : cycleCount G 6 = cycleCount H 6) :
        extremalHist G 3 = extremalHist H 3 ∧ oddHist G 3 = oddHist H 3 := by
      simp only [← e5,← e6] at h10 h11 h12 h30 h31 h32 h33 j10 j11 j12 j30 j31 j32 j33
      constructor
      · apply Multiset.map_injective hinj
        apply Multiset.ext.mpr
        intro p
        by_cases k0 : p = (0,(n : ℤ)-8)
        · subst p
          exact_mod_cast g0.trans h0.symm
        by_cases k10 : p = (1,(n : ℤ)-10)
        · subst p
          exact_mod_cast g10.trans h10.symm
        by_cases k11 : p = (1,(n : ℤ)-9)
        · subst p
          exact_mod_cast g11.trans h11.symm
        by_cases k12 : p = (1,(n : ℤ)-8)
        · subst p
          exact_mod_cast g12.trans h12.symm
        by_cases k30 : p = (3,(n : ℤ)-12)
        · subst p
          exact_mod_cast g30.trans h30.symm
        by_cases k31 : p = (3,(n : ℤ)-11)
        · subst p
          exact_mod_cast g31.trans h31.symm
        by_cases k32 : p = (3,(n : ℤ)-10)
        · subst p
          exact_mod_cast g32.trans h32.symm
        by_cases k33 : p = (3,(n : ℤ)-9)
        · subst p
          exact_mod_cast g33.trans h33.symm
        exact (grest p k0 k10 k11 k12 k30 k31 k32 k33).trans (hrest p k0 k10 k11 k12 k30 k31 k32 k33).symm
      · apply Multiset.ext.mpr
        intro p
        by_cases k0 : p = ((0,-1),(-((n : ℤ)-8),-5))
        · subst p
          exact_mod_cast i0.trans j0.symm
        by_cases k10 : p = ((-1,-2),(-((n : ℤ)-10)-0, 3*0-7))
        · subst p
          exact_mod_cast i10.trans j10.symm
        by_cases k11 : p = ((-1,-2),(-((n : ℤ)-10)-1, 3*1-7))
        · subst p
          exact_mod_cast i11.trans j11.symm
        by_cases k12 : p = ((-1,-2),(-((n : ℤ)-10)-2, 3*2-7))
        · subst p
          exact_mod_cast i12.trans j12.symm
        by_cases k30 : p = ((-3,0),(-((n : ℤ)-12)-0, 3*0-9))
        · subst p
          exact_mod_cast i30.trans j30.symm
        by_cases k31 : p = ((-3,0),(-((n : ℤ)-12)-1, 3*1-9))
        · subst p
          exact_mod_cast i31.trans j31.symm
        by_cases k32 : p = ((-3,0),(-((n : ℤ)-12)-2, 3*2-9))
        · subst p
          exact_mod_cast i32.trans j32.symm
        by_cases k33 : p = ((-3,0),(-((n : ℤ)-12)-3, 3*3-9))
        · subst p
          exact_mod_cast i33.trans j33.symm
        have N1 (w : ℤ) (h0 : 0 ≤ w) (h2 : w ≤ 2) :
            p ≠ ((-1,-2),(-((n : ℤ)-10)-w,3*w-7)) := by
          interval_cases w
          · exact k10
          · exact k11
          · exact k12
        have N3 (w : ℤ) (h0 : 0 ≤ w) (h3 : w ≤ 3) :
            p ≠ ((-3,0),(-((n : ℤ)-12)-w,3*w-9)) := by
          interval_cases w
          · exact k30
          · exact k31
          · exact k32
          · exact k33
        exact (irest p k0 N1 N3).trans (jrest p k0 N1 N3).symm
    refine ⟨GirthPairs.a16_pair_histogram_same_size n G hG hg H hH hh,classified,?_,?_,?_⟩
    · intro eq
      have q5 := congrArg (fun m : Multiset (ℕ × ℕ) => ((m.map embed).count (1,(n : ℤ)-8) : ℚ)) eq
      have q6 := congrArg (fun m : Multiset (ℕ × ℕ) => ((m.map embed).count (3,(n : ℤ)-9) : ℚ)) eq
      change _ = _ at q5 q6
      dsimp only [embed] at q5 q6
      rw [g12,h12] at q5
      rw [g33,h33] at q6
      exact ⟨by exact_mod_cast (show (cycleCount G 5 : ℚ) = cycleCount H 5 by linarith),
        by exact_mod_cast (show (cycleCount G 6 : ℚ) = cycleCount H 6 by linarith)⟩
    · intro eq
      have q5 := congrArg (fun m : Multiset ((ℤ × ℤ) × (ℤ × ℤ)) =>
        (m.count ((-1,-2),(-((n : ℤ)-10)-2,3*2-7)) : ℚ)) eq
      have q6 := congrArg (fun m : Multiset ((ℤ × ℤ) × (ℤ × ℤ)) =>
        (m.count ((-3,0),(-((n : ℤ)-12)-3,3*3-9)) : ℚ)) eq
      rw [i12,j12] at q5
      rw [i33,j33] at q6
      exact ⟨by exact_mod_cast (show (cycleCount G 5 : ℚ) = cycleCount H 5 by linarith),
        by exact_mod_cast (show (cycleCount G 6 : ℚ) = cycleCount H 6 by linarith)⟩
    · intro g7 h7
      have g7' : 7 ≤ G.girth := by exact_mod_cast g7
      have h7' : 7 ≤ H.girth := by exact_mod_cast h7
      exact classified
        ((GirthPairs.cycle_count_zero_below_girth G 5 (by omega)).trans
         (GirthPairs.cycle_count_zero_below_girth H 5 (by omega)).symm)
        ((GirthPairs.cycle_count_zero_below_girth G 6 (by omega)).trans
         (GirthPairs.cycle_count_zero_below_girth H 6 (by omega)).symm)

end PhaseEncodedQGE.Supplement.GirthTriples

end

section
open scoped ENat
open PhaseEncodedQGE PhaseEncodedQGE.Supplement

namespace PhaseEncodedQGE.Supplement.GirthTriples

/-- The full exact statement reduces to the seven remaining extremal multiplicities. -/
theorem a16_iff_seven_counts :
  (
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        PhaseEncodedQGE.IsCubic G →
          (5 : ℕ∞) ≤ ↑G.girth →
            (↑(Multiset.count ((0 : ℤ), ↑n - (6 : ℤ))
                      (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (2 : ℕ)))) =
                  (3 : ℚ) * ↑n / (2 : ℚ) ∧
                ↑(Multiset.count ((2 : ℤ), ↑n - (7 : ℤ))
                        (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (2 : ℕ)))) =
                    (3 : ℚ) * ↑n ∧
                  ↑(Multiset.count ((2 : ℤ), ↑n - (8 : ℤ))
                          (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (2 : ℕ)))) =
                      ↑(n.choose (2 : ℕ)) - (9 : ℚ) * ↑n / (2 : ℚ) ∧
                    ∀ (p : ℤ × ℤ),
                      p ≠ ((0 : ℤ), ↑n - (6 : ℤ)) →
                        p ≠ ((2 : ℤ), ↑n - (7 : ℤ)) →
                          p ≠ ((2 : ℤ), ↑n - (8 : ℤ)) →
                            Multiset.count p
                                (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (2 : ℕ))) =
                              (0 : ℕ)) ∧
              (↑(Multiset.count ((0 : ℤ), ↑n - (8 : ℤ))
                        (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                    (3 : ℚ) * ↑n ∧
                  ↑(Multiset.count ((1 : ℤ), ↑n - (10 : ℤ))
                          (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                      (3 / 2 : ℚ) * ↑n * (↑n - (14 : ℚ)) + (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) ∧
                    ↑(Multiset.count ((1 : ℤ), ↑n - (9 : ℤ))
                            (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                        (12 : ℚ) * ↑n - (10 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) ∧
                      ↑(Multiset.count ((1 : ℤ), ↑n - (8 : ℤ))
                              (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                          (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) ∧
                        ↑(Multiset.count ((3 : ℤ), ↑n - (12 : ℤ))
                                (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                            ↑(n.choose (3 : ℕ)) - (9 / 2 : ℚ) * ↑n ^ (2 : ℕ) + (41 : ℚ) * ↑n -
                                (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) -
                              (2 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) ∧
                          ↑(Multiset.count ((3 : ℤ), ↑n - (11 : ℤ))
                                  (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2))
                                    (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                              (3 : ℚ) * ↑n ^ (2 : ℕ) - (48 : ℚ) * ↑n +
                                  (10 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) +
                                (6 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) ∧
                            ↑(Multiset.count ((3 : ℤ), ↑n - (10 : ℤ))
                                    (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2))
                                      (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                                (12 : ℚ) * ↑n - (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) -
                                  (6 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) ∧
                              ↑(Multiset.count ((3 : ℤ), ↑n - (9 : ℤ))
                                      (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2))
                                        (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                                  ↑n + (2 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) ∧
                                ∀ (p : ℤ × ℤ),
                                  p ≠ ((0 : ℤ), ↑n - (8 : ℤ)) →
                                    p ≠ ((1 : ℤ), ↑n - (10 : ℤ)) →
                                      p ≠ ((1 : ℤ), ↑n - (9 : ℤ)) →
                                        p ≠ ((1 : ℤ), ↑n - (8 : ℤ)) →
                                          p ≠ ((3 : ℤ), ↑n - (12 : ℤ)) →
                                            p ≠ ((3 : ℤ), ↑n - (11 : ℤ)) →
                                              p ≠ ((3 : ℤ), ↑n - (10 : ℤ)) →
                                                p ≠ ((3 : ℤ), ↑n - (9 : ℤ)) →
                                                  Multiset.count p
                                                      (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2))
                                                        (PhaseEncodedQGE.extremalHist G (3 : ℕ))) =
                                                    (0 : ℕ)) ∧
                (↑(Multiset.count (((0 : ℤ), (-1 : ℤ)), -(↑n - (8 : ℤ)), (-5 : ℤ)) (PhaseEncodedQGE.oddHist G (3 : ℕ))) =
                      (3 : ℚ) * ↑n ∧
                    ↑(Multiset.count (((-1 : ℤ), (-2 : ℤ)), -(↑n - (10 : ℤ)) - (0 : ℤ), (3 : ℤ) * (0 : ℤ) - (7 : ℤ))
                            (PhaseEncodedQGE.oddHist G (3 : ℕ))) =
                        (3 / 2 : ℚ) * ↑n * (↑n - (14 : ℚ)) + (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) ∧
                      ↑(Multiset.count (((-1 : ℤ), (-2 : ℤ)), -(↑n - (10 : ℤ)) - (1 : ℤ), (3 : ℤ) * (1 : ℤ) - (7 : ℤ))
                              (PhaseEncodedQGE.oddHist G (3 : ℕ))) =
                          (12 : ℚ) * ↑n - (10 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) ∧
                        ↑(Multiset.count (((-1 : ℤ), (-2 : ℤ)), -(↑n - (10 : ℤ)) - (2 : ℤ), (3 : ℤ) * (2 : ℤ) - (7 : ℤ))
                                (PhaseEncodedQGE.oddHist G (3 : ℕ))) =
                            (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) ∧
                          ↑(Multiset.count (((-3 : ℤ), (0 : ℤ)), -(↑n - (12 : ℤ)) - (0 : ℤ), (3 : ℤ) * (0 : ℤ) - (9 : ℤ))
                                  (PhaseEncodedQGE.oddHist G (3 : ℕ))) =
                              ↑(n.choose (3 : ℕ)) - (9 / 2 : ℚ) * ↑n ^ (2 : ℕ) + (41 : ℚ) * ↑n -
                                  (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) -
                                (2 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) ∧
                            ↑(Multiset.count (((-3 : ℤ), (0 : ℤ)), -(↑n - (12 : ℤ)) - (1 : ℤ), (3 : ℤ) * (1 : ℤ) - (9 : ℤ))
                                    (PhaseEncodedQGE.oddHist G (3 : ℕ))) =
                                (3 : ℚ) * ↑n ^ (2 : ℕ) - (48 : ℚ) * ↑n +
                                      (10 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) +
                                    (6 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) +
                                  ↑n ∧
                              ↑(Multiset.count
                                      (((-3 : ℤ), (0 : ℤ)), -(↑n - (12 : ℤ)) - (2 : ℤ), (3 : ℤ) * (2 : ℤ) - (9 : ℤ))
                                      (PhaseEncodedQGE.oddHist G (3 : ℕ))) =
                                  (12 : ℚ) * ↑n - (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) -
                                    (6 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) ∧
                                ↑(Multiset.count
                                        (((-3 : ℤ), (0 : ℤ)), -(↑n - (12 : ℤ)) - (3 : ℤ), (3 : ℤ) * (3 : ℤ) - (9 : ℤ))
                                        (PhaseEncodedQGE.oddHist G (3 : ℕ))) =
                                    (2 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) ∧
                                  ∀ (p : (ℤ × ℤ) × ℤ × ℤ),
                                    p ≠ (((0 : ℤ), (-1 : ℤ)), -(↑n - (8 : ℤ)), (-5 : ℤ)) →
                                      (∀ (w : ℤ),
                                          (0 : ℤ) ≤ w →
                                            w ≤ (2 : ℤ) →
                                              p ≠ (((-1 : ℤ), (-2 : ℤ)), -(↑n - (10 : ℤ)) - w, (3 : ℤ) * w - (7 : ℤ))) →
                                        (∀ (w : ℤ),
                                            (0 : ℤ) ≤ w →
                                              w ≤ (3 : ℤ) →
                                                p ≠ (((-3 : ℤ), (0 : ℤ)), -(↑n - (12 : ℤ)) - w, (3 : ℤ) * w - (9 : ℤ))) →
                                          Multiset.count p (PhaseEncodedQGE.oddHist G (3 : ℕ)) = (0 : ℕ)) ∧
                  ∀ (H : SimpleGraph (Fin n)),
                    PhaseEncodedQGE.IsCubic H →
                      (5 : ℕ∞) ≤ ↑H.girth →
                        PhaseEncodedQGE.extremalHist G (2 : ℕ) = PhaseEncodedQGE.extremalHist H (2 : ℕ) ∧
                          (PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ) =
                                PhaseEncodedQGE.Supplement.cycleCount H (5 : ℕ) →
                              PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ) =
                                  PhaseEncodedQGE.Supplement.cycleCount H (6 : ℕ) →
                                PhaseEncodedQGE.extremalHist G (3 : ℕ) = PhaseEncodedQGE.extremalHist H (3 : ℕ) ∧
                                  PhaseEncodedQGE.oddHist G (3 : ℕ) = PhaseEncodedQGE.oddHist H (3 : ℕ)) ∧
                            (PhaseEncodedQGE.extremalHist G (3 : ℕ) = PhaseEncodedQGE.extremalHist H (3 : ℕ) →
                                PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ) =
                                    PhaseEncodedQGE.Supplement.cycleCount H (5 : ℕ) ∧
                                  PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ) =
                                    PhaseEncodedQGE.Supplement.cycleCount H (6 : ℕ)) ∧
                              (PhaseEncodedQGE.oddHist G (3 : ℕ) = PhaseEncodedQGE.oddHist H (3 : ℕ) →
                                  PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ) =
                                      PhaseEncodedQGE.Supplement.cycleCount H (5 : ℕ) ∧
                                    PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ) =
                                      PhaseEncodedQGE.Supplement.cycleCount H (6 : ℕ)) ∧
                                ((7 : ℕ∞) ≤ ↑G.girth →
                                  (7 : ℕ∞) ≤ ↑H.girth →
                                    PhaseEncodedQGE.extremalHist G (3 : ℕ) = PhaseEncodedQGE.extremalHist H (3 : ℕ) ∧
                                      PhaseEncodedQGE.oddHist G (3 : ℕ) = PhaseEncodedQGE.oddHist H (3 : ℕ))) ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        PhaseEncodedQGE.IsCubic G →
          (5 : ℕ∞) ≤ ↑G.girth →
            ↑(Multiset.count ((1 : ℤ), ↑n - (10 : ℤ))
                    (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                (3 / 2 : ℚ) * ↑n * (↑n - (14 : ℚ)) + (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) ∧
              ↑(Multiset.count ((1 : ℤ), ↑n - (9 : ℤ))
                      (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                  (12 : ℚ) * ↑n - (10 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) ∧
                ↑(Multiset.count ((1 : ℤ), ↑n - (8 : ℤ))
                        (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                    (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) ∧
                  ↑(Multiset.count ((3 : ℤ), ↑n - (12 : ℤ))
                          (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                      ↑(n.choose (3 : ℕ)) - (9 / 2 : ℚ) * ↑n ^ (2 : ℕ) + (41 : ℚ) * ↑n -
                          (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) -
                        (2 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) ∧
                    ↑(Multiset.count ((3 : ℤ), ↑n - (11 : ℤ))
                            (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                        (3 : ℚ) * ↑n ^ (2 : ℕ) - (48 : ℚ) * ↑n +
                            (10 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) +
                          (6 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) ∧
                      ↑(Multiset.count ((3 : ℤ), ↑n - (10 : ℤ))
                              (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                          (12 : ℚ) * ↑n - (5 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (5 : ℕ)) -
                            (6 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ)) ∧
                        ↑(Multiset.count ((3 : ℤ), ↑n - (9 : ℤ))
                              (Multiset.map (fun (p : ℕ × ℕ) => (↑p.1, ↑p.2)) (PhaseEncodedQGE.extremalHist G (3 : ℕ)))) =
                          ↑n + (2 : ℚ) * ↑(PhaseEncodedQGE.Supplement.cycleCount G (6 : ℕ))
  ) := by
  constructor
  · intro full n G hG hg
    rcases (a16_iff_extremal_table.mp full) n G hG hg with ⟨_,b10,b11,b12,b30,b31,b32,b33,_⟩
    exact ⟨b10,b11,b12,b30,b31,b32,b33⟩
  · intro residual
    apply a16_iff_extremal_table.mpr
    intro n G hG hg
    rcases residual n G hG hg with ⟨b10,b11,b12,b30,b31,b32,b33⟩
    exact ⟨(a16_path_bins n G hG hg).1,b10,b11,b12,b30,b31,b32,b33,a16_three_extremal_support n G hG hg⟩

end PhaseEncodedQGE.Supplement.GirthTriples

end

end

section -- FiveTrace


open scoped ENat
open SimpleGraph

namespace PhaseEncodedQGE.Supplement.GirthTriples

structure FiveTrace {V : Type*} (G : SimpleGraph V) (a b y c x : V) : Prop where
  ab : G.Adj a b
  by' : G.Adj b y
  yc : G.Adj y c
  cx : G.Adj c x
  xa : G.Adj x a
  distinct : [b,y,c,x,a].Nodup

def fiveEdges {V : Type*} [DecidableEq V] (a b y c x : V) : Finset (Sym2 V) :=
  [s(a,b), s(b,y), s(y,c), s(c,x), s(x,a)].toFinset

def FiveTrace.walk {V : Type*} {G : SimpleGraph V} {a b y c x : V}
    (t : FiveTrace G a b y c x) : G.Walk a a :=
  .cons t.ab (.cons t.by' (.cons t.yc (.cons t.cx (.cons t.xa .nil))))

theorem FiveTrace.isCycle {V : Type*} {G : SimpleGraph V} {a b y c x : V}
    (t : FiveTrace G a b y c x) : t.walk.IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨Walk.IsPath.mk' t.distinct, by change 3 ≤ 5; decide⟩

theorem FiveTrace.length {V : Type*} {G : SimpleGraph V} {a b y c x : V}
    (t : FiveTrace G a b y c x) : t.walk.length = 5 := rfl

theorem FiveTrace.edges {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b y c x : V}
    (t : FiveTrace G a b y c x) : t.walk.edges.toFinset = fiveEdges a b y c x := rfl

theorem five_trace_of_cycle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a : V} (p : G.Walk a a) (hp : p.IsCycle) (hl : p.length = 5) :
    ∃ b y c x, FiveTrace G a b y c x ∧ p.edges.toFinset = fiveEdges a b y c x := by
  cases p with
  | nil => simp at hl
  | cons h₁ p =>
    cases p with
    | nil => simp at hl
    | cons h₂ p =>
      cases p with
      | nil => simp at hl
      | cons h₃ p =>
        cases p with
        | nil => simp at hl
        | cons h₄ p =>
          cases p with
          | nil => simp at hl
          | cons h₅ p =>
            cases p with
            | nil =>
              exact ⟨_,_,_,_,⟨h₁,h₂,h₃,h₄,h₅,hp.support_nodup⟩,rfl⟩
            | cons h₆ p => simp [Walk.length] at hl

end PhaseEncodedQGE.Supplement.GirthTriples

end

section -- FiveBin


open scoped ENat BigOperators
open SimpleGraph PhaseEncodedQGE PhaseEncodedQGE.Supplement

namespace PhaseEncodedQGE.Supplement.GirthTriples

theorem FiveTrace.opposite_nonadj {V : Type*} {G : SimpleGraph V}
    {a b y c x : V} (t : FiveTrace G a b y c x) (hg : 5 ≤ G.girth) :
    ¬ G.Adj a c ∧ ¬ G.Adj b c :=
  ⟨fun h => GirthPairs.triangle_excluded G hg h t.cx t.xa,
   fun h => GirthPairs.triangle_excluded G hg h t.yc.symm t.by'.symm⟩

theorem single_edge_high_iff {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G) (hg : 5 ≤ G.girth)
    {a b c : Fin n} (hab : G.Adj a b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnoac : ¬ G.Adj a c) (hnobc : ¬ G.Adj b c) :
    tripleExtremalKey G ({a,b,c} : Finset (Fin n)) = (1, (n : ℤ) - 8) ↔
      ∃ y x, FiveTrace G a b y c x := by
  classical
  let D : Finset (Fin n) := {a,b,c}
  let A := exteriorWitnesses G D a c
  let B := exteriorWitnesses G D b c
  have hD : D.card = 3 := Finset.card_eq_three.mpr ⟨a,b,c,hab.ne,hac,hbc,rfl⟩
  have he : edgeNumber G a b c = 1 := by simp [edgeNumber,adjBit,hab,hnoac,hnobc]
  have hin := (triple_inside G hg hab.ne hac hbc).2
  rw [he] at hin
  have h1 : Ein G D = 1 := by simpa [D] using hin.2.1
  have h2 : (∑ j ∈ D, kdef G D j) = 2 := by simpa [D] using hin.1
  have hr : qout G D 2 + 3 * qout G D 3 = A.card + B.card := by
    have h := exterior_count_pairs G hab.ne hac hbc
    simpa only [D, exterior_zero_adj G hg _ hab, zero_add, A, B] using h
  have hrz : (qout G D 2 : ℤ) + 3 * qout G D 3 = (A.card : ℤ) + B.card := by
    exact_mod_cast hr
  have hout := (outside_formula G hG hD).1
  change (Eout G D : ℤ) = (n : ℤ) - 12 + (∑ j ∈ D, kdef G D j : ℕ) +
    ((qout G D 2 : ℤ) + 3 * qout G D 3) at hout
  rw [h2,hrz] at hout
  have key : tripleExtremalKey G D = (1, (n : ℤ)-10+(A.card : ℤ)+B.card) := by
    simp only [tripleExtremalKey,h1,Nat.cast_one,Prod.mk.injEq,true_and]
    omega
  have eA : A.card ≤ 1 := exterior_le_one G hg D hac
  have eB : B.card ≤ 1 := exterior_le_one G hg D hbc
  change tripleExtremalKey G D = _ ↔ _
  rw [key]
  constructor
  · intro h
    have sum : (A.card : ℤ) + B.card = 2 := by
      have h := (Prod.mk.inj h).2
      omega
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
    have hx' : x ∉ D ∧ G.Adj a x ∧ G.Adj c x := by
      simpa [A,exteriorWitnesses] using hx
    have hy' : y ∉ D ∧ G.Adj b y ∧ G.Adj c y := by
      simpa [B,exteriorWitnesses] using hy
    have hxy : x ≠ y := by
      intro eq
      subst y
      exact GirthPairs.triangle_excluded G hg hab hy'.2.1 hx'.2.1.symm
    have factsX := hx'.1
    have factsY := hy'.1
    simp only [D, Finset.mem_insert, Finset.mem_singleton, not_or] at factsX factsY
    exact ⟨y,x,⟨hab,hy'.2.1,hy'.2.2.symm,hx'.2.2,hx'.2.1.symm,by
      simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil,
        or_false,not_or,not_false_eq_true,and_true]
      exact ⟨⟨Ne.symm factsY.2.1,hbc,Ne.symm factsX.2.1,hab.ne.symm⟩,
        ⟨⟨factsY.2.2,hxy.symm,factsY.1⟩,⟨⟨Ne.symm factsX.2.2,hac.symm⟩,factsX.1⟩⟩⟩⟩⟩
  · rintro ⟨y,x,t⟩
    have nodup := t.distinct
    simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil,
      or_false,not_or,not_false_eq_true,and_true] at nodup
    have hx : x ∈ A := by
      change x ∈ exteriorWitnesses G D a c
      simp [exteriorWitnesses,D,nodup.2.2.2,Ne.symm nodup.1.2.2.1,
        Ne.symm nodup.2.2.1.1,t.xa.symm,t.cx]
    have hy : y ∈ B := by
      change y ∈ exteriorWitnesses G D b c
      simp [exteriorWitnesses,D,nodup.2.1.2.2,Ne.symm nodup.1.1,
        nodup.2.1.1,t.by',t.yc.symm]
    have oneA : A.card = 1 := by have := Finset.card_pos.mpr ⟨x,hx⟩; omega
    have oneB : B.card = 1 := by have := Finset.card_pos.mpr ⟨y,hy⟩; omega
    rw [oneA,oneB]
    norm_num
    ring

end PhaseEncodedQGE.Supplement.GirthTriples

end

section -- FiveMarked


open scoped ENat
open SimpleGraph

namespace PhaseEncodedQGE.Supplement.GirthTriples

theorem FiveTrace.reverse {V : Type*} {G : SimpleGraph V} {a b y c x : V}
    (t : FiveTrace G a b y c x) : FiveTrace G a x c y b := by
  refine ⟨t.xa.symm,t.cx.symm,t.yc.symm,t.by'.symm,t.ab.symm,?_⟩
  exact (List.reverse_perm [b,y,c,x]).append_right [a] |>.nodup_iff.mpr t.distinct

theorem fiveEdges_reverse {V : Type*} [DecidableEq V] (a b y c x : V) :
    fiveEdges a x c y b = fiveEdges a b y c x := by
  ext e
  simp only [fiveEdges,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false]
  rw [show s(a,x) = s(x,a) from Sym2.eq_swap,
      show s(x,c) = s(c,x) from Sym2.eq_swap,
      show s(c,y) = s(y,c) from Sym2.eq_swap,
      show s(y,b) = s(b,y) from Sym2.eq_swap,
      show s(b,a) = s(a,b) from Sym2.eq_swap]
  tauto

theorem FiveTrace.marker_incident {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b y c x u : V} (t : FiveTrace G a b y c x)
    (h : s(a,u) ∈ fiveEdges a b y c x) : u = b ∨ u = x := by
  have hn := t.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
  have hba : b ≠ a := hn.1.2.2.2
  have hya : y ≠ a := hn.2.1.2.2
  have hca : c ≠ a := hn.2.2.1.2
  have hxa : x ≠ a := hn.2.2.2.1
  simpa [fiveEdges,Sym2.eq_iff,Ne.symm hba,Ne.symm hya,Ne.symm hca,Ne.symm hxa] using h

theorem marked_five_trace {V : Type*} [DecidableEq V] {G : SimpleGraph V} {w a b : V}
    (p : G.Walk w w) (hp : p.IsCycle) (hl : p.length = 5) (he : s(a,b) ∈ p.edges.toFinset) :
    ∃ y c x, FiveTrace G a b y c x ∧ p.edges.toFinset = fiveEdges a b y c x := by
  have ha := p.fst_mem_support_of_mem_edges (List.mem_toFinset.mp he)
  let q := p.rotate a ha
  have hq : q.IsCycle := hp.rotate ha
  have ql : q.length = 5 := (p.length_rotate a ha).trans hl
  have qE : q.edges.toFinset = p.edges.toFinset :=
    List.toFinset_eq_of_perm _ _ (p.rotate_edges a ha).perm
  obtain ⟨b',y,c,x,t,ht⟩ := five_trace_of_cycle q hq ql
  have hmem : s(a,b) ∈ fiveEdges a b' y c x := (qE.symm.trans ht) ▸ he
  rcases t.marker_incident hmem with hb | hx
  · subst b'
    exact ⟨y,c,x,t,qE.symm.trans ht⟩
  · subst x
    exact ⟨c,y,b',t.reverse,(qE.symm.trans ht).trans (fiveEdges_reverse a b' y c b).symm⟩

end PhaseEncodedQGE.Supplement.GirthTriples

end

section -- FiveUnique


open scoped ENat
open SimpleGraph

namespace PhaseEncodedQGE.Supplement.GirthTriples

theorem FiveTrace.c_ne_a {V : Type*} {G : SimpleGraph V}
    {a b y c x : V} (t : FiveTrace G a b y c x) : c ≠ a := by
  have h := t.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  exact h.2.2.1.2

theorem FiveTrace.c_ne_b {V : Type*} {G : SimpleGraph V}
    {a b y c x : V} (t : FiveTrace G a b y c x) : c ≠ b := by
  have h := t.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  exact Ne.symm h.1.2.1

theorem FiveTrace.swapMark {V : Type*} {G : SimpleGraph V}
    {a b y c x : V} (t : FiveTrace G a b y c x) : FiveTrace G b a x c y := by
  refine ⟨t.ab.symm,t.xa.symm,t.cx.symm,t.yc.symm,t.by'.symm,?_⟩
  exact (List.reverse_perm [b,y,c,x,a]).nodup_iff.mpr t.distinct

theorem fiveEdges_swapMark {V : Type*} [DecidableEq V] (a b y c x : V) :
    fiveEdges b a x c y = fiveEdges a b y c x := by
  ext e
  simp only [fiveEdges,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false]
  rw [show s(b,a) = s(a,b) from Sym2.eq_swap,
      show s(a,x) = s(x,a) from Sym2.eq_swap,
      show s(x,c) = s(c,x) from Sym2.eq_swap,
      show s(c,y) = s(y,c) from Sym2.eq_swap,
      show s(y,b) = s(b,y) from Sym2.eq_swap]
  tauto

theorem FiveTrace.opposite_unique {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hg : 5 ≤ G.girth) {a b y c x y' c' x' : V}
    (t : FiveTrace G a b y c x) (t' : FiveTrace G a b y' c' x')
    (he : fiveEdges a b y c x = fiveEdges a b y' c' x') : c = c' := by
  have hs : s(y,c) ∈ fiveEdges a b y c x := by simp [fiveEdges]
  rw [he, ← t'.edges] at hs
  have hc := t'.walk.snd_mem_support_of_mem_edges (List.mem_toFinset.mp hs)
  have listed : c=a ∨ c=b ∨ c=y' ∨ c=c' ∨ c=x' := by
    simp only [FiveTrace.walk,Walk.support_cons,Walk.support_nil,List.mem_cons,
      List.not_mem_nil,or_false] at hc
    rcases hc with ha|hb|hy|hd|hx|ha
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr (Or.inl hy))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hd)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hx)))
    · exact Or.inl ha
  rcases listed with ea|eb|ey|ec|ex
  · exact (t.c_ne_a ea).elim
  · exact (t.c_ne_b eb).elim
  · have hbc : G.Adj b c := by rw [ey]; exact t'.by'
    exact ((t.opposite_nonadj hg).2 hbc).elim
  · exact ec
  · have hac : G.Adj a c := by rw [ex]; exact t'.xa.symm
    exact ((t.opposite_nonadj hg).1 hac).elim

theorem FiveTrace.same_terminals {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hg : 5 ≤ G.girth) {a b y c x y' x' : V}
    (t : FiveTrace G a b y c x) (t' : FiveTrace G a b y' c x') :
    fiveEdges a b y c x = fiveEdges a b y' c x' := by
  have ey : y=y' := by
    by_contra hy
    exact GirthPairs.square_excluded G hg (Ne.symm t.c_ne_b) hy t.by' t.yc.symm t'.yc.symm t'.by'
  have ex : x=x' := by
    by_contra hx
    exact GirthPairs.square_excluded G hg (Ne.symm t.c_ne_a) hx t.xa.symm t.cx t'.cx t'.xa.symm
  rw [ey,ex]

theorem FiveTrace.only_defect_edge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hg : 5 ≤ G.girth) {a b y c x u v : V} (t : FiveTrace G a b y c x)
    (hu : u ∈ ({a,b,c} : Finset V)) (hv : v ∈ ({a,b,c} : Finset V))
    (h : G.Adj u v) : s(u,v) = s(a,b) := by
  have ⟨hA,hB⟩ := t.opposite_nonadj hg
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl
  all_goals first
   | rfl
   | exact Sym2.eq_swap
   | exact (h.ne rfl).elim
   | exact (hA h).elim
   | exact (hA h.symm).elim
   | exact (hB h).elim
   | exact (hB h.symm).elim

end PhaseEncodedQGE.Supplement.GirthTriples

end

section -- FiveCount


open scoped ENat BigOperators
open SimpleGraph PhaseEncodedQGE PhaseEncodedQGE.Supplement

namespace PhaseEncodedQGE.Supplement.GirthTriples

structure Pentagon {n : ℕ} (G : SimpleGraph (Fin n)) where
  a : Fin n
  b : Fin n
  y : Fin n
  c : Fin n
  x : Fin n
  trace : FiveTrace G a b y c x

abbrev CycleFlag (n : ℕ) := Σ _ : Finset (Sym2 (Fin n)), Sym2 (Fin n)

def Pentagon.defects {n : ℕ} {G : SimpleGraph (Fin n)} (p : Pentagon G) :
    Finset (Fin n) := {p.a,p.b,p.c}

def Pentagon.flag {n : ℕ} {G : SimpleGraph (Fin n)} (p : Pentagon G) : CycleFlag n :=
  ⟨fiveEdges p.a p.b p.y p.c p.x, s(p.a,p.b)⟩

def Pentagon.flip {n : ℕ} {G : SimpleGraph (Fin n)} (p : Pentagon G) : Pentagon G :=
  ⟨p.b,p.a,p.x,p.c,p.y,p.trace.swapMark⟩

theorem Pentagon.flip_defects {n : ℕ} {G : SimpleGraph (Fin n)} (p : Pentagon G) :
    p.flip.defects = p.defects := by
  unfold flip defects
  rw [Finset.insert_comm]

theorem Pentagon.flip_flag {n : ℕ} {G : SimpleGraph (Fin n)} (p : Pentagon G) :
    p.flip.flag = p.flag := by
  unfold flip flag
  simp only [fiveEdges_swapMark, show s(p.b,p.a) = s(p.a,p.b) from Sym2.eq_swap]

theorem same_mark_defects_iff {n : ℕ} {G : SimpleGraph (Fin n)} (hg : 5 ≤ G.girth)
    {a b y c x y' c' x' : Fin n} (p : FiveTrace G a b y c x) (q : FiveTrace G a b y' c' x') :
    ({a,b,c} : Finset (Fin n)) = {a,b,c'} ↔
      fiveEdges a b y c x = fiveEdges a b y' c' x' := by
  constructor
  · intro h
    have hc : c ∈ ({a,b,c'} : Finset (Fin n)) := h ▸ (by simp)
    have same : c = c' := by simpa [p.c_ne_a, p.c_ne_b] using hc
    subst c'
    exact p.same_terminals hg q
  · intro h
    rw [p.opposite_unique hg q h]

theorem Pentagon.flags_iff {n : ℕ} {G : SimpleGraph (Fin n)} (hg : 5 ≤ G.girth)
    (p q : Pentagon G) : p.defects = q.defects ↔ p.flag = q.flag := by
  have same (p q : Pentagon G) (ha : p.a = q.a) (hb : p.b = q.b) :
      p.defects = q.defects ↔ p.flag = q.flag := by
    rcases p with ⟨a,b,y,c,x,t⟩
    rcases q with ⟨a',b',y',c',x',u⟩
    change a = a' at ha
    change b = b' at hb
    subst a'
    subst b'
    change ({a,b,c} : Finset (Fin n)) = {a,b,c'} ↔
      (⟨fiveEdges a b y c x,s(a,b)⟩ : CycleFlag n) =
        ⟨fiveEdges a b y' c' x',s(a,b)⟩
    rw [same_mark_defects_iff hg t u]
    constructor
    · intro h
      rw [h]
    · exact congrArg Sigma.fst
  have mark : s(p.a,p.b) = s(q.a,q.b) →
      (p.defects = q.defects ↔ p.flag = q.flag) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact same p q ha hb
    · have hflip := same p q.flip ha hb
      simpa only [Pentagon.flip_defects, Pentagon.flip_flag] using hflip
  constructor
  · intro h
    have ha : q.a ∈ p.defects := h.symm ▸ (by simp [defects])
    have hb : q.b ∈ p.defects := h.symm ▸ (by simp [defects])
    have he := p.trace.only_defect_edge hg ha hb q.trace.ab
    exact (mark he.symm).mp h
  · intro h
    exact (mark (congrArg (fun f : CycleFlag n => f.2) h)).mpr h

open Classical in
noncomputable def fiveCycles {n : ℕ} (G : SimpleGraph (Fin n)) :
    Finset (Finset (Sym2 (Fin n))) :=
  G.edgeFinset.powerset.filter fun S => ∃ u : Fin n, ∃ p : G.Walk u u,
    p.IsCycle ∧ p.length = 5 ∧ p.edges.toFinset = S

theorem mem_fiveCycles {n : ℕ} {G : SimpleGraph (Fin n)}
    {E : Finset (Sym2 (Fin n))} : E ∈ fiveCycles G ↔
      ∃ u : Fin n, ∃ p : G.Walk u u, p.IsCycle ∧ p.length = 5 ∧ p.edges.toFinset = E := by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · rintro ⟨u,p,hp,hl,rfl⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_powerset.mpr (fun e he => SimpleGraph.mem_edgeFinset.mpr
      (p.edges_subset_edgeSet (List.mem_toFinset.mp he))), ⟨u,p,hp,hl,rfl⟩⟩

noncomputable def fiveFlags {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (CycleFlag n) :=
  (fiveCycles G).sigma id

theorem fiveFlags_card {n : ℕ} (G : SimpleGraph (Fin n)) :
    (fiveFlags G).card = 5 * cycleCount G 5 := by
  classical
  rw [fiveFlags, Finset.card_sigma, show cycleCount G 5 = (fiveCycles G).card from rfl]
  calc
    ∑ E ∈ fiveCycles G, (id E).card = ∑ _E ∈ fiveCycles G, 5 := by
      apply Finset.sum_congr rfl
      intro E hE
      obtain ⟨u,p,hp,hl,rfl⟩ := mem_fiveCycles.mp hE
      rw [id, List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges, hl]
    _ = 5 * (fiveCycles G).card := by simp [Nat.mul_comm]

theorem Pentagon.flag_mem {n : ℕ} {G : SimpleGraph (Fin n)} (p : Pentagon G) :
    p.flag ∈ fiveFlags G := by
  apply Finset.mem_sigma.mpr
  exact ⟨mem_fiveCycles.mpr ⟨p.a,p.trace.walk,p.trace.isCycle,p.trace.length,p.trace.edges⟩,
    by simp [flag,fiveEdges]⟩

theorem fiveFlags_has_pentagon {n : ℕ} {G : SimpleGraph (Fin n)} {f : CycleFlag n}
    (hf : f ∈ fiveFlags G) : ∃ p : Pentagon G, p.flag = f := by
  rcases f with ⟨E,e⟩
  induction e using Sym2.inductionOn with
  | _ a b =>
      have h := Finset.mem_sigma.mp hf
      obtain ⟨u,w,hw,hl,rfl⟩ := mem_fiveCycles.mp h.1
      obtain ⟨y,c,x,t,he⟩ := marked_five_trace w hw hl h.2
      exact ⟨⟨a,b,y,c,x,t⟩,congrArg (fun E => (⟨E,s(a,b)⟩ : CycleFlag n)) he.symm⟩

end PhaseEncodedQGE.Supplement.GirthTriples

end

section -- FiveHistogram


open scoped ENat
open SimpleGraph PhaseEncodedQGE PhaseEncodedQGE.Supplement

namespace PhaseEncodedQGE.Supplement.GirthTriples

open Classical in
noncomputable def highOneEdgeBin {n : ℕ} (G : SimpleGraph (Fin n)) :
    Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard 3).filter fun D => tripleExtremalKey G D = (1,(n : ℤ)-8)

theorem Pentagon.defects_mem {n : ℕ} {G : SimpleGraph (Fin n)} (p : Pentagon G)
    (hG : IsCubic G) (hg : 5 ≤ G.girth) : p.defects ∈ highOneEdgeBin G := by
  classical
  have ⟨hac,hbc⟩ := p.trace.opposite_nonadj hg
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      Finset.card_eq_three.mpr ⟨p.a,p.b,p.c,p.trace.ab.ne,p.trace.c_ne_a.symm,
        p.trace.c_ne_b.symm,rfl⟩⟩,
    (single_edge_high_iff G hG hg p.trace.ab p.trace.c_ne_a.symm p.trace.c_ne_b.symm hac hbc).mpr
      ⟨p.y,p.x,p.trace⟩⟩

theorem highOneEdgeBin_has_pentagon {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsCubic G) (hg : 5 ≤ G.girth) {D : Finset (Fin n)} (hD : D ∈ highOneEdgeBin G) :
    ∃ p : Pentagon G, p.defects = D := by
  classical
  have facts := Finset.mem_filter.mp hD
  obtain ⟨a,b,c,nab,nac,nbc,rfl⟩ := Finset.card_eq_three.mp (Finset.mem_powersetCard.mp facts.1).2
  have key := facts.2
  have hin : (if edgeNumber G a b c = 0 then 3 else if edgeNumber G a b c = 1 then 1 else 0) = (1 : ℕ) := by
    rw [← (triple_inside G hg nab nac nbc).2.2.1]
    have h : (Ein G ({a,b,c} : Finset (Fin n)) : ℤ) = 1 := congrArg Prod.fst key
    exact_mod_cast h
  have build {u v w : Fin n} (huv : G.Adj u v) (nuw : u ≠ w) (nvw : v ≠ w)
      (noUW : ¬ G.Adj u w) (noVW : ¬ G.Adj v w)
      (hd : ({u,v,w} : Finset (Fin n)) = {a,b,c}) : ∃ p : Pentagon G, p.defects = {a,b,c} := by
    obtain ⟨y,x,t⟩ := (single_edge_high_iff G hG hg huv nuw nvw noUW noVW).mp (hd ▸ key)
    exact ⟨⟨u,v,y,w,x,t⟩,hd⟩
  by_cases ab : G.Adj a b <;> by_cases ac : G.Adj a c <;> by_cases bc : G.Adj b c
  all_goals norm_num [edgeNumber, adjBit, ab, ac, bc] at hin
  · exact build ab nac nbc ac bc rfl
  · apply build ac nab nbc.symm ab (fun h => bc h.symm)
    ext u
    simp [or_comm]
  · apply build bc nab.symm nac.symm (fun h => ab h.symm) (fun h => ac h.symm)
    ext u
    simp [or_left_comm,or_assoc,or_comm]

theorem highOneEdgeBin_card {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : IsCubic G) (hg : 5 ≤ G.girth) :
    (highOneEdgeBin G).card = 5 * cycleCount G 5 := by
  classical
  rw [← fiveFlags_card]
  let witness (D : Finset (Fin n)) (hD : D ∈ highOneEdgeBin G) :=
    Classical.choose (highOneEdgeBin_has_pentagon hG hg hD)
  have hw (D : Finset (Fin n)) (hD : D ∈ highOneEdgeBin G) :
      (witness D hD).defects = D := Classical.choose_spec (highOneEdgeBin_has_pentagon hG hg hD)
  refine Finset.card_bij (fun D hD => (witness D hD).flag)
    (fun D hD => (witness D hD).flag_mem) ?_ ?_
  · intro D hD E hE hef
    have he := ((witness D hD).flags_iff hg (witness E hE)).mpr hef
    exact (hw D hD).symm.trans (he.trans (hw E hE))
  · intro f hf
    obtain ⟨p,rfl⟩ := fiveFlags_has_pentagon hf
    let hD := p.defects_mem hG hg
    exact ⟨p.defects,hD,((witness p.defects hD).flags_iff hg p).mp (hw p.defects hD)⟩

theorem oneEdge_fiveCycle_bin {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : IsCubic G) (hg : 5 ≤ G.girth) :
    (((extremalHist G 3).map (fun q => ((q.1 : ℤ),(q.2 : ℤ)))).count (1,(n : ℤ)-8) : ℚ) =
      5 * (cycleCount G 5 : ℚ) := by
  rw [extremal_count_filter]
  exact_mod_cast highOneEdgeBin_card G hG hg

end PhaseEncodedQGE.Supplement.GirthTriples

end

section -- SixCounts


open scoped ENat
open SimpleGraph PhaseEncodedQGE PhaseEncodedQGE.Supplement

namespace PhaseEncodedQGE.Supplement.GirthTriples

theorem exactOneEdge_fiveCycle_bin (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : IsCubic G) (hg : (5 : ℕ∞) ≤ G.girth) :
    (((extremalHist G 3).map (fun q => ((q.1 : ℤ),(q.2 : ℤ)))).count (1,(n : ℤ)-8) : ℚ) =
      5 * (cycleCount G 5 : ℚ) :=
  oneEdge_fiveCycle_bin G hG (by exact_mod_cast hg)

theorem oddOneEdge_fiveCycle_bin {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : IsCubic G) (hg : (5 : ℕ∞) ≤ G.girth) :
    ((oddHist G 3).count ((-1,-2),(-((n : ℤ)-10)-2,3*2-7)) : ℚ) =
      5 * (cycleCount G 5 : ℚ) := by
  calc
    _ = (((extremalHist G 3).map (fun p => ((p.1 : ℤ),(p.2 : ℤ)))).count
        (1,(n : ℤ)-10+2) : ℚ) := by
      exact_mod_cast a16_one_edge_reading_conversion n G hG hg (2 : ℤ)
    _ = _ := by
      rw [show (n : ℤ)-10+2 = (n : ℤ)-8 by ring]
      exact exactOneEdge_fiveCycle_bin n G hG hg

def sixRemainingCounts : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsCubic G → (5 : ℕ∞) ≤ G.girth →
    let E := (extremalHist G 3).map (fun p => ((p.1 : ℤ),(p.2 : ℤ)))
    let N := (n : ℚ)
    let C₅ := (cycleCount G 5 : ℚ)
    let C₆ := (cycleCount G 6 : ℚ)
    (E.count (1,(n : ℤ)-10) : ℚ) = 3/2*N*(N-14)+5*C₅ ∧
    (E.count (1,(n : ℤ)-9) : ℚ) = 12*N-10*C₅ ∧
    (E.count (3,(n : ℤ)-12) : ℚ) = (n.choose 3 : ℚ)-9/2*N^2+41*N-5*C₅-2*C₆ ∧
    (E.count (3,(n : ℤ)-11) : ℚ) = 3*N^2-48*N+10*C₅+6*C₆ ∧
    (E.count (3,(n : ℤ)-10) : ℚ) = 12*N-5*C₅-6*C₆ ∧
    (E.count (3,(n : ℤ)-9) : ℚ) = N+2*C₆

theorem a16_iff_six_counts_left {full seven : Prop}
    (previous : full ↔ seven)
    (characterization : seven ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsCubic G → (5 : ℕ∞) ≤ G.girth →
        let E := (extremalHist G 3).map (fun p => ((p.1 : ℤ),(p.2 : ℤ)))
        let N := (n : ℚ)
        let C₅ := (cycleCount G 5 : ℚ)
        let C₆ := (cycleCount G 6 : ℚ)
        (E.count (1,(n : ℤ)-10) : ℚ) = 3/2*N*(N-14)+5*C₅ ∧
        (E.count (1,(n : ℤ)-9) : ℚ) = 12*N-10*C₅ ∧
        (E.count (1,(n : ℤ)-8) : ℚ) = 5*C₅ ∧
        (E.count (3,(n : ℤ)-12) : ℚ) = (n.choose 3 : ℚ)-9/2*N^2+41*N-5*C₅-2*C₆ ∧
        (E.count (3,(n : ℤ)-11) : ℚ) = 3*N^2-48*N+10*C₅+6*C₆ ∧
        (E.count (3,(n : ℤ)-10) : ℚ) = 12*N-5*C₅-6*C₆ ∧
        (E.count (3,(n : ℤ)-9) : ℚ) = N+2*C₆) : full ↔ sixRemainingCounts := by
  constructor
  · intro h n G hG hg
    rcases characterization.mp (previous.mp h) n G hG hg with ⟨a,b,_,c,d,e,f⟩
    exact ⟨a,b,c,d,e,f⟩
  · intro h
    apply previous.mpr
    apply characterization.mpr
    intro n G hG hg
    rcases h n G hG hg with ⟨a,b,c,d,e,f⟩
    exact ⟨a,b,exactOneEdge_fiveCycle_bin n G hG hg,c,d,e,f⟩

def a16_iff_six_counts := a16_iff_six_counts_left a16_iff_seven_counts Iff.rfl

end PhaseEncodedQGE.Supplement.GirthTriples

end

open scoped ENat
open SimpleGraph PhaseEncodedQGE PhaseEncodedQGE.Supplement

theorem solution (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : IsCubic G) (hg : (5 : ℕ∞) ≤ G.girth) :
    ((((extremalHist G 3).map (fun q => ((q.1 : ℤ),(q.2 : ℤ)))).count (1,(n : ℤ)-8) : ℚ) =
      5 * (cycleCount G 5 : ℚ)) ∧
    (((oddHist G 3).count ((-1,-2),(-((n : ℤ)-10)-2,3*2-7)) : ℚ) =
      5 * (cycleCount G 5 : ℚ)) := by
  exact ⟨PhaseEncodedQGE.Supplement.GirthTriples.exactOneEdge_fiveCycle_bin n G hG hg,
    PhaseEncodedQGE.Supplement.GirthTriples.oddOneEdge_fiveCycle_bin G hG hg⟩
