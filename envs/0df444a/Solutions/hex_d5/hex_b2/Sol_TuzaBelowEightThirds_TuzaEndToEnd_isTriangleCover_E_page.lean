-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.isTriangleCover_E_page
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:41:38.106194+00:00
-- url     : https://prove2.me/submissions/872ba8f5-4814-4dc5-82fa-e2a68da361cd

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_93.hex_80.Def_TuzaBelowEightThirds_TuzaAppendixB_part5
import Theorems.hex_fd.hex_7e.Thm_TuzaBelowEightThirds_TuzaEndToEnd_replacement_criterion_P
import Theorems.hex_b3.hex_81.Thm_TuzaBelowEightThirds_TuzaEndToEnd_page_avoid_structure
import Theorems.hex_fe.hex_29.Thm_TuzaBelowEightThirds_TuzaEndToEnd_page_avail_nonempty
import Theorems.hex_07.hex_3a.Thm_TuzaBelowEightThirds_TuzaEndToEnd_page_common_tail_choice
import Theorems.hex_e6.hex_0a.Thm_TuzaBelowEightThirds_TuzaEndToEnd_page_common_head_choice
import Theorems.hex_fb.hex_a4.Thm_TuzaBelowEightThirds_TuzaEndToEnd_page_common_head_extend

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section SourceDecomposition

variable {V : Type*} [DecidableEq V]


end SourceDecomposition


section ReplacementAndCollisions

variable {V : Type*} [DecidableEq V]


end ReplacementAndCollisions


section ContactClassification

variable {V : Type*} [DecidableEq V]


end ContactClassification


section GreedyGrouping

variable {V : Type*} [DecidableEq V]


end GreedyGrouping


section PageCovers

variable {V : Type*} [DecidableEq V]


omit [DecidableEq V] in
/-- Orientation dichotomy on a triangle: three oriented edges covering the three
edges of a triangle either form a directed 3-cycle (all tails distinct and all
heads distinct) or can be ordered `(0, 1, 2)` as a transitive tournament with
common tail `(0, 1)` and common head `(1, 2)`. -/
 theorem orient_three_edges_tri {u v w : V} {a0 z0 a1 z1 a2 z2 : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (he0 : s(a0, z0) = s(u, v)) (he1 : s(a1, z1) = s(u, w)) (he2 : s(a2, z2) = s(v, w)) :
    (a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 ∧ z0 ≠ z1 ∧ z0 ≠ z2 ∧ z1 ≠ z2) ∨
    (∃ (p : Fin 3 → Fin 3),
      Function.Injective p ∧
      let a : Fin 3 → V := vec3 a0 a1 a2
      let z : Fin 3 → V := vec3 z0 z1 z2
      a (p 0) = a (p 1) ∧ z (p 1) = z (p 2) ∧
      a (p 0) ≠ a (p 2) ∧ z (p 0) ≠ z (p 1) ∧ z (p 0) ≠ z (p 2)) := by
  rw [Sym2.eq_iff] at he0 he1 he2
  rcases he0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases he2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- (u,v), (u,w), (v,w)
    right; exact ⟨vec3 0 1 2, by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [vec3],
      rfl, rfl, huv, hvw, hvw⟩
  · -- (u,v), (u,w), (w,v)
    right; exact ⟨vec3 1 0 2, by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [vec3],
      rfl, rfl, huw, hvw.symm, hvw.symm⟩
  · -- (u,v), (w,u), (v,w): 3-cycle
    left; exact ⟨huw, huv, hvw.symm, huv.symm, hvw, huw⟩
  · -- (u,v), (w,u), (w,v)
    right; exact ⟨vec3 1 2 0, by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [vec3],
      rfl, rfl, huw.symm, huv, huv⟩
  · -- (v,u), (u,w), (v,w)
    right; exact ⟨vec3 0 2 1, by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [vec3],
      rfl, rfl, huv.symm, huw, huw⟩
  · -- (v,u), (u,w), (w,v): 3-cycle
    left; exact ⟨huv.symm, hvw, huw, huw, huv, hvw.symm⟩
  · -- (v,u), (w,u), (v,w)
    right; exact ⟨vec3 2 0 1, by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [vec3],
      rfl, rfl, hvw, huw.symm, huw.symm⟩
  · -- (v,u), (w,u), (w,v)
    right; exact ⟨vec3 2 1 0, by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [vec3],
      rfl, rfl, hvw.symm, huv.symm, huv.symm⟩


end PageCovers

end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : IsTriangleCover G (E_page lt) := by
  intro J hJG hdisj
  obtain ⟨hTH, hQJ_sub, hJ_disj_rest, hgate_data, hQJ_le3⟩ :=
    page_avoid_structure hJG hdisj
  let Q_J := lt.P.filter (fun T => ¬ Disjoint (triEdges J) (triEdges T))
  have hQJ_sub_Q : Q_J ⊆ lt.Q := hQJ_sub.trans (pageAvailSources_subset_Q lt)
  -- Helper: any non-common-tail, non-common-head pair is collision-free
  have hfree_pair : ∀ {q₁ q₂ : Finset V} (hq1 : q₁ ∈ Q_J) (hq2 : q₂ ∈ Q_J) (hne : q₁ ≠ q₂)
      (d₁ : GateData lt J q₁) (d₂ : GateData lt J q₂),
      d₁.a ≠ d₂.a → d₁.z ≠ d₂.z →
      ∀ y₁ ∈ candApices lt q₁ \ J, ∀ y₂ ∈ candApices lt q₂ \ J,
        Disjoint (triEdges (freePageOf lt.O q₁ y₁)) (triEdges (freePageOf lt.O q₂ y₂)) := by
    intro q₁ q₂ hq1 hq2 hne d₁ d₂ hane hzne y₁ hy1 y₂ hy2
    by_contra hcoll
    have hcls := freePage_collision_classification
      (hQJ_sub_Q hq1) (hQJ_sub_Q hq2) hne hTH
      d₁.hab d₁.haz d₁.hbz d₂.hab d₂.haz d₂.hbz d₁.hq_eq d₂.hq_eq
      d₁.hbase d₂.hbase d₁.hverts d₂.hverts d₁.hgate_J d₂.hgate_J
      d₁.hb_not_J d₂.hb_not_J (candApices_subset lt q₁ (Finset.mem_sdiff.mp hy1).1)
      (candApices_subset lt q₂ (Finset.mem_sdiff.mp hy2).1)
      (Finset.mem_sdiff.mp hy1).2 (Finset.mem_sdiff.mp hy2).2 hcoll
    rcases hcls with ⟨haEq, _⟩ | ⟨hzEq, _⟩
    · exact hane haEq
    · exact hzne hzEq
  -- Case split on Q_J.card ∈ {0, 1, 2, 3}
  have hQJ_le3' : Q_J.card ≤ 3 := hQJ_le3
  have hcases : Q_J.card = 0 ∨ Q_J.card = 1 ∨ Q_J.card = 2 ∨ Q_J.card = 3 := by omega
  rcases hcases with hc0 | hc1 | hc2 | hc3
  · -- Case 0: Q_J = ∅
    have hemp : Q_J = ∅ := Finset.card_eq_zero.mp hc0
    obtain ⟨v0, _⟩ := Finset.card_pos.mp (by rw [hJG.card_eq]; omega : 0 < J.card)
    exact replacement_criterion_P lt (hemp ▸ hQJ_sub_Q) hTH (hemp ▸ hJ_disj_rest)
      (x := fun _ => v0) (fun _ h => (Finset.notMem_empty _ h).elim) (by simp)
      (fun _ h => (Finset.notMem_empty _ h).elim)
  · -- Case 1: Q_J = {q₁}
    obtain ⟨q₁, hq1_eq⟩ := Finset.card_eq_one.mp hc1
    have hq1_in : q₁ ∈ Q_J := by rw [hq1_eq]; simp
    let d₁ := Classical.choice (hgate_data q₁ hq1_in)
    obtain ⟨⟨y₁, hy1⟩, hsub1⟩ := page_avail_nonempty hJG hdisj (hQJ_sub hq1_in) d₁
    exact replacement_criterion_P lt (hq1_eq ▸ hQJ_sub_Q) hTH (hq1_eq ▸ hJ_disj_rest)
      (x := fun _ => y₁)
      (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact (hsub1 y₁ hy1).1)
      (by simp)
      (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact (hsub1 y₁ hy1).2)
  · -- Case 2: Q_J = {q₁, q₂}
    obtain ⟨q₁, q₂, hne, h12_eq⟩ := Finset.card_eq_two.mp hc2
    have hq1_in : q₁ ∈ Q_J := by rw [h12_eq]; simp
    have hq2_in : q₂ ∈ Q_J := by rw [h12_eq]; simp
    let d₁ := Classical.choice (hgate_data q₁ hq1_in)
    let d₂ := Classical.choice (hgate_data q₂ hq2_in)
    have hpair_ex : ∃ y₁ ∈ candApices lt q₁ \ J, ∃ y₂ ∈ candApices lt q₂ \ J,
        Disjoint (triEdges (freePageOf lt.O q₁ y₁)) (triEdges (freePageOf lt.O q₂ y₂)) := by
      by_cases htail : d₁.a = d₂.a
      · exact (page_common_tail_choice hTH hdisj (hQJ_sub hq1_in) (hQJ_sub hq2_in)
          hne d₁ d₂ htail).2.2
      · by_cases hhead : d₁.z = d₂.z
        · exact page_common_head_choice hTH hdisj (hQJ_sub hq1_in) (hQJ_sub hq2_in)
            hne d₁ d₂ hhead
        · obtain ⟨y₁, hy1⟩ := (page_avail_nonempty hJG hdisj (hQJ_sub hq1_in) d₁).1
          obtain ⟨y₂, hy2⟩ := (page_avail_nonempty hJG hdisj (hQJ_sub hq2_in) d₂).1
          exact ⟨y₁, hy1, y₂, hy2, hfree_pair hq1_in hq2_in hne d₁ d₂ htail hhead y₁ hy1 y₂ hy2⟩
    obtain ⟨y₁, hy1, y₂, hy2, hdisj12⟩ := hpair_ex
    have hsub1 := (page_avail_nonempty hJG hdisj (hQJ_sub hq1_in) d₁).2 y₁ hy1
    have hsub2 := (page_avail_nonempty hJG hdisj (hQJ_sub hq2_in) d₂).2 y₂ hy2
    let xf : Finset V → V := fun q => if q = q₁ then y₁ else y₂
    exact replacement_criterion_P lt (h12_eq ▸ hQJ_sub_Q) hTH (h12_eq ▸ hJ_disj_rest) (x := xf)
      (fun q hq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · simpa [xf] using hsub1.1
        · simpa [xf, hne.symm] using hsub2.1)
      (fun r₁ h1 r₂ h2 hrne => by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact (hrne rfl).elim
        · simpa [xf, hne.symm] using hdisj12
        · simpa [xf, hne.symm] using hdisj12.symm
        · exact (hrne rfl).elim)
      (fun q hq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · simpa [xf] using hsub1.2
        · simpa [xf, hne.symm] using hsub2.2)
  · -- Case 3: Q_J.card = 3 (all 3 edges of J are occupied gates!)
    obtain ⟨u, v, w, huv, huw, hvw, hJ_eq, hJ_E⟩ := tri_destruct hJG.card_eq
    -- Every edge of J is the gate of a unique source in Q_J
    have hedge_owner : ∀ e ∈ triEdges J, ∃ q ∈ Q_J, e ∈ sourceGates lt.O q := by
      classical
      let f : Finset V → Sym2 V := fun q =>
        if hq : q ∈ Q_J then
          let d := Classical.choice (hgate_data q hq)
          s(d.a, d.z)
        else s(u, v)
      have hf_maps : Set.MapsTo f (Q_J : Set (Finset V)) (triEdges J : Set (Sym2 V)) := by
        intro q hq
        have hq' : q ∈ Q_J := Finset.mem_coe.mp hq
        rw [Finset.mem_coe]; simp only [f, hq', ↓reduceDIte]
        exact (Classical.choice (hgate_data q hq')).hgate_J
      have hf_inj : Set.InjOn f (Q_J : Set (Finset V)) := by
        intro q₁ h1 q₂ h2 hEq
        have h1' : q₁ ∈ Q_J := Finset.mem_coe.mp h1
        have h2' : q₂ ∈ Q_J := Finset.mem_coe.mp h2
        simp only [f, h1', h2', ↓reduceDIte] at hEq
        let d₁ := Classical.choice (hgate_data q₁ h1')
        let d₂ := Classical.choice (hgate_data q₂ h2')
        change s(d₁.a, d₁.z) = s(d₂.a, d₂.z) at hEq
        have hm1 : s(d₁.a, d₁.z) ∈ triEdges q₁ :=
          sourceGates_subset_triEdges lt.O q₁ (by rw [d₁.hgates]; simp)
        have hm2 : s(d₁.a, d₁.z) ∈ triEdges q₂ := by
          rw [hEq]
          exact sourceGates_subset_triEdges lt.O q₂ (by rw [d₂.hgates]; simp)
        exact owner_eq_of_mem_triEdges lt.Q_pack_G (hQJ_sub_Q h1') (hQJ_sub_Q h2') hm1 hm2
      have himg_eq : Q_J.image f = triEdges J := by
        apply Finset.eq_of_subset_of_card_le
        · intro e he
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
          exact hf_maps hq
        · rw [Finset.card_image_of_injOn hf_inj, hc3, card_triEdges_of_card_three hJG.card_eq]
      intro e heJ
      rw [← himg_eq] at heJ
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp heJ
      refine ⟨q, hq, ?_⟩
      simp only [f, hq, ↓reduceDIte]
      rw [(Classical.choice (hgate_data q hq)).hgates]; simp
    obtain ⟨q0, hq0_in, hg0⟩ := hedge_owner s(u, v) (by rw [hJ_E]; simp)
    obtain ⟨q1, hq1_in, hg1⟩ := hedge_owner s(u, w) (by rw [hJ_E]; simp)
    obtain ⟨q2, hq2_in, hg2⟩ := hedge_owner s(v, w) (by rw [hJ_E]; simp)
    -- Every edge of J is occupied in K, so no source in Q_J loses any candidate apex to J
    have hall_occ : ∀ e ∈ triEdges J, e ∈ packEdges lt.K := by
      intro e heJ
      obtain ⟨q, hq, hg⟩ := hedge_owner e heJ
      exact mem_packEdges_iff.mpr ⟨q, lt.Q_subset_K (hQJ_sub_Q hq),
        sourceGates_subset_triEdges lt.O q hg⟩
    have hno_loss : ∀ q ∈ Q_J, ∀ d : GateData lt J q, candApices lt q \ J = candApices lt q := by
      intro q _ d
      rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
      intro y hy hyJ
      have hyf := candApices_subset lt q hy
      obtain ⟨hya, _, _, _, _, _, hay_free, _⟩ :=
        freePage_destruct d.hq_eq d.hbase d.hverts d.hab hyf
      have haJ : d.a ∈ J := (mem_triEdges_mk_iff.mp d.hgate_J).1
      exact (Finset.mem_sdiff.mp hay_free).2
        (hall_occ s(d.a, y) (mem_triEdges_mk_iff.mpr ⟨haJ, hyJ, hya.symm⟩))
    -- Construct GateData for q0 on s(u, v), q1 on s(u, w), q2 on s(v, w)
    have hmk_data : ∀ (q : Finset V) (e : Sym2 V),
        q ∈ Q_J → e ∈ triEdges J → e ∈ sourceGates lt.O q →
        ∃ d : GateData lt J q, s(d.a, d.z) = e := by
      intro q e hq heJ heG
      let d := Classical.choice (hgate_data q hq)
      have he_eq : s(d.a, d.z) = e := by
        have hqQ := hQJ_sub_Q hq
        have hq_ne_J : q ≠ J := d.ne_J
        have hle1 := card_inter_triEdges_le_one_of_ne (lt.Q_pack_G.1 q hqQ).card_eq hJG.card_eq hq_ne_J
        have h1 : s(d.a, d.z) ∈ triEdges q ∩ triEdges J :=
          Finset.mem_inter.mpr ⟨sourceGates_subset_triEdges lt.O q (by rw [d.hgates]; simp), d.hgate_J⟩
        have h2 : e ∈ triEdges q ∩ triEdges J :=
          Finset.mem_inter.mpr ⟨sourceGates_subset_triEdges lt.O q heG, heJ⟩
        by_contra hne_e
        have hpair : ({s(d.a, d.z), e} : Finset (Sym2 V)) ⊆ triEdges q ∩ triEdges J := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2le := Finset.card_le_card hpair
        rw [Finset.card_pair hne_e] at h2le
        omega
      exact ⟨d, he_eq⟩
    obtain ⟨d0, hd0_e⟩ := hmk_data q0 s(u, v) hq0_in (by rw [hJ_E]; simp) hg0
    obtain ⟨d1, hd1_e⟩ := hmk_data q1 s(u, w) hq1_in (by rw [hJ_E]; simp) hg1
    obtain ⟨d2, hd2_e⟩ := hmk_data q2 s(v, w) hq2_in (by rw [hJ_E]; simp) hg2
    -- q0, q1, q2 are pairwise distinct and exhaust Q_J
    have h01 : q0 ≠ q1 := by
      intro hEq
      have hne_e : s(u, v) ≠ s(u, w) := by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hvw h2
        · exact huw h1
      have hle1 := card_inter_triEdges_le_one_of_ne
        (lt.Q_pack_G.1 q0 (hQJ_sub_Q hq0_in)).card_eq hJG.card_eq d0.ne_J
      have hsub : ({s(u, v), s(u, w)} : Finset (Sym2 V)) ⊆ triEdges q0 ∩ triEdges J := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨sourceGates_subset_triEdges lt.O q0 hg0, by rw [hJ_E]; simp⟩
        · exact Finset.mem_inter.mpr
            ⟨sourceGates_subset_triEdges lt.O q0 (hEq ▸ hg1), by rw [hJ_E]; simp⟩
      have h2le := Finset.card_le_card hsub
      rw [Finset.card_pair hne_e] at h2le; omega
    have h02 : q0 ≠ q2 := by
      intro hEq
      have hne_e : s(u, v) ≠ s(v, w) := by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact huv h1
        · exact huw h1
      have hle1 := card_inter_triEdges_le_one_of_ne
        (lt.Q_pack_G.1 q0 (hQJ_sub_Q hq0_in)).card_eq hJG.card_eq d0.ne_J
      have hsub : ({s(u, v), s(v, w)} : Finset (Sym2 V)) ⊆ triEdges q0 ∩ triEdges J := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨sourceGates_subset_triEdges lt.O q0 hg0, by rw [hJ_E]; simp⟩
        · exact Finset.mem_inter.mpr
            ⟨sourceGates_subset_triEdges lt.O q0 (hEq ▸ hg2), by rw [hJ_E]; simp⟩
      have h2le := Finset.card_le_card hsub
      rw [Finset.card_pair hne_e] at h2le; omega
    have h12 : q1 ≠ q2 := by
      intro hEq
      have hne_e : s(u, w) ≠ s(v, w) := by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact huv h1
        · exact huw h1
      have hle1 := card_inter_triEdges_le_one_of_ne
        (lt.Q_pack_G.1 q1 (hQJ_sub_Q hq1_in)).card_eq hJG.card_eq d1.ne_J
      have hsub : ({s(u, w), s(v, w)} : Finset (Sym2 V)) ⊆ triEdges q1 ∩ triEdges J := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨sourceGates_subset_triEdges lt.O q1 hg1, by rw [hJ_E]; simp⟩
        · exact Finset.mem_inter.mpr
            ⟨sourceGates_subset_triEdges lt.O q1 (hEq ▸ hg2), by rw [hJ_E]; simp⟩
      have h2le := Finset.card_le_card hsub
      rw [Finset.card_pair hne_e] at h2le; omega
    have hQJ_eq : Q_J = {q0, q1, q2} := by
      have hsub : ({q0, q1, q2} : Finset (Finset V)) ⊆ Q_J := by
        intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> assumption
      have hc3' : ({q0, q1, q2} : Finset (Finset V)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h12]
        · simp [h01, h02]
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc3', hc3])).symm
    -- Helper to finish from any 3-tuple of pairwise disjoint replacement choices on (r0, r1, r2)
    have hfinish3 : ∀ (r0 r1 r2 : Finset V) (hr0 : r0 ∈ Q_J) (hr1 : r1 ∈ Q_J) (hr2 : r2 ∈ Q_J),
        r0 ≠ r1 → r0 ≠ r2 → r1 ≠ r2 →
        ∀ (dr0 : GateData lt J r0) (dr1 : GateData lt J r1) (dr2 : GateData lt J r2),
        ∀ (y0 y1 y2 : V),
          y0 ∈ candApices lt r0 \ J → y1 ∈ candApices lt r1 \ J → y2 ∈ candApices lt r2 \ J →
          Disjoint (triEdges (freePageOf lt.O r0 y0)) (triEdges (freePageOf lt.O r1 y1)) →
          Disjoint (triEdges (freePageOf lt.O r0 y0)) (triEdges (freePageOf lt.O r2 y2)) →
          Disjoint (triEdges (freePageOf lt.O r1 y1)) (triEdges (freePageOf lt.O r2 y2)) →
          False := by
      intro r0 r1 r2 hr0 hr1 hr2 hne01 hne02 hne12 dr0 dr1 dr2 y0 y1 y2 hy0 hy1 hy2 hd01 hd02 hd12
      have hQJ_r : Q_J = {r0, r1, r2} := by
        have hsub : ({r0, r1, r2} : Finset (Finset V)) ⊆ Q_J := by
          intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> assumption
        have hc3' : ({r0, r1, r2} : Finset (Finset V)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hne12]
          · simp [hne01, hne02]
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc3', hc3])).symm
      have hs0 := (page_avail_nonempty hJG hdisj (hQJ_sub hr0) dr0).2 y0 hy0
      have hs1 := (page_avail_nonempty hJG hdisj (hQJ_sub hr1) dr1).2 y1 hy1
      have hs2 := (page_avail_nonempty hJG hdisj (hQJ_sub hr2) dr2).2 y2 hy2
      let xf : Finset V → V := fun q => if q = r0 then y0 else if q = r1 then y1 else y2
      exact replacement_criterion_P lt (hQJ_r ▸ hQJ_sub_Q) hTH (hQJ_r ▸ hJ_disj_rest) (x := xf)
        (fun q hq => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl
          · simpa [xf] using hs0.1
          · simpa [xf, hne01.symm] using hs1.1
          · simpa [xf, hne02.symm, hne12.symm] using hs2.1)
        (fun s1 h1 s2 h2 hsne => by
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
          · exact (hsne rfl).elim
          · simpa [xf, hne01.symm] using hd01
          · simpa [xf, hne02.symm, hne12.symm] using hd02
          · simpa [xf, hne01.symm] using hd01.symm
          · exact (hsne rfl).elim
          · simpa [xf, hne01.symm, hne02.symm, hne12.symm] using hd12
          · simpa [xf, hne02.symm, hne12.symm] using hd02.symm
          · simpa [xf, hne01.symm, hne02.symm, hne12.symm] using hd12.symm
          · exact (hsne rfl).elim)
        (fun q hq => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl
          · simpa [xf] using hs0.2
          · simpa [xf, hne01.symm] using hs1.2
          · simpa [xf, hne02.symm, hne12.symm] using hs2.2)
    -- Apply orientation dichotomy on the 3 oriented gates
    rcases orient_three_edges_tri huv huw hvw hd0_e hd1_e hd2_e with
      ⟨ha01, ha02, ha12, hz01, hz02, hz12⟩ | ⟨p, hp_inj, htail01, hhead12, ha02, hz01, hz02⟩
    · -- Directed 3-cycle: arbitrary available apices are pairwise collision-free
      obtain ⟨y0, hy0⟩ := (page_avail_nonempty hJG hdisj (hQJ_sub hq0_in) d0).1
      obtain ⟨y1, hy1⟩ := (page_avail_nonempty hJG hdisj (hQJ_sub hq1_in) d1).1
      obtain ⟨y2, hy2⟩ := (page_avail_nonempty hJG hdisj (hQJ_sub hq2_in) d2).1
      exact hfinish3 q0 q1 q2 hq0_in hq1_in hq2_in h01 h02 h12 d0 d1 d2 y0 y1 y2 hy0 hy1 hy2
        (hfree_pair hq0_in hq1_in h01 d0 d1 ha01 hz01 y0 hy0 y1 hy1)
        (hfree_pair hq0_in hq2_in h02 d0 d2 ha02 hz02 y0 hy0 y2 hy2)
        (hfree_pair hq1_in hq2_in h12 d1 d2 ha12 hz12 y1 hy1 y2 hy2)
    · -- Transitive tournament: index the 3 sources and their GateData by Fin 3
      let qvec : Fin 3 → Finset V := vec3 q0 q1 q2
      have hqvec_in : ∀ i : Fin 3, qvec i ∈ Q_J := fun i => by
        fin_cases i
        · exact hq0_in
        · exact hq1_in
        · exact hq2_in
      have hqvec_inj : Function.Injective qvec := by
        intro i j hEq
        fin_cases i <;> fin_cases j
        · rfl
        · exact (h01 hEq).elim
        · exact (h02 hEq).elim
        · exact (h01.symm hEq).elim
        · rfl
        · exact (h12 hEq).elim
        · exact (h02.symm hEq).elim
        · exact (h12.symm hEq).elim
        · rfl
      let dvec : (i : Fin 3) → GateData lt J (qvec i) := fun i =>
        match i with
        | ⟨0, _⟩ => d0
        | ⟨1, _⟩ => d1
        | ⟨2, _⟩ => d2
      have ha_eq : ∀ i : Fin 3, (dvec i).a = vec3 d0.a d1.a d2.a i := fun i => by
        fin_cases i <;> rfl
      have hz_eq : ∀ i : Fin 3, (dvec i).z = vec3 d0.z d1.z d2.z i := fun i => by
        fin_cases i <;> rfl
      let r0 := qvec (p 0)
      let r1 := qvec (p 1)
      let r2 := qvec (p 2)
      let dr0 := dvec (p 0)
      let dr1 := dvec (p 1)
      let dr2 := dvec (p 2)
      have hne01 : r0 ≠ r1 := fun h => by
        have := hp_inj (hqvec_inj h); exact absurd this (by decide)
      have hne02 : r0 ≠ r2 := fun h => by
        have := hp_inj (hqvec_inj h); exact absurd this (by decide)
      have hne12 : r1 ≠ r2 := fun h => by
        have := hp_inj (hqvec_inj h); exact absurd this (by decide)
      have htail' : dr0.a = dr1.a := by rw [ha_eq, ha_eq]; exact htail01
      have hhead' : dr1.z = dr2.z := by rw [hz_eq, hz_eq]; exact hhead12
      have ha02' : dr0.a ≠ dr2.a := by rw [ha_eq, ha_eq]; exact ha02
      have hz02' : dr0.z ≠ dr2.z := by rw [hz_eq, hz_eq]; exact hz02
      -- Step 1: satisfy common-tail constraint on (r0, r1)
      obtain ⟨y0, hy0, y1, hy1, hd01⟩ :=
        (page_common_tail_choice hTH hdisj (hQJ_sub (hqvec_in (p 0)))
          (hQJ_sub (hqvec_in (p 1))) hne01 dr0 dr1 htail').2.2
      -- Step 2: extend to r2 satisfying common-head constraint on (r1, r2)
      obtain ⟨y2, hy2, hd12⟩ :=
        page_common_head_extend hTH hdisj (hQJ_sub (hqvec_in (p 1)))
          (hQJ_sub (hqvec_in (p 2))) hne12 dr1 dr2 hhead'
          (hno_loss r2 (hqvec_in (p 2)) dr2) hy1
      -- Step 3: (r0, r2) has neither common tail nor common head
      have hd02 := hfree_pair (hqvec_in (p 0)) (hqvec_in (p 2)) hne02 dr0 dr2 ha02' hz02'
        y0 hy0 y2 hy2
      exact hfinish3 r0 r1 r2 (hqvec_in (p 0)) (hqvec_in (p 1)) (hqvec_in (p 2))
        hne01 hne02 hne12 dr0 dr1 dr2 y0 y1 y2 hy0 hy1 hy2 hd01 hd02 hd12
