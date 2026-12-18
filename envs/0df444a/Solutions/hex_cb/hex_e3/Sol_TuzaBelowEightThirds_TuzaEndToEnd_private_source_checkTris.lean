-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.private_source_checkTris
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:41:38.302385+00:00
-- url     : https://prove2.me/submissions/f2f87c4b-32b1-4b09-a83a-ca14c22304e6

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
import Theorems.hex_9c.hex_33.Thm_TuzaBelowEightThirds_TuzaEndToEnd_IsCheckTri_card_checkSources_bounds
import Theorems.hex_76.hex_07.Thm_TuzaBelowEightThirds_TuzaEndToEnd_private_two_gate_exclusive

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {q : Finset V} {a b z x : V}
    (hpriv : IsPrivateSource lt q)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (hq_eq : q = {a, b, z}) (hbase : sourceBaseSet lt.O q = {s(a, b)})
    (hgates : sourceGates lt.O q = {s(a, z), s(b, z)})
    (hverts : sourceBaseVerts lt.O q = {a, b})
    (hfree : freeApices lt q = {x}) (J : Finset V) :
    (IsCheckTri lt J ∧ q ∈ checkSources lt J) ↔ (J = {a, z, x} ∨ J = {b, z, x}) := by
  obtain ⟨hqQ, J0, hJ0, hcs0⟩ := hpriv
  have hJ0_is : J0 = {a, z, x} ∨ J0 = {b, z, x} := by
    have hnd : ¬ Disjoint (triEdges J0) (triEdges q) :=
      (Finset.mem_filter.mp (by rw [hcs0]; simp : q ∈ checkSources lt J0)).2
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨e, heJ0, heq⟩ := hnd
    have heGate := hJ0.inter_source_subset_gates hqQ (Finset.mem_inter.mpr ⟨heJ0, heq⟩)
    rw [hgates, Finset.mem_insert, Finset.mem_singleton] at heGate
    rcases heGate with rfl | rfl
    · obtain ⟨y, _, hay, hzy, hJ0_eq, _⟩ := tri_destruct_of_mem_triEdges hJ0.1.card_eq heJ0
      have ⟨_, _, hfy, _⟩ := one_gate_private hJ0 hcs0 hab haz hbz hay hzy hq_eq hbase hgates
        hverts hJ0_eq
      have hyx : y = x := Finset.mem_singleton.mp (by rw [← hfree, hfy]; simp)
      exact Or.inl (hyx ▸ hJ0_eq)
    · obtain ⟨y, _, hby, hzy, hJ0_eq, _⟩ := tri_destruct_of_mem_triEdges hJ0.1.card_eq heJ0
      have hq_ba : q = {b, a, z} := by rw [hq_eq]; ext v; simp; tauto
      have hb_ba : sourceBaseSet lt.O q = {s(b, a)} := by
        rw [hbase, Sym2.eq_swap (a := a) (b := b)]
      have hg_ba : sourceGates lt.O q = {s(b, z), s(a, z)} := by
        rw [hgates]; ext e; simp; tauto
      have hv_ba : sourceBaseVerts lt.O q = {b, a} := by
        rw [hverts]; ext v; simp; tauto
      have ⟨_, _, hfy, _⟩ := one_gate_private hJ0 hcs0 hab.symm hbz haz hby hzy hq_ba hb_ba
        hg_ba hv_ba hJ0_eq
      have hyx : y = x := Finset.mem_singleton.mp (by rw [← hfree, hfy]; simp)
      exact Or.inr (hyx ▸ hJ0_eq)
  have hboth : (IsCheckTri lt {a, z, x} ∧ checkSources lt {a, z, x} = {q}) ∧
      (IsCheckTri lt {b, z, x} ∧ checkSources lt {b, z, x} = {q}) := by
    have hx_mem : x ∈ freeApices lt q := by rw [hfree]; simp
    obtain ⟨hxa, hxb, hxz, _, _, _, _, _⟩ := freePage_destruct hq_eq hbase hverts hab hx_mem
    rcases hJ0_is with hEq | hEq
    · have h1 : IsCheckTri lt {a, z, x} := hEq ▸ hJ0
      have hc1 : checkSources lt {a, z, x} = {q} := hEq ▸ hcs0
      have ⟨_, _, _, _, h2, hc2, _⟩ :=
        one_gate_private h1 hc1 hab haz hbz hxa.symm hxz.symm hq_eq hbase hgates hverts rfl
      exact ⟨⟨h1, hc1⟩, ⟨h2, hc2⟩⟩
    · have h2 : IsCheckTri lt {b, z, x} := hEq ▸ hJ0
      have hc2 : checkSources lt {b, z, x} = {q} := hEq ▸ hcs0
      have hq_ba : q = {b, a, z} := by rw [hq_eq]; ext v; simp; tauto
      have hb_ba : sourceBaseSet lt.O q = {s(b, a)} := by
        rw [hbase, Sym2.eq_swap (a := a) (b := b)]
      have hg_ba : sourceGates lt.O q = {s(b, z), s(a, z)} := by
        rw [hgates]; ext e; simp; tauto
      have hv_ba : sourceBaseVerts lt.O q = {b, a} := by
        rw [hverts]; ext v; simp; tauto
      have ⟨_, _, _, _, h1, hc1, _⟩ :=
        one_gate_private h2 hc2 hab.symm hbz haz hxb.symm hxz.symm hq_ba hb_ba hg_ba hv_ba rfl
      exact ⟨⟨h1, hc1⟩, ⟨h2, hc2⟩⟩
  constructor
  · rintro ⟨hJ, hqJ⟩
    have ⟨hge1, hle2⟩ := hJ.card_checkSources_bounds
    have hcard1 : (checkSources lt J).card = 1 := by
      by_contra hne1
      have hcard2 : (checkSources lt J).card = 2 := by omega
      exact private_two_gate_exclusive hJ0 hcs0 hJ hqJ hcard2
    have hcsJ : checkSources lt J = {q} := by
      obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard1
      have hqr : q = r := Finset.mem_singleton.mp (hr ▸ hqJ)
      exact hr.trans (by rw [hqr])
    have hnd : ¬ Disjoint (triEdges J) (triEdges q) :=
      (Finset.mem_filter.mp hqJ).2
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨e, heJ, heq⟩ := hnd
    have heGate := hJ.inter_source_subset_gates hqQ (Finset.mem_inter.mpr ⟨heJ, heq⟩)
    rw [hgates, Finset.mem_insert, Finset.mem_singleton] at heGate
    rcases heGate with rfl | rfl
    · obtain ⟨y, _, hay, hzy, hJ_eq, _⟩ := tri_destruct_of_mem_triEdges hJ.1.card_eq heJ
      have ⟨_, _, hfy, _⟩ := one_gate_private hJ hcsJ hab haz hbz hay hzy hq_eq hbase hgates
        hverts hJ_eq
      have hyx : y = x := Finset.mem_singleton.mp (by rw [← hfree, hfy]; simp)
      exact Or.inl (hyx ▸ hJ_eq)
    · obtain ⟨y, _, hby, hzy, hJ_eq, _⟩ := tri_destruct_of_mem_triEdges hJ.1.card_eq heJ
      have hq_ba : q = {b, a, z} := by rw [hq_eq]; ext v; simp; tauto
      have hb_ba : sourceBaseSet lt.O q = {s(b, a)} := by
        rw [hbase, Sym2.eq_swap (a := a) (b := b)]
      have hg_ba : sourceGates lt.O q = {s(b, z), s(a, z)} := by
        rw [hgates]; ext e; simp; tauto
      have hv_ba : sourceBaseVerts lt.O q = {b, a} := by
        rw [hverts]; ext v; simp; tauto
      have ⟨_, _, hfy, _⟩ := one_gate_private hJ hcsJ hab.symm hbz haz hby hzy hq_ba hb_ba
        hg_ba hv_ba hJ_eq
      have hyx : y = x := Finset.mem_singleton.mp (by rw [← hfree, hfy]; simp)
      exact Or.inr (hyx ▸ hJ_eq)
  · rintro (rfl | rfl)
    · exact ⟨hboth.1.1, by rw [hboth.1.2]; simp⟩
    · exact ⟨hboth.2.1, by rw [hboth.2.2]; simp⟩
