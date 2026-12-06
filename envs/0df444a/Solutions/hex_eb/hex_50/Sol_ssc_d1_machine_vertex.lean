-- Prove2me | solution 1 for ssc_d1_machine_vertex
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:13:37.443351+00:00
-- url     : https://prove2.me/submissions/d3af3cf3-45a1-4d59-9fa6-0155d7a4dfb9

import Definitions.hex_db.hex_8f.Def_SscVertexContracts
import Theorems.hex_f8.hex_e1.Thm_ssc_d1_machine_vertex_branches
import Theorems.hex_7d.hex_5f.Thm_ssc_d1_leaf_ports

open Ssc Ssc.D1 Ssc.D1.VertexCall Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode Ssc.StackCode.Workflow
open OAI.Algorithms.SubexponentialSAT

set_option maxRecDepth 8192
attribute [local irreducible] OriginalValue.routine PacketVertex.routine PortGather.program

private theorem transition {n l r d k} (tag : VertexRecord l r d k) (ps : List (Fin n)) (x : Fin n→Bool)
    (tail : List Bool) (s : Store VertexCall.Size)
    (raw : s (arg 0)=tag.withPorts ps++tail) (assignment : s (arg 1)=List.ofFn x) :
    (route .inspect).select (ListRegisterProgram.wordStore (probe.proc.result s))=some (kind tag) := by
  let a := prepareProbe.proc.result s
  have pick (i : Fin 8) (j : Fin 9) (h : Wiring.lookup i ([(0,0),(1,1)]:List (Fin 8×Fin 9))=some j) :
      a (probeSlots i)=s (arg j) := Wiring.routed probeSlots arg (fun u j=>separate _ j) _ s h
  have h := (ssc_d1_leaf_ports tag ps x tail (a ∘ probeSlots) ((pick 0 0 rfl).trans raw) ((pick 1 1 rfl).trans assignment)).1
  have first : probe.proc.result s (probeSlots 0)=tag.write++tail :=
    (Allocation.atPort probeSlots a (PortGather.program.proc.result (a ∘ probeSlots)) 0).trans h
  simp only [route,Route.select,ListRegisterProgram.wordStore_port,first]
  cases tag <;> rfl

private theorem stableProbe : Stable probe :=
  growth_seq (growth_seq (growth_seq stable_skip (assign_stable _ _)) (assign_stable _ _))
    (Allocation.growth probeSlots PortGather.stable)

private theorem budget (a e : ℕ) : ∃ D : ℕ,∀ B,2≤B →
    (VertexCall.Size+3)*(B+1)+B^a+B^e+5≤B^D := by
  let X := Bound.size
  let expr := Bound.add (.add (.add (.mul (.const (VertexCall.Size+3)) (.add X (.const 1))) (Bracket.powerOf X a)) (Bracket.powerOf X e)) (.const 5)
  obtain ⟨D,h⟩ := expr.power
  exact ⟨D,fun B enough=>by simpa only [expr,X,Bound.eval,Bracket.powerOfEval] using h B enough⟩

/-- A single finite instruction table reads the vertex tag, dispatches to either the
supplied original evaluator or the packet program, and returns the next record and value. -/
theorem solution {states} (M : Machine states) : ∃ D : ℕ,∀ {n d k q A b W : ℕ}
    (I : Input) (entry : Entry I) (ev : Evaluates M A b I entry) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic)
    (tag : VertexRecord I.left I.right d k) (ps : List (Fin n)) (x : Fin n→Bool) (tail : List Bool) (s : Store VertexCall.Size) (B : ℕ),
    0<I.prec → I.ell=k+1 → (A:ℝ)*(I.s:ℝ)^(9/10:ℝ)≤(W:ℝ) → (I.s+(encode I).length+2)^b≤B →
    2≤B → Fits s B → InputWords I w x k q s → WellFormed I ps.length tag → s (arg 0)=tag.withPorts ps++tail →
    Runs (VertexCall.routine M) (B^D) (B^D*2^(exponent W tag)) s tail (encodedValue I entry w mon q tag (ps.map x)) := by
  obtain ⟨a,scan⟩ := Bracket.measure probe probePoly
  obtain ⟨e,branch⟩ := ssc_d1_machine_vertex_branches M
  obtain ⟨D,all_⟩ := budget a e
  refine ⟨D,?_⟩
  intro n d k q A b W I entry ev w mon tag ps x tail s B positive length_ wtime size big fit config well raw
  let t := probe.proc.result s
  let Z := exponent W tag
  have lim := all_ B big
  have cost := (scan B s big fit).1
  have base := packedSize s fit
  obtain ⟨u,pu,head⟩ := wordReturns probe.proc s (B:=B^D) (by omega)
  obtain ⟨v,o,price,tr,out⟩ := branch I entry ev w mon tag ps x tail t B positive length_ wtime size big
    (stableProbe B s big fit) (contextAfter config) well ((probeFrame s 0).trans raw)
  have next := transition tag ps x tail s raw config.assignment
  have stop : (route (kind tag)).select (ListRegisterProgram.wordStore o)=none := by cases tag <;> rfl
  have done_ : Execution (parts M) route (B^D) .inspect (ListRegisterProgram.wordStore s) (u+1+(v+1)) (ListRegisterProgram.wordStore o) :=
    .next head next (.finish (widen _ tr (by omega)) stop)
  have add : B^a+3≤(B^a+3)*2^Z := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (B^a+3) (Nat.one_le_two_pow (n:=Z))
  have elapsed : u+1+(v+1)≤B^D*2^Z := calc
    _ ≤ (B^a+3)+(B^e*2^Z) := by change v≤B^e*2^Z at price; omega
    _ ≤ (B^a+3)*2^Z+B^e*2^Z := Nat.add_le_add_right add _
    _ = (B^a+3+B^e)*2^Z := (Nat.add_mul ..).symm
    _ ≤ B^D*2^Z := Nat.mul_le_mul_right _ (by omega)
  exact ⟨_,o,elapsed,linkedReturns done_,afterProbe out⟩
