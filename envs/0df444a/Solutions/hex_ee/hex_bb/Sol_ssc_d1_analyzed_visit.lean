-- Prove2me | solution 1 for ssc_d1_analyzed_visit
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:31:11.271065+00:00
-- url     : https://prove2.me/submissions/f1f90600-2c69-4589-9b54-4f93521a1273

import Definitions.hex_e4.hex_5a.Def_SscVisitInvariants
import Definitions.hex_24.hex_95.Def_SscBranchWords
import Theorems.hex_3e.hex_6d.Thm_ssc_d1_greedy_schedule
import Theorems.hex_8c.hex_8e.Thm_ssc_d1_integer_degree
import Theorems.hex_9d.hex_c3.Thm_ssc_d1_physical_branch_rate

open Ssc Ssc.D1 Ssc.D1.VisitGeometry

set_option maxRecDepth 8000
set_option maxHeartbeats 900000

theorem solution (C : ℕ) (density : 0<C) : ∃switch : ℕ,
    ∀{d k deg} (I : Input) (entry : Entry I) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic),
    Admissible C deg I → d+1=extensionDegree C I.s →
    ∀(D : VisitGraph.Description I entry w mon k) (depth p : ℕ) (inv : VisitInvariants.At C D depth p),
    let cutoff := RootControl.threshold switch I.s I.edges
    let L := NodeDimensions.logScale I.s
    let a := packetLogSize L depth
    let u := phaseWidth L depth
    cutoff<D.graph.edges →
    ∃pass : (greedyPlan D.graph a (degreeLimit I.s) inv.valid).Pass I.s u (degreeLimit I.s),
      let V : Placed I entry w mon k cutoff (degreeLimit I.s) := ⟨D,depth,p,inv.valid,pass⟩
      let ctx := VisitGraph.ctx k cutoff (2^(d+1)) I w
      D.graph.edges*(2*2^a-1)<2^(d+1) ∧ ∀t : Grid a,activeShift u t →
      NodeFrame.count ctx V.N t.val≤VisitCharges.count C I.s ∧
      prefixCount (PointFold.tiers ctx V.N t.val) (PointFold.budget ctx V.N t.val)≤VisitCharges.prefixes C I.s (VisitCharges.coefficient C) depth := by
  obtain ⟨s₀,scheduled⟩ := ssc_d1_greedy_schedule C density
  obtain ⟨L₀,sharp⟩ := ssc_d1_physical_branch_rate C density
  let switch := max s₀ (2^(L₀+7))
  refine ⟨switch,?_⟩
  intro d k deg I entry w mon h dim D depth p inv cutoff L a u internal
  obtain ⟨big,live⟩ := VisitInvariants.internal inv internal
  have large := (le_max_left s₀ (2^(L₀+7))).trans big.le
  have log := VisitInvariants.log h.1
  have active : leafThreshold I.s (Nat.clog 2 I.s)<D.graph.edges := by rw [←log]; exact live
  obtain ⟨P,chosen,_,enough⟩ := (scheduled I.s depth D.graph large inv.valid inv.decrease).2 active
  have plan : ∃(valid : D.graph.Valid (integerDegreeLimit I.s)),
      ∃pass : (greedyPlan D.graph (packetLogSize (Nat.clog 2 I.s) depth) (integerDegreeLimit I.s) valid).Pass I.s
        (phaseWidth (Nat.clog 2 I.s) depth) (integerDegreeLimit I.s),
      D.graph.edges*(2*2^(packetLogSize (Nat.clog 2 I.s) depth)-1)<2^(d+1) := by
    obtain ⟨valid,pass,rfl⟩ := CheckedChild.selected I.s depth D.graph P chosen
    exact ⟨valid,pass,enough.trans_eq (congrArg (fun i : ℕ=>2^i) dim.symm)⟩
  rw [(ssc_d1_integer_degree I.s).1,←log] at plan
  obtain ⟨_,pass,num⟩ := plan
  refine ⟨pass,num,?_⟩
  let V : Placed I entry w mon k cutoff (degreeLimit I.s) := ⟨D,depth,p,inv.valid,pass⟩
  let ctx := VisitGraph.ctx k cutoff (2^(d+1)) I w
  intro t ht
  have wide := VisitInvariants.wide ((le_max_right s₀ (2^(L₀+7))).trans_lt big)
  have q := sharp I.s h.1 wide.1 wide.2
  rw [←log] at q
  have upper := (VisitInvariants.precision V inv t).trans (VisitInvariants.upper h)
  have bound := q I.prec depth p D.graph.edges h.2.2.1 inv.decrease live inv.history V.volume t ht upper
  change NodeFrame.count ctx V.N t.val≤_ ∧ prefixCount (PointFold.tiers ctx V.N t.val) (PointFold.budget ctx V.N t.val)≤_
  have current : NodeFrame.v ctx V.N t.val=V.exponent t := V.current t
  simp only [PointFold.tiers,PointFold.budget,NodeFrame.count,V.edges,current]
  exact bound
