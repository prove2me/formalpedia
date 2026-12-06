-- Prove2me | solution 1 for ssc_d1_full_stack_trace
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:32:05.40686+00:00
-- url     : https://prove2.me/submissions/ded14fbe-765e-44b0-a44b-77b53f72e6c4

import Definitions.hex_9d.hex_ad.Def_SscGraphBuffers
import Theorems.hex_ee.hex_bb.Thm_ssc_d1_analyzed_visit
import Theorems.hex_6e.hex_5f.Thm_ssc_d1_placed_return
import Theorems.hex_31.hex_03.Thm_ssc_d1_grid_coefficients
import Theorems.hex_8c.hex_80.Thm_ssc_d1_integral_port

open Ssc Ssc.D1 Ssc.D1.VisitGeometry Ssc.D1.NodeMoves Ssc.WordCode Ssc.WordCode.WordFunction

set_option maxRecDepth 9000
set_option maxHeartbeats 1250000

theorem solution (C : ℕ) (density : 0<C) : ∃switch : ℕ,
    ∀{d k deg} (I : Input) (entry : Entry I) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic),
    let f := wordPolynomial (R:=ℤ) w
    Admissible C deg I → d+1=extensionDegree C I.s → f.natDegree=d+1 → Irreducible (f.map (Int.castRingHom (ZMod 2))) →
    (∀p (i : Fin (d+1)),(RingCode.bitVector (p:=p) w).get i=(f.coeff i.val:ZMod (2^p))) →
    ∀(alu : BinaryMagnitude.Sound) (sound : TowerFunction.Sound) (R B : ℕ),VisitParameters.Bounds C I d k R →
    let top := VisitCharges.limit C I.s
    let cutoff := RootControl.threshold switch I.s I.edges
    let ctx := VisitGraph.ctx k cutoff (2^(d+1)) I w
    let native := VisitGraph.native I entry w mon k B cutoff
    let fee := VisitCharges.tariff C I.s (VisitCharges.coefficient C)
    let root := VisitGraph.original I entry w mon k
    FrameCapacity.room (GridSpace.capacity R) top≤B →
    path alu ctx B native (state (NodeFrame.initial (BranchSelection.node root 0 I.prec)) [])
      (ReturnStack.state 3 (VisitGraph.answer root I.prec) []) (3*VisitCharges.expansion fee 0 top) := by
  obtain ⟨switch,analyze⟩ := ssc_d1_analyzed_visit C density
  refine ⟨switch,?_⟩
  intro d k deg I entry w mon f h degree dim irr coef alu sound R B bounds top cutoff ctx native fee root room
  have pos := VisitCharges.tariffPos C I.s (VisitCharges.coefficient C)
  have run (rem : ℕ) : ∀ (D : VisitGraph.Description I entry w mon k) depth p,VisitInvariants.At C D depth p →
      depth+rem=top → ∀trail,FrameUsage.paid R depth trail →
      path alu ctx B native (state (NodeFrame.initial (BranchSelection.node D depth p)) trail) (returned ctx (VisitGraph.answer D p) trail)
        (3*VisitCharges.expansion fee depth rem) := by
    induction rem using Nat.strong_induction_on with
    | h rem ih =>
      intro D depth p inv ht trail paid
      have hd : depth≤top := by omega
      by_cases small : D.graph.edges≤cutoff
      · have leaf := VisitInvariants.leaf alu h inv bounds hd rfl room small trail paid
        exact weaken leaf (Nat.le_mul_of_pos_right 3 (VisitCharges.positive pos depth rem))
      · have internal : cutoff<D.graph.edges := Nat.lt_of_not_ge small
        have active := (VisitInvariants.internal inv internal).2
        have below : depth<top := VisitCharges.internalDepth ((Nat.zero_le _).trans_lt internal) inv.decrease
        cases rem with
        | zero => omega
        | succ left =>
          obtain ⟨pass,enough,rate⟩ := analyze I entry w mon h degree D depth p inv internal
          let V : Placed I entry w mon k cutoff (degreeLimit I.s) := ⟨D,depth,p,inv.valid,pass⟩
          let hmax := VisitCharges.prefixes C I.s (VisitCharges.coefficient C) depth
          let K := 3*VisitCharges.expansion fee (depth+1) left
          have cost : 0<K := Nat.mul_pos (by decide) (VisitCharges.positive pos _ _)
          have odd : PacketWeights.Integral V.P.a := fun c h r=>GridSample.gridOdd c h r (integralPortShift c h (some r))
            ((ssc_d1_grid_coefficients c h r).trans (ssc_d1_integral_port c h r).symm)
          have physical := ssc_d1_placed_return V dim irr coef alu sound odd inv.positive inv.edges enough internal R B top hmax K
            cost native trail paid hd room (VisitInvariants.precision V inv)
            (VisitInvariants.buffers V inv h bounds hd)
            (fun t a=>⟨((rate t a).1.trans bounds.count),(rate t a).2⟩)
            (fun t H hv edges verts saved held=>ih left (Nat.lt_succ_self left) H (depth+1) (V.exponent t)
              (VisitInvariants.child V inv active t H hv edges verts) (by omega) saved held)
          have sh := VisitInvariants.shifts V inv h
          have pt : ctx.points≤VisitCharges.points C I.s := by change 2^(d+1)≤_; rw [degree]; exact VisitParameters.population C I.s
          have mult := Nat.mul_le_mul_right K (VisitCharges.branchMono (h:=hmax) sh pt)
          apply weaken physical
          apply mult.trans
          change fee depth*(3*VisitCharges.expansion fee (depth+1) left)≤3*(fee depth*VisitCharges.expansion fee (depth+1) left)
          exact le_of_eq (by ring)
  have init := run top root 0 I.prec (VisitInvariants.root h) (Nat.zero_add _) [] (by simp [FrameUsage.paid])
  have end_ : returned ctx (VisitGraph.answer root I.prec) []=ReturnStack.state 3 (VisitGraph.answer root I.prec) [] := ReturnStack.atRoot ..
  exact end_ ▸ init
