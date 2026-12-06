-- Prove2me | solution 1 for ssc_d1_machine_leaf
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:18:41.555283+00:00
-- url     : https://prove2.me/submissions/f66b06a9-d2c7-4b7e-8a4e-60ad554c527f

import Definitions.hex_e1.hex_cb.Def_SscLeafMachine
import Theorems.hex_d7.hex_1e.Thm_ssc_d1_machine_leaf_sum
import Theorems.hex_1e.hex_ed.Thm_ssc_d1_leaf_record_sum

open Ssc Ssc.D1 Ssc.D1.LeafProduct Ssc.D1.LeafSumMachine Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode Ssc.StackCode.Workflow
open OAI.Algorithms.SubexponentialSAT

set_option maxRecDepth 4096
attribute [local irreducible] LeafSumMachine.routine LeafInstall.prepare

/-- Evaluate an entire leaf from its serialized recursive graph. The result is the
same block used in the mathematical contraction recursion. The number of graph edges
and the most expensive vertex exponent occur only in the running time. -/
theorem solution {states} (M : Machine states) : ∃ D : ℕ,∀ {d k A b W : ℕ}
    (I : Input) (entry : Entry I) (ev : Evaluates M A b I entry) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic)
    (p E : ℕ) (G : PortNetwork (integralTower (wordPolynomial w) (k+1))) (refs : Fin G.left ⊕ Fin G.right→VertexRecord I.left I.right d k)
    (tail : List Bool) (s : Store LeafInstall.Size) (B : ℕ),
    (∀ i bits,(refs i).value mon (fun v=>RingCode.bitVector (p:=v) w) (GraphRows.root k I entry w mon) bits=G.entryOf i bits) →
    (∀r∈GraphRows.rows G refs,VertexCall.WellFormed I r.1.length r.2 ∧ VertexCall.exponent W r.2≤E) →
    0<I.prec → I.ell=k+1 → (A:ℝ)*(I.s:ℝ)^(9/10:ℝ)≤(W:ℝ) → (I.s+(encode I).length+2)^b≤B → 2≤B → Fits s B →
    s (LeafInstall.outer 0)=G.frameBits refs++tail → s (LeafInstall.outer 30)=NativeStack.bodyBits (encode I) →
    s (LeafInstall.outer 8)=List.ofFn w → (s (LeafInstall.outer 9)).length=k+1 → (s (LeafInstall.outer 10)).length=p+1 →
    (s (LeafInstall.outer 11)).length=I.prec →
    ∃ (t : ℕ) (out : Store LeafInstall.Size), t≤B^D*2^(E+G.edges) ∧
      (LeafMachine.routine M).Returns (B^D) (ListRegisterProgram.wordStore s) t (ListRegisterProgram.wordStore out) ∧
      LeafMachine.Result s out tail ((TapeCodec.block d k (p+1)).write (leafBlock mon d k (p+1) (RingCode.bitVector w) G)) := by
  obtain ⟨d0,e0,eval⟩ := ssc_d1_machine_leaf_sum M
  obtain ⟨f,cap⟩ := LeafMachine.normalize d0 e0
  obtain ⟨D,call⟩ := windowRun LeafInstall.inner LeafInstall.prepare (LeafSumMachine.routine M) (WordCall.finish LeafMachine.api)
    LeafInstall.poly (WordCall.polys LeafMachine.api).2 f
  refine ⟨D,?_⟩
  intro d k A b W I entry ev w mon p E G refs tail s B correct proper positive ell time_ size big fits raw net modulus order prec root
  let rows := GraphRows.rows G refs
  let c := TapeCodec.block d k (p+1)
  let ans := c.write (leafBlock mon d k (p+1) (RingCode.bitVector w) G)
  let a := LeafInstall.prepare.proc.result s ∘ LeafInstall.inner
  have setup := LeafInstall.ready p I w rows tail G.left G.right s (GraphRows.length G refs)
    (raw.trans (GraphRows.frame G refs tail)) net modulus order prec root
  let post (o : Store LeafProduct.Size) := o (data 0)=tail ∧ o (reg 4)=ans
  have run (H : ℕ) (enough : B≤H) (large : 2≤H) (fit : Fits a H) :
      ∃ t o,t≤H^f*2^(E+G.edges) ∧ (LeafSumMachine.routine M).Returns (H^f)
        (ListRegisterProgram.wordStore a) t (ListRegisterProgram.wordStore o) ∧ post o := by
    obtain ⟨u,o,cost,tr,_,_,next,ans_⟩ := eval I entry ev w mon rows tail E a H positive ell time_ (size.trans enough) large fit
      setup.1 proper setup.2.1 setup.2.2
    have limits := cap H G.edges E large
    exact ⟨u,o,cost.trans limits.2,widen _ tr limits.1,next,
      ans_.trans (congrArg c.write (ssc_d1_leaf_record_sum I entry w mon p G refs correct))⟩
  obtain ⟨u,o,cost,tr,h⟩ := call s post big fits run
  exact ⟨u,_,cost,tr,LeafMachine.output s o tail ans h.1 h.2⟩
