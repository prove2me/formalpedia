-- Prove2me | solution 1 for DynApproxIdx.Main.native_copy_errata_sorted_leaf_input
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:54:03.326393+00:00
-- url     : https://prove2.me/submissions/9e1ee072-a7fb-4a0b-9b89-7d189cb0cbed

import Definitions.hex_90.hex_3a.Def_DynApproxIdx_Main_NativeErrataPrivateSortInput
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame
import Theorems.hex_b1.hex_22.Thm_DynApproxIdx_Main_native_prepare_errata_layer_root_header
import Theorems.hex_02.hex_b4.Thm_DynApproxIdx_Main_native_copy_catalog_references

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataPrivateSortInput DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000

private theorem restoreControls {R frame k : ℕ} {rs xs : List ℕ} {s : NatState}
    (space : 128 ≤ frame) (fit : frame+k+rs.length < R) (base : s.mem 63=frame)
    (eq : xs.length=rs.length) (nd : rs.Nodup) (range : ∀ r∈rs,r < 63) (values : ∀ x∈xs,x < R)
    (stored : wordsAt s.mem (frame+k) xs) :
    ∃ d,BEval R (NativeErrataCallFrame.restore k rs) s rs.length d ∧
      rs.map d.mem=xs ∧ d.mem 63=frame ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀ j,j∉rs → d.mem j=s.mem j) := by
  obtain ⟨d,run,valuesD,baseD,ip,ot,preserve⟩:=native_save_and_restore_errata_call_frame.2.1 R frame k rs xs s
    space fit base eq nd range values stored
  refine ⟨d,run,?_,baseD,ip,ot,?_⟩
  · apply List.ext_getElem?
    intro i
    by_cases inRange : i < rs.length
    · have h : i < xs.length := by omega
      rw [List.getElem?_map,List.getElem?_eq_getElem inRange,List.getElem?_eq_getElem h]
      exact congrArg some (valuesD i rs[i] xs[i] (List.getElem?_eq_getElem inRange) (List.getElem?_eq_getElem h))
    · have h : ¬ i < xs.length := by omega
      rw [List.getElem?_map,List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
      rfl
  · exact preserve

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop := e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩
private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2

private theorem bindSource {R src n : ℕ} (u : NatState) (p60 : u.mem 60=src) (p9 : u.mem 9=n)
    (ptr : src < R) (size : n < R) :
    ∃ d,BEval R bind u 2 d ∧ d.mem 51=src ∧ d.mem 52=n ∧ d.input=u.input ∧ d.output=u.output ∧
      ∀ j,j≠51 → j≠52 → d.mem j=u.mem j := by
  let a:=u.put 51 src
  let d:=a.put 52 n
  have p9A : a.mem 9=n := by simpa [a,NatState.put] using p9
  have first : BEval R (.set 51 (reg 60)) u 1 a := putValue (regVal u 60 _ (by decide) p60 ptr)
  have next : BEval R (.set 52 (reg 9)) a 1 d := putValue (regVal a 9 _ (by decide) p9A size)
  refine ⟨d,.seq first (.seq next (.skip _)),by simp [d,a,NatState.put],by simp [d,NatState.put],rfl,rfl,?_⟩
  intro j u v
  simp [d,a,NatState.put,Function.update_of_ne u,Function.update_of_ne v]

private theorem regs (j : ℕ) (h : j∈([59,61] : List ℕ)) : j < 63 := by simp at h;omega

theorem solution : NativeErrataPrivateSortInput.Spec := by
  constructor
  · intro R frame g src dst table base top refs s ready
    obtain ⟨floor,fit,gLo,gFit⟩:=ready.limits
    obtain ⟨low,srcLow,pFit,sFit⟩:=ready.inputs
    have away := ready.stackAway
    obtain ⟨u,prep,controls,ui,uo,heapU⟩:=native_prepare_errata_layer_root_header.1 R frame g src dst table refs.length base
      top s floor fit gLo gFit ready.values ready.config ready.args.1 ready.args.2 ready.stack
    obtain ⟨u63,u6,u60,u8,u9,stackAt,sortAt,_,_,_,_,_⟩:=controls
    have refsU : wordsAt u.mem table refs := fun i ib=>(heapU _ (by omega) (ready.held _ (by omega) (by omega))).trans (ready.stored i ib)
    obtain ⟨v,pick,copyV,origV,_,vi,vo,heapV⟩:=native_copy_catalog_references.1 R table src refs u
      low srcLow pFit sFit ready.disjoint u8 u9 u60 refsU ready.words
    have srcV : v.mem 60=src := (heapV _ (by decide) (Or.inl (by omega))).trans u60
    have countV : v.mem 9=refs.length := (heapV _ (by decide) (Or.inl (by omega))).trans u9
    obtain ⟨w,bind,w51,w52,wi,wo,heapW⟩:=bindSource (R:=R) v srcV countV (by omega)
      (ready.values refs.length (by simp))
    have same (j : ℕ) (low : 128 ≤ j) (apart : j<src ∨ src+refs.length≤j) : w.mem j=u.mem j :=
      (heapW _ (by omega) (by omega)).trans (heapV _ (by omega) apart)
    have w63 := (heapW _ (by decide) (by decide)).trans ((heapV _ (by decide) (Or.inl (by omega))).trans u63)
    have savedAt : wordsAt w.mem (frame+30) [base,top] := by
      intro i ib
      have iFit : i < 2 := ib
      exact (same _ (by omega) (Or.inl (by omega))).trans (stackAt i ib)
    have stackFit (j : ℕ) (hit : j∈[base,top]) : j<R := ready.values j (by simp at hit ⊢;tauto)
    obtain ⟨d,recover,values,d63,di,doo,heapD⟩:=restoreControls
      (R:=R) (frame:=frame) (k:=30) (rs:=[59,61]) (xs:=[base,top])
      floor (by change frame+30+2<R;omega) w63 rfl (by decide) regs stackFit savedAt
    have stackD : d.mem 59=base ∧ d.mem 61=top := by simpa using values
    have hold (j : ℕ) (lo : 128 ≤ j) : d.mem j=v.mem j :=
      (heapD _ (fun h=>by have := regs j h;omega)).trans (heapW _ (by omega) (by omega))
    have duration : BEval R program s (20+((3*refs.length+2)+(2+2))) d := .seq prep (.seq pick (.seq bind recover))
    refine ⟨d,by simpa only [show 20+((3*refs.length+2)+(2+2))=3*refs.length+26 by omega] using duration,
      ⟨stackD.1,stackD.2,d63⟩,(heapD 51 (by decide)).trans w51,(heapD 52 (by decide)).trans w52,
      fun i ib=>(hold _ (by omega)).trans (copyV i ib),fun i ib=>(hold _ (by omega)).trans (origV i ib),?_,
      di.trans (wi.trans (vi.trans ui)),doo.trans (wo.trans (vo.trans uo)),?_⟩
    · intro i ib
      have count : i < 2 := ib
      have original := sortAt i (by change i<3;omega)
      have word : ([g,dst,refs.length] : List ℕ)[i]! = ([g,dst] : List ℕ)[i]! := by
        rcases (show i=0 ∨ i=1 by omega) with rfl | rfl <;> rfl
      rw [word] at original
      exact (hold _ (by omega)).trans ((heapV _ (by omega) (Or.inl (by omega))).trans original)
    · intro j low safe apart
      exact (hold _ low).trans ((heapV _ (by omega) apart).trans (heapU _ low safe))
  · refine ⟨native_prepare_errata_layer_root_header.2,native_copy_catalog_references.2,?_,
      (native_save_and_restore_errata_call_frame.2.2 30 [59,61] regs).2⟩
    dsimp [NativeErrataPrivateSortInput.bind,cmds,Cmd.room,Expr.need]
    decide
