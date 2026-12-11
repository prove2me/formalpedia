-- Prove2me | solution 1 for DynApproxIdx.Main.native_build_stable_errata_routing_with_log
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:36:38.910082+00:00
-- url     : https://prove2.me/submissions/bf9063ca-6d05-4c8c-9440-55950615175a

import Definitions.hex_bc.hex_d3.Def_DynApproxIdx_Main_NativeStableNumericRouteLog
import Definitions.hex_06.hex_86.Def_DynApproxIdx_Main_NativeBuildDepthRouting
import Theorems.hex_71.hex_46.Thm_DynApproxIdx_Main_native_stable_sort_numeric_tags_with_selected_bank
import Theorems.hex_cc.hex_df.Thm_DynApproxIdx_Main_native_group_and_build_numeric_routing_log

open DynApproxIdx.Main DynApproxIdx.Main.NativeBuildDepthRouting DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeRopePrefix (value slot)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeGroupAndRouteNumericTags (queueWords nodeWords apart)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem stored {R g : ℕ} (s : NatState) (r v : ℕ) (r6 : s.mem 6=g) (rlo : 128 ≤ g)
    (room : g+r < R) (hit : s.mem (g+r)=v) (fit : v < R) :
    val R s (value r) v := by
  have addr : (slot r).eval s.mem=g+r := by change s.mem 6+r=g+r;rw [r6]
  refine ⟨?_,?_,?_,?_⟩
  · change s.mem ((slot r).eval s.mem)=v
    rw [addr,hit]
  · exact ⟨⟨Or.inl (by decide),r6 ▸ (by omega)⟩,by change r < R;omega⟩
  · rw [addr]
    exact Or.inr (by omega)
  · rw [addr,hit]
    exact fit

private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2


private theorem fetch {R g b q node : ℕ} (s : NatState) (glo : 128 ≤ g) (room : g+36<R)
    (gS : s.mem 6=g) (bS : s.mem (g+33)=b) (qS : s.mem (g+34)=q) (nS : s.mem (g+35)=node)
    (bf : b<R) (qf : q<R) (nf : node<R) :
    ∃ d,BEval R NativeBuildDepthRouting.prepare s 3 d ∧ d.mem 40=b ∧ d.mem 41=q ∧ d.mem 42=node ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,j≠40 → j≠41 → j≠42 → d.mem j=s.mem j := by
  let u:=s.put 40 b
  let w:=u.put 41 q
  let d:=w.put 42 node
  have gU : u.mem 6=g := gS
  have gW : w.mem 6=g := gU
  have ukeep (j : ℕ) (ne : j≠40) : u.mem j=s.mem j := Function.update_of_ne ne _ _
  have wkeep (j : ℕ) (a : j≠40) (b : j≠41) : w.mem j=s.mem j := (Function.update_of_ne b _ _).trans (ukeep j a)
  have first : BEval R (.set 40 (value 33)) s 1 u := putValue (stored s 33 b gS glo (by omega) bS bf)
  have second : BEval R (.set 41 (value 34)) u 1 w := putValue (stored u 34 q gU glo (by omega) ((ukeep _ (by omega)).trans qS) qf)
  have third : BEval R (.set 42 (value 35)) w 1 d := putValue (stored w 35 node gW glo (by omega) ((wkeep _ (by omega) (by omega)).trans nS) nf)
  exact ⟨d,.seq first (.seq second (.seq third (.skip _))),
    by simp [d,w,u,NatState.put],by simp [d,w,NatState.put],by simp [d,NatState.put],rfl,rfl,
    fun j a b c=>(Function.update_of_ne c _ _).trans (wkeep j a b)⟩

theorem solution : NativeStableNumericRouteLog.Spec := by
  constructor
  · intro σ m src dst a out bucket queue node tags ids s data projBank bucketBank queueBank nodeBank
    let low:=data.numeric.sorting.numeric.scratch.1
    have capEq:=data.capEq
    obtain ⟨i,base,u,ord,ib,sorted,bank,perm,mergeOrder,refer,tagOrder,tagMem,ip,ot,gU,pickU,outU,lenU,keep⟩:=
      native_stable_sort_numeric_tags_with_selected_bank.1 m src dst a out tags ids s data.numeric.sorting projBank
    have header (j : ℕ) (hj : m.g+33≤j)
        (saved : m.held j ∧ NativeMergeCatalog.outside src ids.length j ∧ NativeMergeCatalog.outside dst ids.length j ∧
          NativeMergeCatalog.outside out ids.length j) : u.mem j=s.mem j :=
      keep j saved.1 (by omega) (by unfold NativeCatalogSortPass.control;omega) saved.2.1 saved.2.2.1 saved.2.2.2
    have bU : u.mem (m.g+33)=bucket := (header _ (by omega) data.numeric.headerKept).trans data.numeric.header
    have qU : u.mem (m.g+34)=queue := (header _ (by omega) (data.held _ (by simp))).trans data.queueWord
    have nU : u.mem (m.g+35)=node := (header _ (by omega) (data.held _ (by simp))).trans data.nodeWord
    obtain ⟨v,prep,bV,qV,nV,vi,vo,frame⟩:=fetch u low data.room gU bU qU nU
      (by have := data.numeric.bucketHigh;omega) (by have := data.queueFit;omega) (by have := data.nodeFit;omega)
    let keys:=NativeTagProjection.values tags ord
    have len : keys.length=ids.length := by simpa [keys,NativeTagProjection.values] using perm.length_eq
    have keyFit (j : ℕ) (inc : j∈keys) : j < cap σ := by
      obtain ⟨r,inList,rfl⟩:=List.mem_map.mp inc
      obtain ⟨_,_,stored⟩:=data.numeric.sorting.numeric.layout s data.numeric.sorting.state.1
      rw [←capEq]
      exact (stored r (data.numeric.sorting.idsFit r (perm.mem_iff.mp inList))).2
    have lowOut:=data.numeric.sorting.outLow
    have tagsReal : wordsAt v.mem out keys := fun p h=>(frame _ (by omega) (by omega) (by omega)).trans (tagMem p h)
    have group : NativeGroupNumericTags.Input (cap σ) m.g out bucket keys v := by
      refine ⟨low,?_,lowOut,?_,data.numeric.bucketLow,?_,?_,keyFit,tagsReal,
        (frame 6 (by decide) (by decide) (by decide)).trans gU,(frame 18 (by decide) (by decide) (by decide)).trans outU,
        (frame 1 (by decide) (by decide) (by decide)).trans (lenU.trans len.symm),
        (frame _ (by omega) (by omega) (by omega)).trans bU⟩
      · rw [←capEq]
        exact data.numeric.sorting.header
      · rw [←capEq,len]
        exact data.numeric.sorting.outFit
      · rw [←capEq,len]
        exact data.numeric.bucketHigh
      · rw [len]
        exact data.numeric.projectionSep
    have routeInput : NativeGroupAndRouteNumericTags.Input σ m.g out bucket queue node keys v := by
      refine ⟨group,data.queueLow,?_,data.nodeLow,?_,?_,?_,?_,bV,qV,nV⟩
      · rw [←capEq,len]
        exact data.queueFit
      · rw [←capEq,len]
        exact data.nodeFit
      · simpa [NativeGroupAndRouteNumericTags.bucketWords,len] using data.bucketQueue
      · simpa [NativeGroupAndRouteNumericTags.bucketWords,len] using data.bucketNode
      · simpa [len] using data.nodeQueue
    obtain ⟨j,d,visit,jb,route,good,tagsEq,buckets,root,trace,count,allJobs,stored,shapes,di,doo,final⟩:=
      native_group_and_build_numeric_routing_log.1 σ m.g out bucket queue node keys v tagOrder routeInput
    have bLo : 128 ≤ base := by
      obtain ⟨_,_,sLo,dLo,_⟩:=data.numeric.sorting.fit
      rcases bank with rfl|rfl <;> assumption
    have bApart : apart base ids.length bucket (3*ids.length) := by
      rcases bank with rfl|rfl
      · exact data.numeric.sourceSep
      · exact data.numeric.otherSep
    have qApart : apart base ids.length queue (queueWords ids.length) := by
      rcases bank with rfl|rfl
      · exact data.sourceQueue
      · exact data.otherQueue
    have nApart : apart base ids.length node (nodeWords ids.length) := by
      rcases bank with rfl|rfl
      · exact data.sourceNode
      · exact data.otherNode
    have allFrame (j : ℕ) (jLo : 128 ≤ j) (b : NativeMergeCatalog.outside bucket (3*ids.length) j)
        (q : NativeMergeCatalog.outside queue (queueWords ids.length) j)
        (n : NativeMergeCatalog.outside node (nodeWords ids.length) j) : d.mem j=u.mem j := by
      have bCut : j < bucket ∨ bucket+NativeGroupAndRouteNumericTags.bucketWords keys.length ≤ j := by
        simpa [NativeMergeCatalog.outside,NativeGroupAndRouteNumericTags.bucketWords,len] using b
      have qCut : j < queue ∨ queue+queueWords keys.length ≤ j := by simpa [NativeMergeCatalog.outside,len] using q
      have nCut : j < node ∨ node+nodeWords keys.length ≤ j := by simpa [NativeMergeCatalog.outside,len] using n
      exact (final j jLo bCut qCut nCut).trans (frame j (by omega) (by omega) (by omega))
    have picked : d.mem (m.g+13)=base := (allFrame _ (by omega) bucketBank queueBank nodeBank).trans pickU
    refine ⟨i+(3+j),base,d,ord,visit,?_,.seq sorted (.seq prep (capEq.symm ▸ route)),bank,picked,perm,mergeOrder,?_,
      good,tagsEq,buckets,root,trace,count,allJobs,stored,shapes,di.trans (vi.trans ip),doo.trans (vo.trans ot),?_⟩
    · rw [len] at jb
      omega
    · intro p within
      have wp : p < ids.length := within.trans_le (le_of_eq perm.length_eq)
      simp only [apart] at bApart qApart nApart
      have bucketSide : base+p < bucket ∨ bucket+NativeGroupAndRouteNumericTags.bucketWords keys.length ≤ base+p := by
        unfold NativeGroupAndRouteNumericTags.bucketWords
        rw [len]
        omega
      have queueSide : base+p < queue ∨ queue+queueWords keys.length ≤ base+p := by rw [len];omega
      have nodeSide : base+p < node ∨ node+nodeWords keys.length ≤ base+p := by rw [len];omega
      exact (final (base+p) (by omega) bucketSide queueSide nodeSide).trans
        ((frame (base+p) (by omega) (by omega) (by omega)).trans (refer p within))
    · intro idx held lo off first second third b q n
      exact (allFrame idx lo b q n).trans (keep idx held lo off first second third)
  · have prep : NativeBuildDepthRouting.prepare.room := by
      dsimp [NativeBuildDepthRouting.prepare,cmds,value,slot,Cmd.room,Expr.need]
      decide
    exact ⟨native_stable_sort_numeric_tags_with_selected_bank.2,prep,native_group_and_build_numeric_routing_log.2⟩
