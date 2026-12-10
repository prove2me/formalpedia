-- Prove2me | solution 1 for DynApproxIdx.Main.native_build_errata_symbol_routing_from_group
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:57:45.939936+00:00
-- url     : https://prove2.me/submissions/497c85bb-2c6f-4755-93a3-59e179af981f

import Definitions.hex_09.hex_e4.Def_DynApproxIdx_Main_NativePackedSymbolRouting
import Theorems.hex_32.hex_fe.Thm_DynApproxIdx_Main_native_store_all_errata_symbol_tags
import Theorems.hex_82.hex_e8.Thm_DynApproxIdx_Main_native_materialize_dense_rank_array
import Theorems.hex_e0.hex_40.Thm_DynApproxIdx_Main_native_build_errata_routing_with_selected_bank

open DynApproxIdx.Main DynApproxIdx.Main.NativePackedSymbolRouting DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeRopePrefix (value slot)
open DynApproxIdx.Main.NativeMergeCatalog (Model Stable outside)
open DynApproxIdx.Main.NativeGroupAndRouteNumericTags (queueWords nodeWords apart)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeLexCatalogOrder (Key)
open DynApproxIdx.Main.NativeErrataSymbolTagStep (tag)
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


private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩
private theorem tagFit (back : Bool) (R depth : ℕ) (key : Key) (pos : 0 < R)
    (wide : ∀ x∈key.slices,∀a∈x.doc.word,a+1 < R) : tag back depth key < R := by
  let rest:=(key.text back).drop depth
  change BatchedErrata.nextKey rest < R
  cases h : rest with
  | nil => exact pos
  | cons a as =>
    have inside : a∈(key.text back).drop depth := by change a∈rest;rw [h];exact List.mem_cons_self ..
    have row : a∈key.text back := List.mem_of_mem_drop inside
    change a∈key.slices.flatMap (NativeCatalogSlice.view back) at row
    obtain ⟨x,mem,aAt⟩:=List.mem_flatMap.mp row
    have seek := List.mem_of_mem_take aAt
    have raw : a∈x.doc.word := by
      cases back
      · exact List.mem_of_mem_drop seek
      · exact List.mem_of_mem_take (List.mem_reverse.mp seek)
    exact wide x mem a raw

private theorem beginSort {R g n : ℕ} (s : NatState) (low : 128 ≤ g) (hi : arenaEnd g n < R)
    (baseReg : s.mem 47=g) (count : s.mem 9=n) (old : layout g n s) :
    ∃ d,BEval R prepare s 3 d ∧ d.mem 6=g ∧ d.mem 17=ranks g n ∧ d.mem 1=n ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,128 ≤ j → d.mem j=s.mem j := by
  let a:=s.put 6 g
  let b:=a.put 17 (ranks g n)
  let d:=b.put 1 n
  have enough : g+36 < R := by unfold arenaEnd nodes queue buckets projection other ranks tags queueWords nodeWords at hi;omega
  have rankFits : ranks g n < R := by unfold arenaEnd nodes queue buckets projection other queueWords nodeWords at hi;omega
  have first : BEval R (.set 6 (reg 47)) s 1 a := putValue (regVal s 47 g (by decide) baseReg (by omega))
  have second : BEval R (.set 17 (value 13)) a 1 b := putValue
    (stored a 13 (ranks g n) (by simp [a,NatState.put]) low (by omega)
      (by simpa [a,NatState.put,Function.update_of_ne (by omega : g+13≠6)] using old.1) rankFits)
  have third : BEval R (.set 1 (reg 9)) b 1 d :=
    putValue (regVal b 9 n (by decide) count (by unfold ranks tags at rankFits;omega))
  refine ⟨d,.seq first (.seq second (.seq third (.skip _))),
    by simp [d,b,a,NatState.put],by simp [d,b,NatState.put],by simp [d,NatState.put],rfl,rfl,?_⟩
  intro j hj
  simp [d,b,a,NatState.put,Function.update_of_ne (by omega : j≠1),Function.update_of_ne (by omega : j≠17),
    Function.update_of_ne (by omega : j≠6)]

private theorem copyLayout {g n : ℕ} {a b : NatState} (old : layout g n a)
    (keep : ∀j,g ≤ j → j < g+36 → b.mem j=a.mem j) : layout g n b := by
  obtain ⟨v13,v14,v15,v25,v30,v31,v32,v33,v34,v35⟩:=old
  exact ⟨(keep (g+13) (by omega) (by omega)).trans v13,
    (keep (g+14) (by omega) (by omega)).trans v14,
    (keep (g+15) (by omega) (by omega)).trans v15,
    (keep (g+25) (by omega) (by omega)).trans v25,
    (keep (g+30) (by omega) (by omega)).trans v30,
    (keep (g+31) (by omega) (by omega)).trans v31,
    (keep (g+32) (by omega) (by omega)).trans v32,
    (keep (g+33) (by omega) (by omega)).trans v33,
    (keep (g+34) (by omega) (by omega)).trans v34,
    (keep (g+35) (by omega) (by omega)).trans v35⟩

private theorem validChange {R g : ℕ} {ts : List ℕ} {s : NatState} {p x : ℕ}
    (valid : (model R g ts).valid s)
    (off : (model R g ts).writable p) : (model R g ts).valid (s.put p x) := by
  obtain ⟨a,b,c⟩:=valid
  obtain ⟨n25,n30,away⟩:=off
  refine ⟨(by simp [NatState.put,Function.update_of_ne (Ne.symm n25)] :
    (s.put p x).mem (g+25)=s.mem (g+25)).trans a,
    (by simp [NatState.put,Function.update_of_ne (Ne.symm n30)] :
    (s.put p x).mem (g+30)=s.mem (g+30)).trans b,?_⟩
  intro j hj
  have other : tags g+j≠p := by unfold outside at away;omega
  exact (by simp [NatState.put,Function.update_of_ne other] : (s.put p x).mem (tags g+j)=s.mem (tags g+j)).trans (c j hj)

private theorem regWrote (R g : ℕ) (ts : List ℕ) (j : ℕ) (jl : j < 128) (lo : 128 ≤ g) :
    (model R g ts).writable j := by
  change j≠g+25 ∧ j≠g+30 ∧ (j < tags g ∨ tags g+ts.length ≤ j)
  unfold tags
  omega

private theorem makeReady {R g n : ℕ} {ts : List ℕ} (s : NatState) (lo : 128 ≤ g) (nn : 0 < n)
    (hi : arenaEnd g n < R) (len : ts.length=n) (tagFit : ∀ a∈ts,a < R)
    (headInfo : layout g n s) (baseReg : s.mem 6=g) (tagData : wordsAt s.mem (tags g) ts)
    (ids : wordsAt s.mem (ranks g n) (List.range n)) :
    NativeSortNumericTags.Input (model R g ts) (ranks g n) (other g n) (tags g) (projection g n) ts (List.range n) s := by
  let m:=model R g ts
  obtain ⟨h13,h14,h15,h25,h30,h31,h32,_,_,_⟩:=headInfo
  have stable : Stable m := by
    intro u p x ok w
    apply validChange ok
    rcases w with rfl | rfl | rfl | off
    · exact regWrote _ _ _ 60 (by decide) lo
    · exact regWrote _ _ _ 61 (by decide) lo
    · change g+12≠g+25 ∧ g+12≠g+30 ∧ outside (tags g) ts.length (g+12)
      unfold outside tags
      omega
    · exact off
  have valid : m.valid s := ⟨h25.trans len.symm,h30,tagData⟩
  have wide : 2*(n+1) < R := by unfold arenaEnd nodes queue buckets projection other ranks tags queueWords nodeWords at hi;omega
  have useful := hi
  unfold arenaEnd nodes queue buckets projection other ranks tags queueWords nodeWords at useful
  have numeric : NativeNumericTagOrder.Input m (tags g) ts.length (fun j=>ts[j]!) := by
    refine ⟨by unfold tags;omega,by change tags g+ts.length < R;unfold tags;omega,⟨lo,by change g+32 < R;omega⟩,by omega,rfl,by change 2 ≤ 2;decide,
      by intro j;rfl,fun u x h=>validChange h (regWrote _ _ _ 22 (by decide) lo),?_,?_⟩
    · intro h
      simp only [Model.kept,model,m] at h
      omega
    · intro u h
      refine ⟨h.2.1,h.1,?_⟩
      intro j jb
      exact ⟨h.2.2 _ jb,by rw [getElem!_pos ts j jb];exact tagFit _ (List.getElem_mem jb)⟩
  have area (j : ℕ) (jl : 128 ≤ j) (n25 : j≠g+25) (n30 : j≠g+30) (off : outside (tags g) ts.length j) :
      m.held j ∧ m.writable j := ⟨jl,n25,n30,off⟩
  have fit : NativeCatalogSortPass.Fit m (ranks g n) (other g n) (List.range n).length := by
    have lowM : 128 ≤ m.g := lo
    have highM : m.g+18 < m.R := by change g+18 < R;omega
    refine ⟨lowM,highM,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,regWrote _ _ _ 62 (by decide) lo,regWrote _ _ _ 63 (by decide) lo⟩
    · unfold ranks tags;omega
    · unfold other ranks tags;omega
    · simp [ranks,tags];change g+36+n+n < R;omega
    · simp [other,ranks,tags];change g+36+n+n+n < R;omega
    · simp [other]
    · simp [ranks,tags];right;change g+18 ≤ g+36+n;omega
    · simp [other,ranks,tags];right;change g+18 ≤ g+36+n+n;omega
    · intro j low high
      apply area j
      all_goals (try simp only [ranks,tags,outside,List.length_range] at *);omega
    · intro j low high
      apply area j
      all_goals (try simp only [other,ranks,tags,outside,List.length_range] at *);omega
    · intro j h
      change g+12 ≤ j ∧ j < g+18 at h
      apply area j
      all_goals (try simp only [tags,outside]);omega
  refine ⟨numeric,stable,fit,by simpa only [model,List.length_range] using wide,by change g+34 < R;omega,
    ⟨valid,baseReg,h13,h14,by simpa only [model,List.length_range] using h15⟩,ids,?_,h31,by simpa only [model,List.length_range] using h32,?_,?_,?_,?_,?_,?_⟩
  · intro j mem
    rw [len]
    exact List.mem_range.mp mem
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> simp only [model,List.length_range,outside,other,ranks,tags] <;> omega
  · unfold projection other ranks tags;omega
  · simp [projection,other,ranks,tags];change g+36+n+n+n+n < R;omega
  · rw [List.length_range,len];simp only [tags,projection,other,ranks];omega
  · simp only [List.length_range,projection,other,ranks,tags];omega
  · simp only [List.length_range,projection,other,ranks,tags];omega

theorem solution : NativePackedSymbolRouting.Spec := by
  constructor
  · intro back σ g q ordered table tmp depth height parts ks s ready n ts m
    let R:=cap σ
    have lo:=ready.gLow
    have hi:=ready.fits
    have sep:=ready.separate
    have group:=ready.group
    have tLo:=group.tmpLo
    have len : ts.length=n := by simp [ts,NativeErrataSymbolTags.values,n]
    have right : arenaEnd g n < R := hi
    have allHi := right
    unfold arenaEnd nodes queue buckets projection other ranks tags queueWords nodeWords at allHi
    obtain ⟨a,u,ab,scan,tagMem,_,ip,ot,preserve⟩:=native_store_all_errata_symbol_tags.1 back R q ordered table tmp (tags g)
      depth height parts ks s group
    have keepHeader (j : ℕ) (jl : g ≤ j) (jh : j < g+36) : u.mem j=s.mem j := by
      apply preserve j _ _ (Or.inl (by unfold tags;omega))
      · simp [NativeErrataSymbolTags.scratch,NativeErrataSymbolTagStep.scratch,NativeErrataSymbolTag.scratch,
          NativeCatalogSliceWindow.scratch,NativeCatalogSliceHead.scratch]
        omega
      · unfold arenaEnd nodes queue buckets projection other ranks tags queueWords nodeWords at sep
        omega
    have headerU := copyLayout ready.header keepHeader
    have u47 : u.mem 47=g :=
      (preserve 47 (by decide) (Or.inl (by omega)) (Or.inl (by unfold tags;omega))).trans ready.register
    have u9 : u.mem 9=n :=
      (preserve 9 (by decide) (Or.inl (by omega)) (Or.inl (by unfold tags;omega))).trans group.sizeReg
    obtain ⟨v,start,gV,rankV,nV,vi,vo,frame⟩:=beginSort u lo right u47 u9 headerU
    have arLo : 128 ≤ ranks g n := by unfold ranks tags;omega
    have arHi : ranks g n+n < R := by unfold ranks tags;omega
    obtain ⟨b,w,bb,dense,ids,_,wi,wo,hold⟩:=native_materialize_dense_rank_array.1 R (ranks g n) n v arLo arHi rankV nV
    have carry (j : ℕ) (jl : 128 ≤ j) (off : j < ranks g n ∨ ranks g n+n ≤ j) : w.mem j=u.mem j :=
      (hold j (by omega) off).trans (frame j jl)
    have headerW := copyLayout headerU (fun j jl jh=>carry j (by omega) (Or.inl (by unfold ranks tags;omega)))
    have gw : w.mem 6=g :=
      (hold 6 (by decide) (Or.inl (by omega))).trans gV
    have tagsW : wordsAt w.mem (tags g) ts := by
      intro j p
      have jn : j < n := p.trans_le (le_of_eq len)
      exact (carry _ (by unfold tags;omega) (Or.inl (by unfold ranks;omega))).trans (tagMem j p)
    have valuesFit (v : ℕ) (mem : v∈ts) : v < R := by
      obtain ⟨key,keyMem,eq⟩:=List.mem_map.mp mem
      obtain ⟨j,jBound,jEq⟩:=List.getElem_of_mem keyMem
      have jb : ks[j]?=some key := by rw [List.getElem?_eq_getElem jBound,jEq]
      obtain ⟨id,_,_,_,_,onRow⟩:=group.rows j key jb
      rw [←eq]
      exact tagFit back R depth key (by omega) (fun x mem=>(onRow.documents x mem).2.2)
    have sortReady:=makeReady w lo ready.nonempty right len valuesFit headerW gw tagsW ids
    have routingReady : NativeBuildDepthRouting.Input σ m (ranks g n) (other g n) (tags g) (projection g n)
        (buckets g n) (queue g n) (nodes g n) ts (List.range n) w := by
      obtain ⟨_,_,_,_,_,_,_,hb,hq,hn⟩:=headerW
      refine {
        numeric := ⟨sortReady,hb,?_,?_,?_,?_,?_,?_⟩
        capEq := rfl
        room := ?_
        queueWord := hq
        nodeWord := hn
        held := ?_
        queueLow := ?_
        queueFit := ?_
        nodeLow := ?_
        nodeFit := ?_
        bucketQueue := ?_
        bucketNode := ?_
        nodeQueue := ?_
        sourceQueue := ?_
        otherQueue := ?_
        sourceNode := ?_
        otherNode := ?_
      }
      all_goals (try simp only [m,model,List.length_range])
      · unfold outside projection other ranks tags
        omega
      · unfold buckets projection other ranks tags;omega
      · unfold buckets projection other ranks tags;omega
      · unfold buckets projection;omega
      · unfold buckets projection other;omega
      · unfold buckets projection;omega
      · omega
      · intro j h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        unfold outside projection other ranks tags
        omega
      · unfold queue buckets projection other ranks tags;omega
      · unfold queue buckets projection other ranks tags queueWords;omega
      · unfold nodes queue buckets projection other ranks tags queueWords;omega
      · unfold nodes queue buckets projection other ranks tags queueWords nodeWords;omega
      · unfold apart queue;omega
      · unfold apart nodes queue;omega
      · unfold apart nodes;omega
      · unfold apart queue buckets projection other;omega
      · unfold apart queue buckets projection;omega
      · unfold apart nodes queue buckets projection other;omega
      · unfold apart nodes queue buckets projection;omega
    have headerProj : outside (projection g n) (List.range n).length (m.g+13) := by
      simp only [m,model,List.length_range,outside,projection,other,ranks,tags]
      omega
    have headerBuckets : outside (buckets g n) (3*(List.range n).length) (m.g+13) := by
      simp only [m,model,List.length_range,outside,buckets,projection,other,ranks,tags]
      omega
    have headerQueue : outside (queue g n) (queueWords (List.range n).length) (m.g+13) := by
      simp only [m,model,List.length_range,outside,queue,buckets,projection,other,ranks,tags]
      omega
    have headerNodes : outside (nodes g n) (nodeWords (List.range n).length) (m.g+13) := by
      simp only [m,model,List.length_range,outside,nodes,queue,buckets,projection,other,ranks,tags,queueWords]
      omega
    obtain ⟨c,base,d,order,cb,route,bank,onHeader,perm,refOrder,good,tagsEq,records,routing,di,doo,final⟩:=
      native_build_errata_routing_with_selected_bank.1 σ m (ranks g n) (other g n) (tags g) (projection g n)
        (buckets g n) (queue g n) (nodes g n) ts (List.range n) w routingReady headerProj headerBuckets headerQueue headerNodes
    refine ⟨a+(3+(b+c)),base,d,order,?_,.seq scan (.seq start (.seq dense route)),
      bank,onHeader,perm,refOrder,good,tagsEq,records,routing,di.trans (wi.trans (vi.trans ip)),
      doo.trans (wo.trans (vo.trans ot)),?_⟩
    · simp only [List.length_range] at cb
      change a ≤ (15*parts+4*height+22)*n+2 at ab
      rw [show (15*parts+4*height+30)*n=(15*parts+4*height+22)*n+8*n by rw [←Nat.add_mul]]
      omega
    · intro p low off tm
      have outs (base k : ℕ) (lo : g ≤ base) (finish : base+k ≤ arenaEnd g n) : outside base k p := by
        unfold outside
        omega
      have guard : ¬NativeCatalogSortPass.control m p := by
        intro h
        change g+12 ≤ p ∧ p < g+18 at h
        unfold arenaEnd nodes queue buckets projection other ranks tags queueWords nodeWords at off
        omega
      have tagOut : outside (tags g) n p := by
        apply outs
        all_goals (try simp only [arenaEnd,nodes,queue,buckets,projection,other,ranks,tags,queueWords,nodeWords]);omega
      have rankOut : outside (ranks g n) n p := by
        apply outs
        all_goals (try simp only [arenaEnd,nodes,queue,buckets,projection,other,ranks,tags,queueWords,nodeWords]);omega
      have finish := final p low low guard
      simp only [List.length_range] at finish
      have mem : d.mem p=w.mem p := by
        apply finish rankOut
        all_goals apply outs <;> (try simp only [arenaEnd,nodes,queue,buckets,projection,other,ranks,tags,queueWords,nodeWords]) <;> omega
      have safe : p∉NativeErrataSymbolTags.scratch := by
        simp [NativeErrataSymbolTags.scratch,NativeErrataSymbolTagStep.scratch,NativeErrataSymbolTag.scratch,
          NativeCatalogSliceWindow.scratch,NativeCatalogSliceHead.scratch]
        omega
      exact mem.trans ((carry p low rankOut).trans (preserve p safe tm tagOut))
  · intro back
    have prep : prepare.room := by dsimp [prepare,cmds,value,slot,Cmd.room,Expr.need];decide
    exact ⟨native_store_all_errata_symbol_tags.2 back,prep,native_materialize_dense_rank_array.2,
      native_build_errata_routing_with_selected_bank.2⟩
