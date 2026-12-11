-- Prove2me | solution 1 for DynApproxIdx.Main.native_install_errata_sorted_leaf_task
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:43:12.267294+00:00
-- url     : https://prove2.me/submissions/9d1133af-c9db-4af0-bb2c-814bb7c93994

import Definitions.hex_e0.hex_cd.Def_DynApproxIdx_Main_NativeErrataSortedLeafTask
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame
import Theorems.hex_3f.hex_3b.Thm_DynApproxIdx_Main_native_init_errata_sort_task_header
import Theorems.hex_d5.hex_2a.Thm_DynApproxIdx_Main_native_install_stably_sorted_terminal_at_offset

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataSortedLeafTask DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeErrataLeafTask (saved header)
open DynApproxIdx.Main.NativeSortAndInstallTerminal (Parameters)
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

private theorem small (r : ℕ) (h : r∈saved) : r < 63 := by simp [saved] at h;omega

theorem solution : NativeErrataSortedLeafTask.Spec := by
  constructor
  · intro back σ frame stack top src dst m a prior xs decode s ready
    let R:=m.R
    let g:=m.g
    let n:=xs.length
    obtain ⟨floor,gFew,srcLo,dstLo,srcHi,dstHi,_,_,_⟩:=ready.fit
    obtain ⟨countFit,gFit,frameLo,frameFit⟩:=ready.room
    obtain ⟨stackFit,topFit⟩:=ready.stackFit
    obtain ⟨s59,s61,s63⟩:=ready.stack
    have regs (r : ℕ) (h : r∈saved) : r < 63 ∧ s.mem r < R := by
      refine ⟨small r h,?_⟩
      simp only [saved,List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl | rfl
      · exact s59.symm ▸ stackFit
      · exact s61.symm ▸ topFit
    obtain ⟨u,stored,savedU,u63,ui,uo,heapU⟩:=native_save_and_restore_errata_call_frame.1 R frame 30 saved s
      frameLo (by change frame+30+2 < R;omega) s63 regs
    have dataU : wordsAt u.mem (frame+30) [stack,top] := by simpa [saved,s59,s61] using savedU
    have keepU (j : ℕ) (no : j < frame+30 ∨ frame+32 ≤ j) : u.mem j=s.mem j := heapU j no
    have u51 := (keepU 51 (Or.inl (by omega))).trans ready.source.1
    have u52 := (keepU 52 (Or.inl (by omega))).trans ready.source.2
    have params : wordsAt u.mem (frame+25) (header a) := by
      intro j jb
      change j < 5 at jb
      exact (keepU _ (Or.inl (by omega))).trans (ready.args j jb)
    have arenaWords : wordsAt u.mem (frame+32) [g,dst] := by
      intro j jb
      exact (keepU _ (Or.inr (by omega))).trans (ready.arenas j jb)
    obtain ⟨v,start,v63,v6,first,second,vi,vo,heapV⟩:=native_init_errata_sort_task_header.1 R frame g src dst n a u
      frameLo frameFit floor gFit u63 u51 u52 (by omega) (by omega) (by omega) ready.fieldsFit params arenaWords
    have word13 : v.mem (g+13)=src := by simpa using first 0 (by change 0 < 3;decide)
    have word14 : v.mem (g+14)=dst := first 1 (by change 1 < 3;decide)
    have word15 : v.mem (g+15)=n := first 2 (by change 2 < 3;decide)
    have sortHdr : NativeSortAndInstallTerminal.Table m a n v := by
      intro j jb
      have under : j < (a.header n++[frame]).length := by simp;omega
      have atWord := second j under
      have same : (a.header n++[frame])[j]! = (a.header n)[j]! := by
        simp only [List.getElem!_eq_getElem?_getD,List.getElem?_append_left jb]
      exact atWord.trans same
    have frameV : v.mem (g+24)=frame := by simpa [Parameters.header] using second 6 (by change 6 < 7;decide)
    have state : AtSort g src dst frame n a v := ⟨v63,v6,first,second⟩
    have ⟨valid,refs⟩:=ready.ready v state (fun j lo save sort hdr=>(heapV j lo sort hdr).trans (keepU j save))
    have startFlags : NativeSortCatalog.Ready m src dst n v := ⟨valid,v6,word13,word14,word15⟩
    have ptr:=ready.pointerPreserved
    obtain ⟨aCost,e,out,ab,done,permuted,order,meaning,rows,posts,offset,e63,ei,eo,heapE⟩:=
      native_install_stably_sorted_terminal_at_offset.1 back σ src dst frame m a prior xs decode v
        ready.wordSize ready.stable ready.oracle ready.fit countFit (by omega) (by omega) startFlags refs ready.pFit sortHdr
        frameV ptr.1 ptr.2.2.1 ptr.2.2.2 ready.writable ready.terminalFit ready.preserved ready.key ready.install
    have restoredWords : wordsAt e.mem (frame+30) [stack,top] := by
      intro j jb
      change j < 2 at jb
      have onList : frame+30+j∈([frame+30,frame+31] : List ℕ) := by simp;omega
      obtain ⟨shape,terminal,posts⟩:=ready.keptStack _ onList
      have apart := ready.scratchApart
      change frame+32 ≤ g+13 ∨ g+25 ≤ frame+30 at apart
      exact (heapE _ (by omega) (by omega) shape.1 shape.2.1 shape.2.2.1 shape.2.2.2 terminal posts).trans
        ((heapV _ (by omega) (by omega) (by omega)).trans (dataU j jb))
    have argsFit (r : ℕ) (h : r∈([stack,top] : List ℕ)) : r < R := by simp at h;omega
    obtain ⟨d,final,restored,d63,di,doo,heapD⟩:=restoreControls
      (R:=R) (frame:=frame) (k:=30) (rs:=saved) (xs:=[stack,top]) frameLo (by change frame+30+2 < R;omega)
      e63 rfl (by decide) small argsFit restoredWords
    have stackD : d.mem 59=stack ∧ d.mem 61=top := by simpa [saved] using restored
    have keepD (j : ℕ) (lo : 128 ≤ j) : d.mem j=e.mem j := heapD j (fun hj=>by have := small j hj;omega)
    have wordSize : R=cap σ := ready.wordSize
    rw [wordSize] at stored start final
    have run : BEval (cap σ) (NativeErrataSortedLeafTask.program m.compare) s (2+(20+(aCost+2))) d :=
      .seq stored (.seq start (.seq done final))
    refine ⟨2+(20+(aCost+2)),d,out,by omega,run,⟨stackD.1,stackD.2,d63⟩,order,meaning,?_,?_,
      (keepD _ (by omega)).trans offset,di.trans (ei.trans (vi.trans ui)),doo.trans (eo.trans (vo.trans uo)),?_⟩
    · intro i x hx
      have destLow := ready.destinationLow
      obtain ⟨one,two⟩:=rows i x hx
      exact ⟨(keepD _ (by omega)).trans one,(keepD _ (by omega)).trans two⟩
    · intro i hi
      have countLo : 128 ≤ AnchorTerminalPostings.countCell a.arena (AnchorTerminalPostings.handle a.origin i a.side) := by
        unfold AnchorTerminalPostings.countCell RangeTableArenas.cell;omega
      refine ⟨(keepD _ countLo).trans (posts i hi).1,?_⟩
      intro j jb
      have postLo : 128 ≤ AnchorCartesianRows.axis a.arena (AnchorTerminalPostings.handle a.origin i a.side) j := by
        unfold AnchorCartesianRows.axis RangeTableArenas.cell;omega
      exact (keepD _ postLo).trans ((posts i hi).2 j jb)
    · intro j low ne stackNo sortNo hdrNo shape terminal post
      exact (keepD j low).trans ((heapE j low ne shape.1 shape.2.1 shape.2.2.1 shape.2.2.2 terminal post).trans
        ((heapV j low sortNo hdrNo).trans (keepU j stackNo)))
  · intro cmp room
    have save := native_save_and_restore_errata_call_frame.2.2 30 saved small
    exact ⟨save.1,native_init_errata_sort_task_header.2,native_install_stably_sorted_terminal_at_offset.2 cmp room,save.2⟩
