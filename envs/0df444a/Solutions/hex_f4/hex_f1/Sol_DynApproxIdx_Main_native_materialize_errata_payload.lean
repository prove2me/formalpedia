-- Prove2me | solution 1 for DynApproxIdx.Main.native_materialize_errata_payload
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:43:01.228954+00:00
-- url     : https://prove2.me/submissions/79bdd400-bb37-49fa-86e3-79944c829074

import Definitions.hex_80.hex_58.Def_DynApproxIdx_Main_NativeErrataPayload
import Theorems.hex_2d.hex_1f.Thm_DynApproxIdx_Main_native_write_catalog_slice_window_task
import Theorems.hex_84.hex_2e.Thm_DynApproxIdx_Main_native_append_catalog_slice_windows
import Theorems.hex_7e.hex_2a.Thm_DynApproxIdx_Main_native_errata_slice_copies_exact

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataPayload DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeCatalogSliceBatch (Task fields taskData capacity Live)
open DynApproxIdx.Main.NativeCatalogSliceWindow (data)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem rowLength (t : Task) : (fields t).length=4 := rfl
private theorem dataLength (xs : List NativeCatalogSlice.Slice) : (data xs).length=6*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [data,NativeCatalogSlice.words] at ih ⊢
    omega

private theorem carryTask {back R table slot r depth x s u} {a : ℕ}
    (model : NativeCatalogSliceTask.Input back R table slot r depth x s)
    (low : 128 ≤ a) (sep : x.descriptor+3 ≤ a ∨ a+4 ≤ x.descriptor)
    (frame : NativeCatalogSliceTask.Frame a s u) :
    NativeCatalogSliceTask.Input back R table slot r depth x u := by
  have fit:=model.regFit
  obtain ⟨tab,desc,deep⟩:=model.regs
  refine ⟨model.tableLo,model.tableHi,model.descriptorLo,model.descriptorHi,model.apart,fit,model.endFit,
    ⟨(frame 8 (Or.inl (by omega))).trans tab,(frame r (Or.inl (by omega))).trans desc,
      (frame 34 (Or.inl (by omega))).trans deep⟩,?_,model.values⟩
  intro j hj
  change j < 3 at hj
  exact (frame _ (by omega)).trans (model.stored j hj)

private theorem addWords {a : ℕ} {u v : List ℕ} {m : ℕ→ℕ}
    (first : wordsAt m a u) (last : wordsAt m (a+u.length) v) : wordsAt m a (u++v) := by
  intro j hb
  by_cases h : j < u.length
  · have eq : (u++v)[j]! = u[j]! := by rw [getElem!_pos (u++v) j hb,getElem!_pos u j h,List.getElem_append_left h]
    rw [eq]
    exact first j h
  · have beyond : u.length ≤ j := by omega
    have tail : j-u.length < v.length := by simp at hb;omega
    have read := last (j-u.length) tail
    rw [show a+u.length+(j-u.length)=a+j by omega] at read
    have eq : (u++v)[j]! = v[j-u.length]! := by
      rw [getElem!_pos (u++v) j hb,getElem!_pos v (j-u.length) tail,List.getElem_append_right beyond]
    exact read.trans eq.symm

private theorem generate {back R table depth ref key} (ps : List Piece) (i : ℕ) (s : NatState)
    (lo : 128 ≤ table)
    (room : ∀p∈ps,∀ j,i ≤ j → j < i+ps.length →
      NativeCatalogSliceTask.Input back R table j p.reg depth (p.key ref key) s)
    (sep : ∀p∈ps,(p.key ref key).descriptor+3 ≤ table+4*i ∨ table+4*(i+ps.length) ≤ (p.key ref key).descriptor) :
    ∃ d,BEval R (emit i ps) s (4*ps.length) d ∧
      wordsAt d.mem (table+4*i) (taskData (tasks back ref key depth ps)) ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,j < table+4*i ∨ table+4*(i+ps.length) ≤ j → d.mem j=s.mem j := by
  induction ps generalizing i s with
  | nil => exact ⟨s,.skip _,by simp [wordsAt,taskData,tasks],rfl,rfl,fun _ _=>rfl⟩
  | cons p ps ih =>
    let t:=p.task back ref key depth
    have initial:=room p (List.mem_cons_self ..) i (by omega) (by simp)
    obtain ⟨u,first,top,ip,ot,preserve⟩:=native_write_catalog_slice_window_task.1
      back R table i p.reg depth (p.key ref key) p.lo p.hi s initial
    have work (q : Piece) (h : q∈ps) (j : ℕ) (a : i+1 ≤ j) (b : j < i+1+ps.length) :
        NativeCatalogSliceTask.Input back R table j q.reg depth (q.key ref key) u := by
      have mem : q∈p::ps := List.mem_cons_of_mem _ h
      have st:=room q mem j (by omega) (by simp;omega)
      have away:=sep q mem
      simp only [List.length_cons] at away
      exact carryTask st (by omega) (by omega) preserve
    have restSep (q : Piece) (h : q∈ps) :
        (q.key ref key).descriptor+3 ≤ table+4*(i+1) ∨ table+4*(i+1+ps.length) ≤ (q.key ref key).descriptor := by
      have out:=sep q (List.mem_cons_of_mem _ h)
      simp only [List.length_cons] at out
      omega
    obtain ⟨d,more,rest,di,doo,frame⟩:=ih (i+1) u work restSep
    have whole : BEval R (emit i (p::ps)) s (4+4*ps.length) d := .seq first more
    refine ⟨d,by simpa [Nat.mul_add,Nat.add_comm] using whole,?_,di.trans ip,doo.trans ot,?_⟩
    · change wordsAt d.mem (table+4*i) (fields t++taskData (tasks back ref key depth ps))
      apply addWords
      · intro j hj
        have h : j < 4 := hj
        exact (frame _ (Or.inl (by omega))).trans (top j hj)
      · rw [rowLength,show table+4*i+4=table+4*(i+1) by omega]
        exact rest
    · intro j h
      simp only [List.length_cons] at h
      exact (frame j (by omega)).trans (preserve j (by omega))

private theorem emitRoom (ps : List Piece) (i : ℕ) : (emit i ps).room := by
  induction ps generalizing i with
  | nil => trivial
  | cons p ps ih => exact ⟨native_write_catalog_slice_window_task.2 i p.reg p.lo p.hi,ih _⟩

private theorem physical : NativeErrataPayload.Spec := by
  constructor
  · intro back R table dst depth ref key ps s ready ts out
    have lo:=ready.tableLo
    have hi:=ready.tableHi
    have destLo:=ready.dstLo
    have side (p : Piece) (mem : p∈ps) :
        (p.key ref key).descriptor+3 ≤ table+4*0 ∨ table+4*(0+ps.length) ≤ (p.key ref key).descriptor := by
      by_cases first : (p.key ref key).descriptor+3 ≤ table
      · exact Or.inl (by omega)
      · right
        have off (i : ℕ) (ib : i < ps.length) : table+4*(i+1) ≤ (p.key ref key).descriptor := by
          induction i with
          | zero =>
            have pair:=(ready.readKey p mem 0 ib).apart
            omega
          | succ i ih =>
            have low:=ih (by omega)
            have pair:=(ready.readKey p mem (i+1) ib).apart
            omega
        have nn : 0 < ps.length := List.length_pos_of_mem mem
        have last:=off (ps.length-1) (by omega)
        omega
    obtain ⟨a,installed,tableA,ai,ao,keepA⟩:=generate (back:=back) (R:=R) (depth:=depth) (ref:=ref) (key:=key)
      ps 0 s lo (fun p mem j _ h=>ready.readKey p mem j (by simpa using h)) side
    let u:=a.put 9 ps.length
    have loaded : BEval R (.set 9 (Expr.lit ps.length)) a 1 u := .set (by change ps.length < R;omega)
    have tableU : wordsAt u.mem table (taskData ts) := by
      intro j hj
      exact (by simp [u,NatState.put,Function.update_of_ne (by omega : table+j≠9)] :
        u.mem (table+j)=a.mem (table+j)).trans (by simpa using tableA j hj)
    have keepU (j : ℕ) (ne : j≠9) (scope : j < table ∨ table+4*ps.length ≤ j) : u.mem j=s.mem j := by
      simpa [u,NatState.put,Function.update_of_ne ne] using keepA j (by simpa using scope)
    have next : NativeCatalogSliceBatch.Input back R table dst ts u := by
      refine ⟨lo,by simpa [ts,tasks] using hi,destLo,ready.dstHi,?_,tableU,?_,?_⟩
      · simpa [ts,tasks] using ready.tableApart
      · intro t h
        obtain ⟨live,apart⟩:=ready.sources t h
        have srcLo:=live.srcLo
        refine ⟨srcLo,live.srcHi,live.ends,live.extentFit,live.apart,?_,live.slices⟩
        intro j hj
        have p : j < 6*t.slices.length := by simpa only [dataLength] using hj
        exact (keepU _ (by omega) (by omega)).trans (live.rows j hj)
      · exact ⟨(keepU 8 (by decide) (Or.inl (by omega))).trans ready.tableReg,
          by simp [ts,tasks,u,NatState.put],(keepU 10 (by decide) (Or.inl (by omega))).trans ready.dstReg⟩
    obtain ⟨j,d,jb,run,rows,count,di,doo,frame⟩:=native_append_catalog_slice_windows.1 back R table dst ts u next
    have len : ts.length=ps.length := by simp [ts,tasks]
    rw [len] at jb
    exact ⟨4*ps.length+(1+j),d,by omega,.seq installed (.seq loaded run),rows,count,di.trans ai,doo.trans ao,
      fun k ne no tableScope dstScope=>(frame k no dstScope).trans (keepU k ne tableScope)⟩
  · intro back ps
    have count : (Cmd.set 9 (Expr.lit ps.length)).room := by dsimp [Cmd.room,Expr.need];decide
    exact ⟨emitRoom ps 0,count,native_append_catalog_slice_windows.2 back⟩

open DynApproxIdx.Main.NativeCatalogSlice (Slice)
open DynApproxIdx.Main.NativeCatalogSliceWindow (window extent spell)
open DynApproxIdx.Main.NativeAnchorKeyCompare (endpoint oriented)

private theorem spellLength (back : Bool) (xs : List Slice) (good : NativeErrataSliceCopies.valid back xs) :
    (spell back xs).length=extent xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := good x (List.mem_cons_self ..)
    have width : (NativeCatalogSlice.view back x).length=x.size := by
      cases back <;> simp only [NativeCatalogSlice.view,oriented,endpoint,if_true,if_false,Bool.false_eq_true,List.length_take,
        List.length_reverse,List.length_drop] at * <;> omega
    change (NativeCatalogSlice.view back x++spell back xs).length=x.size+extent xs
    rw [List.length_append,width,ih (fun y mem=>good y (List.mem_cons_of_mem _ mem))]

private theorem emptyWindow (back : Bool) (xs : List Slice) (l r : ℕ) (ord : r ≤ l) :
    window back xs l r=[] := by
  induction xs generalizing l r with
  | nil => rfl
  | cons x xs ih =>
    rw [window,if_neg (by omega)]
    exact ih _ _ (by omega)

private theorem insertion (back : Bool) (ref key : NativeLexCatalogOrder.Key) (d : ℕ) :
    material back ref key d .insertion =
      window back key.slices 0 d ++ window back ref.slices d (d+1) ++ window back key.slices d (key.text back).length := by
  unfold material
  simp [tasks,pieces,Piece.task,Piece.key,NativeCatalogSliceTask.task,NativeCatalogSliceTask.Cut.index,
    NativeCatalogSliceBatch.result,List.append_assoc]

private theorem deletion (back : Bool) (ref key : NativeLexCatalogOrder.Key) (d : ℕ) :
    material back ref key d .deletion =
      window back key.slices 0 d ++ window back key.slices (d+1) (key.text back).length := by
  unfold material
  simp [tasks,pieces,Piece.task,Piece.key,NativeCatalogSliceTask.task,NativeCatalogSliceTask.Cut.index,
    NativeCatalogSliceBatch.result]

private theorem substitution (back : Bool) (ref key : NativeLexCatalogOrder.Key) (d : ℕ) :
    material back ref key d .substitution =
      window back key.slices 0 d ++ window back ref.slices d (d+1) ++ window back key.slices (d+1) (key.text back).length := by
  unfold material
  simp [tasks,pieces,Piece.task,Piece.key,NativeCatalogSliceTask.task,NativeCatalogSliceTask.Cut.index,
    NativeCatalogSliceBatch.result,List.append_assoc]

private theorem semantic : NativeErrataPayload.Semantic := by
  intro back ref key href hkey d out
  have refLen : extent ref.slices=(ref.text back).length := (spellLength back ref.slices href).symm
  have keyLen : extent key.slices=(key.text back).length := (spellLength back key.slices hkey).symm
  have agree : out=NativeErrataSliceCopies.copies back ref.slices key.slices d (extent ref.slices) (extent key.slices) := by
    dsimp only [out]
    rw [refLen,keyLen,forms,NativeErrataSliceCopies.copies]
    split <;> rename_i live
    · by_cases inside : d < (key.text back).length
      · rw [if_pos inside,if_pos inside]
        simp only [List.map_cons,List.map_nil,insertion,deletion,substitution]
      · rw [if_neg inside,if_neg inside]
        simp only [List.map_cons,List.map_nil,insertion]
        rw [emptyWindow back key.slices d (key.text back).length (by omega),List.append_nil]
    · rfl
  rw [agree]
  exact native_errata_slice_copies_exact back ref.slices key.slices href hkey

theorem solution : NativeErrataPayload.Semantic ∧ NativeErrataPayload.Spec := by
  exact ⟨semantic,physical⟩
