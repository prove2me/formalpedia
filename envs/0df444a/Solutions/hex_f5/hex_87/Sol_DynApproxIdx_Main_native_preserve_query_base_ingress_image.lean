-- Prove2me | solution 1 for DynApproxIdx.Main.native_preserve_query_base_ingress_image
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T00:54:08.314755+00:00
-- url     : https://prove2.me/submissions/cc2f5874-e041-4672-b941-761020fb6a37

import Definitions.hex_b6.hex_97.Def_DynApproxIdx_Main_NativeQueryBaseImage
import Theorems.hex_48.hex_89.Thm_DynApproxIdx_Main_native_read_and_intern_query_letters
import Theorems.hex_b2.hex_0c.Thm_DynApproxIdx_Main_native_interned_query_letters_model
import Theorems.hex_e5.hex_c3.Thm_DynApproxIdx_Main_native_parse_replacement_tree
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame
import Theorems.hex_8c.hex_50.Thm_DynApproxIdx_Main_native_preserve_signature_heap_frame

open DynApproxIdx.Main DynApproxIdx.Main.NativeBuildQueryBase DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeReplacementTree (namedRows build entry wordsPerRow ticksPerRow Row readyAt bitPlane)
open DynApproxIdx.Main.NativeQueryLetterDescriptors (items)
open DynApproxIdx.Main.NumericParsePass (pack Item)
open DynApproxIdx.Main.OrderedNameTable (Table count Key)
open DynApproxIdx.Main.SignatureArena (optionPlaced encode)
open DynApproxIdx.Main.SignatureProvenance (roots)
set_option maxHeartbeats 1500000

private theorem namedIDs (t : Table) (xs : List Item) :
    (namedRows t xs).map Prod.snd=(pack t xs).1 := by
  induction xs generalizing t with
  | nil=>rfl
  | cons x xs ih=>simp only [namedRows,pack,List.map_cons,ih]

private theorem namedTags (t : Table) (xs : List Item) : (namedRows t xs).map Prod.fst=xs := by
  induction xs generalizing t with
  | nil=>rfl
  | cons x xs ih=>simp only [namedRows,List.map_cons,ih]

private theorem rootFloor {R B top p : ℕ} {m : ℕ→ℕ} (x : SignatureArena.Bin)
    (placed : SignatureArena.placed B R top m p x) : ∀j∈roots m p x,128 ≤ j := by
  induction x generalizing p with
  | tip k id =>
    intro j h
    change j∈({p} : Finset ℕ) at h
    exact (Finset.mem_singleton.mp h).symm ▸ placed.1
  | fork deg a b ha hb =>
    intro j h
    change j∈insert p (roots m (m (p+5)) a ∪ roots m (m (p+6)) b) at h
    rcases Finset.mem_insert.mp h with rfl|sub
    · exact placed.1
    · rcases Finset.mem_union.mp sub with aa|bb
      · exact ha placed.2.2.2.1 j aa
      · exact hb placed.2.2.2.2 j bb

private theorem replacementFrame (j : ℕ) (high : 128 ≤ j ∨ j=63) : j∉NativeReplacementTree.regs := by
  simp [NativeReplacementTree.regs,SignatureArena.spliceRegisters,SignatureArena.splitRegisters,SignatureArena.joinWorkRegs]
  omega

private theorem nameBounds {L : List ParseSymbol} {ids : List ℕ} {symbols : List ParseSymbol}
    (spelled : NumericParsePass.spells L ids symbols) : ∀id∈ids,id<L.length := by
  induction spelled with
  | nil => simp
  | cons h hs ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hI
    · exact (List.getElem?_eq_some_iff.mp h).choose
    · exact ih i hI

private theorem namedLength (w : ℕ→ℕ) (t : Table) (xs : List Item) :
    (NativeNumericBatch.named w t xs).length=6*xs.length := by
  have filledLen (x : Item) (id : ℕ) : (NativeNumericBatch.filled w x id).length=6 := by
    cases x with
    | keep id => rfl
    | make key => cases key <;> rfl
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    simp [NativeNumericBatch.named,filledLen,ih,Nat.mul_succ,Nat.add_comm]

private theorem buildImage : NativeQueryBaseImage.Build := by
  constructor
  · intro R B top a q frame bits dict t L P s ready
    obtain ⟨floor,reserve,regions,afterRows,fit⟩:=ready.region
    obtain ⟨bitReserve,bitEnd,bitsAfter⟩:=ready.bitLayout
    obtain ⟨bLow,bFit,countFit⟩:=ready.sizes
    obtain ⟨topAt,frameAt,dictAt,endAt⟩:=ready.arguments
    let rs:=tokenRows t P
    have rSize : rs.length=P.length := by
      have h := congrArg List.length (namedTags t (items P))
      simpa only [rs,tokenRows,List.length_map,items] using h
    have frameLow : 128 ≤ frame := by omega
    obtain ⟨u,save,stored,u63,ui,uo,heapU⟩:=native_save_and_restore_errata_call_frame.1 R frame 2 [50] s
      frameLow (by change frame+3 < R;omega) frameAt (by
        intro j h
        simp at h
        subst j
        exact ⟨by decide,dictAt.symm ▸ ready.dictionaryFit⟩)
    have saveAt : u.mem (frame+2)=dict := by simpa only [List.map_cons,List.map_nil,dictAt,Nat.add_zero,List.getElem!_eq_getElem?_getD,List.getElem?_cons_zero,Option.getD_some] using stored 0 (by change 0<1;decide)
    have frameData : wordsAt u.mem frame [q,bits] := by
      intro j jb
      have j2 : j < 2 := jb
      rw [heapU _ (.inl (by omega))]
      exact ready.frameAt j jb
    have rbFit : ∀j∈[q,bits],j < R := by intro j h;simp at h;omega
    obtain ⟨v,bind,args,v63,vi,vo,heapV⟩:=native_save_and_restore_errata_call_frame.2.1 R frame 0 [58,46] [q,bits] u
      frameLow (by change frame+2 < R;omega) u63 rfl (by decide) (by intro j h;simp at h;omega) rbFit (by simpa using frameData)
    have endV : v.mem 59=q+6*P.length := (heapV _ (by decide)).trans ((heapU _ (.inl (by omega))).trans endAt)
    let w:=v.put 57 (q+6*P.length)
    have last : BEval R (.set 57 (reg 59)) v 1 w := by
      change BEval R _ v 1 (v.put 57 (q+6*P.length))
      rw [←endV]
      exact .set ⟨Or.inl (by decide),endV.symm ▸ (by omega)⟩
    have stores : BEval R prepare s 4 w := .seq save (.seq bind last)
    have keepW (j : ℕ) (h : j≠57) : w.mem j=v.mem j := by simp [w,NatState.put,Function.update_of_ne h]
    have unchanged (j : ℕ) (lo : 128 ≤ j) (no : j≠frame+2) : w.mem j=s.mem j := by
      exact (keepW _ (by omega)).trans ((heapV _ (by simp;omega)).trans (heapU _ (by simp;omega)))
    have saved : w.mem (frame+2)=dict :=
      (keepW _ (by omega)).trans ((heapV _ (by simp;omega)).trans saveAt)
    have boundID (r : Row) (inc : r∈rs) : r.2 < count t+P.length := by
      obtain ⟨L',_,model,spell,size⟩:=native_interned_query_letters_model t L P ready.model
      have hit : r.2∈(pack t (items P)).1 := by
        rw [←namedIDs]
        exact List.mem_map.mpr ⟨r,inc,rfl⟩
      have one := nameBounds spell _ hit
      have oldSize := ready.model.2.2.1
      omega
    have isLetter (r : Row) (inc : r∈rs) : ∃x,r.1=Item.make (.letter x) := by
      have h : r.1∈items P := by rw [←namedTags t (items P)];exact List.mem_map.mpr ⟨r,inc,rfl⟩
      obtain ⟨x,_,eq⟩:=List.mem_map.mp h
      exact ⟨x,eq.symm⟩
    have info (r : Row) (inRs : r∈rs) : readyAt R B bits unitWidth runSide r := by
      obtain ⟨raw,tag⟩:=isLetter r inRs
      have idx := boundID r inRs
      refine ⟨?_,by omega,by omega⟩
      simp only [entry,runSide,Bool.false_eq_true,if_false,NativeReplacementTree.arity,NativeReplacementTree.unitWidth,tag]
      change 1 < B ∧ 1 < B ∧ 1 < B
      omega
    have bitData : bitPlane bits runSide w.mem rs := by
      intro r inc
      have idx := boundID r inc
      have away : bits+r.2≠frame+2 := by omega
      rw [unchanged _ (by omega) away]
      exact ready.zeroBits _ idx
    have namedData : wordsAt w.mem q (NativeReplacementTree.buffer unitWidth rs) := by
      change wordsAt w.mem q (NativeReplacementTree.buffer unitWidth (namedRows t (items P)))
      rw [native_parse_replacement_tree.1.2.2]
      intro j h
      have exactSize : (NativeNumericBatch.named unitWidth t (items P)).length=6*P.length := by
        rw [namedLength]
        simp [items]
      rw [unchanged _ (by omega) (by omega)]
      exact ready.letters j h
    have w6 : w.mem 6=top :=
      (keepW _ (by decide)).trans ((heapV _ (by decide)).trans ((heapU _ (.inl (by omega))).trans topAt))
    obtain ⟨cost,words,d,cb,wb,assemble,di,doo,allocated,_,image,sound,spell,reach,heapD⟩:=
      native_parse_replacement_tree.1.1 R B top q bits unitWidth runSide rs w
        floor bFit (by rw [rSize];omega) (by rw [rSize];exact bitReserve) (by rw [rSize];omega)
        (by omega) (by rw [rSize];omega) info bitData namedData w6
        ((keepW _ (by decide)).trans (args 1 46 bits rfl rfl))
        (by rw [rSize];simp [w,NatState.put])
        ((keepW _ (by decide)).trans (args 0 58 q rfl rfl))
    have extent : words ≤ wordsPerRow P.length*P.length := by simpa only [rSize] using wb
    have finalFrame : d.mem 63=frame := (heapD _ (replacementFrame _ (.inr rfl)) (.inl (by omega))).trans
      ((keepW _ (by decide)).trans v63)
    have ptrDict : d.mem (frame+2)=dict :=
      (heapD _ (replacementFrame _ (.inl (by omega))) (.inr (by omega))).trans saved
    have keepHeap (j : ℕ) (lo : 128 ≤ j) (no : j≠frame+2) (safe : j < top ∨ top+words ≤ j) : d.mem j=s.mem j :=
      (heapD _ (replacementFrame _ (.inl lo)) safe).trans (unchanged _ lo no)
    have dictImage : optionPlaced B R (top+words) d (frame+2) (pack t (items P)).2 := by
      cases eq : (pack t (items P)).2 with
      | none =>
        have same := ready.dictionary
        rw [eq] at same
        exact ptrDict.trans (dictAt.symm.trans same)
      | some x =>
        have same := ready.dictionary
        rw [eq] at same
        change SignatureArena.placed B R top s.mem (s.mem 50) (encode x) at same
        rw [dictAt] at same
        obtain ⟨physical,_⟩:=native_preserve_signature_heap_frame B R top 128 B (top+words) dict s d (encode x) same
          le_rfl (by omega) (rootFloor _ same) (fun j lo hi=>keepHeap j lo (by omega) (.inl hi))
        change SignatureArena.placed B R (top+words) d.mem (d.mem (frame+2)) (encode x)
        rwa [ptrDict]
    obtain ⟨L',pre,model,spelling,lengthBound⟩:=native_interned_query_letters_model t L P ready.model
    have spellTree : NumericParsePass.spells L' ((MeasuredSequence.flatten (tree t P)).map Prod.snd) (P.map ParseSymbol.letter) := by
      change NumericParsePass.spells L' ((MeasuredSequence.flatten (build unitWidth runSide rs)).map Prod.snd) _
      rw [spell,List.map_map]
      change NumericParsePass.spells L' (rs.map Prod.snd) _
      exact (namedIDs t (items P)).symm ▸ spelling
    have raw : wordsAt d.mem a P := by
      intro j hi
      rw [keepHeap _ (by omega) (by omega) (.inr (by omega))]
      exact ready.raw j hi
    have adjusted : cost ≤ ticksPerRow P.length*P.length+2 := by simpa only [rSize] using cb
    have reg1 : d.mem 1=s.mem 1 := by
      exact (heapD _ (by decide) (.inl (by omega))).trans ((keepW _ (by decide)).trans
        ((heapV _ (by decide)).trans (heapU _ (.inl (by omega)))))
    exact ⟨4+cost,words,d,L',by omega,extent,.seq stores assemble,allocated,reg1,finalFrame,ptrDict,image,dictImage,
      sound,pre,model,spellTree,spelling,lengthBound,raw,di.trans (vi.trans ui),doo.trans (vo.trans uo),keepHeap⟩
  · have save := (native_save_and_restore_errata_call_frame.2.2 2 [50] (by intro j h;simp at h;omega)).1
    have restore := (native_save_and_restore_errata_call_frame.2.2 0 [58,46] (by intro j h;simp at h;omega)).2
    exact ⟨⟨save,restore,by dsimp [Cmd.room,Expr.need];decide⟩,native_parse_replacement_tree.1.2.1⟩

open DynApproxIdx.Main.NativePrepareQueryBase (work reserved)
open DynApproxIdx.Main.NativeQueryLetterDescriptors (items finalRadix)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeNumericBatch (wordCharge)
open DynApproxIdx.Main.NativeReplacementTree (wordsPerRow ticksPerRow)
open DynApproxIdx.Main.NativeBuildQueryBase (tree)
open DynApproxIdx.Main.SignatureArena (optionPlaced encode)
open DynApproxIdx.Main.OrderedNameTable (count Table)
open DynApproxIdx.Main.NumericParsePass (pack)

private theorem widened (B : ℕ) (P : List ℕ) : B ≤ finalRadix B P := by
  induction P generalizing B with
  | nil => exact le_rfl
  | cons x P ih => exact (le_max_left B (x+1)).trans (ih _)

private theorem pointerFits {R B top : ℕ} {u : NatState} {r : ℕ} {t : Table}
    (fit : top < R) (shape : optionPlaced B R top u r t) : u.mem r < R := by
  cases t with
  | none => change u.mem r=0 at shape;omega
  | some x =>
    change SignatureArena.placed B R top u.mem (u.mem r) (encode x) at shape
    unfold SignatureArena.placed at shape
    have := shape.2.1
    omega

private theorem prepareImage : NativeQueryBaseImage.Prepare := by
  constructor
  · intro R a q B top p frame bits P tail t L s ready
    obtain ⟨floor,reserve,regions,qFit⟩:=ready.ingress.region
    obtain ⟨past,extra,bitFit⟩:=ready.bands
    obtain ⟨frameAt,header⟩:=ready.frameAt
    have enough := ready.source
    unfold reserved at enough
    obtain ⟨c,words,u,cb,wb,code,alloc,desc,radix,keptFrame,physical,_,raw,named,ui,uo,heapU⟩:=
      native_read_and_intern_query_letters.1 R a q B top p P tail t s ready.ingress
    have newLimit : top+words+wordsPerRow P.length*P.length ≤ a := by omega
    have oldRadix : 3 ≤ B := ready.ingress.radix.1
    have bigger := widened B P
    have bitPlane (j : ℕ) (valid : j < count t+P.length) : u.mem (bits+j)=0 :=
      (heapU _ (by omega) (.inr (by omega)) (.inr (by omega)) (.inr (by omega))).trans (ready.zeroBits j valid)
    have frameWords : wordsAt u.mem frame [q,bits] := by
      intro j h
      rw [heapU _ (by omega) (.inr (by omega)) (.inr (by omega)) (.inr (by omega))]
      exact header j h
    have readyBuild : NativeBuildQueryBase.Input R (finalRadix B P) (top+words) a q frame bits (u.mem 50) t L P u :=
      ⟨⟨by omega,newLimit,regions,past,by omega⟩,⟨by omega,bitFit,extra⟩,⟨by omega,ready.ingress.radix.2.1,ready.countFit⟩,
        ⟨alloc,keptFrame.trans frameAt,rfl,desc⟩,frameWords,physical,pointerFits (by omega) physical,ready.names,
        bitPlane,raw,named NativeBuildQueryBase.unitWidth⟩
    obtain ⟨dCost,dWords,d,L',db,dw,build,cursor,radixD,frameNow,_,root,dict,sound,extension,model,spelling,spellIDs,size,rawNow,di,doo,heapD⟩:=
      buildImage.1 R (finalRadix B P) (top+words) a q frame bits (u.mem 50) t L P u readyBuild
    let final:=top+words+dWords
    have retained : wordsAt d.mem q (NativeNumericBatch.named NativeBuildQueryBase.unitWidth t (items P)) := by
      intro i hi
      have j : 128 ≤ q+i := by omega
      exact (heapD _ j (by
        have len := namedLength NativeBuildQueryBase.unitWidth t (items P)
        change i<(NativeNumericBatch.named NativeBuildQueryBase.unitWidth t (items P)).length at hi
        rw [len] at hi
        have li : i<6*P.length := by simpa [items] using hi
        omega) (.inr (by omega))).trans (named NativeBuildQueryBase.unitWidth i hi)
    refine ⟨c+dCost,final,d,L',by unfold work;omega,by dsimp [final,reserved];omega,.seq code build,radixD.trans radix,cursor,frameNow,
      root,dict,sound,extension,model,spelling,spellIDs,size,rawNow,retained,di.trans ui,doo.trans uo,?_⟩
    intro j low safe outside inputArea descriptorArea
    change j < top ∨ top+words+dWords ≤ j at outside
    exact (heapD _ low safe (by omega)).trans (heapU _ low (by omega) inputArea descriptorArea)
  · exact ⟨native_read_and_intern_query_letters.2,buildImage.2⟩

theorem solution : NativeQueryBaseImage.Build ∧ NativeQueryBaseImage.Prepare := by
  exact ⟨buildImage,prepareImage⟩
