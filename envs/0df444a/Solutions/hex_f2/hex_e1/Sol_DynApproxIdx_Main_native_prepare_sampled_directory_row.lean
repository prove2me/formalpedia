-- Prove2me | solution 1 for DynApproxIdx.Main.native_prepare_sampled_directory_row
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:14:25.231277+00:00
-- url     : https://prove2.me/submissions/96554509-3e8b-4a2c-8c84-78feb1af7c9e

import Definitions.hex_b1.hex_fd.Def_DynApproxIdx_Main_NativeFringePhaseRow
import Theorems.hex_65.hex_0d.Thm_DynApproxIdx_Main_native_prepare_substring_directory_layer
open DynBrooks DynApproxIdx.Main RangeTree.RAM SignatureArena NativeNumericFormation TemporarySideJournal NativeFringeLayerController SubstringFringeView NativeFringePhaseRow
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000

private theorem putEq (s : NatState) (r v i : ℕ) (neq : i≠r) : (s.put r v).mem i=s.mem i := by
  simp [NatState.put,Function.update_of_ne neq]

private theorem store (R h p i v : ℕ) (s : NatState) (r23:s.mem 23=p) (r63:s.mem 63=h)
    (lo:128 ≤ h) (sep:h+18 ≤ p) (inside:i < 4) (cap:p+12 < R) (hit:s.mem (p+(8+i))=v) (small:v < R) :
    BEval R (copy i) s 1 (s.put (h+(13+i)) v) := by
  have addr : (pointer 63 (13+i)).eval s.mem=h+(13+i) := by change s.mem 63+(13+i)=_;rw [r63]
  have val : (cell 23 (8+i)).eval s.mem=v := by change s.mem (s.mem 23+(8+i))=v;rw [r23,hit]
  have adrOK : (pointer 63 (13+i)).small R s.mem :=
    ⟨⟨Or.inl (by decide),by change s.mem 63 < R;omega⟩,by change 13+i < R;omega⟩
  have valOK : (cell 23 (8+i)).small R s.mem :=
    ⟨⟨⟨Or.inl (by decide),by change s.mem 23 < R;omega⟩,by change 8+i < R;omega⟩,
      Or.inr (by change 128 ≤ s.mem 23+(8+i);omega),val.trans_lt small⟩
  have run : BEval R (copy i) s 1 _ := .store adrOK (.inr (by rw [addr];omega)) valOK
  simpa only [addr,val] using run

private theorem fill (R h p : ℕ) (xs : List ℕ) (s : NatState) (h0:128 ≤ h) (sep:h+18 ≤ p)
    (pc:p+12 < R) (r23:s.mem 23=p) (r63:s.mem 63=h) (len:xs.length=4)
    (w:wordsAt s.mem (p+8) xs) (fit:∀n∈xs,n < R) :
    ∃ d,BEval R copyPlanes s 4 d ∧ wordsAt d.mem (h+13) xs ∧ d.input=s.input ∧ d.output=s.output ∧
    ∀i,i < h+13 ∨ h+17 ≤ i → d.mem i=s.mem i := by
  let a:=s.put (h+13) xs[0]!
  let b:=a.put (h+14) xs[1]!
  let c:=b.put (h+15) xs[2]!
  let d:=c.put (h+16) xs[3]!
  have ca (i : ℕ) (h':i≠h+13) : a.mem i=s.mem i := putEq _ _ _ _ h'
  have cb (i : ℕ) (h':i≠h+14) : b.mem i=a.mem i := putEq _ _ _ _ h'
  have cc (i : ℕ) (h':i≠h+15) : c.mem i=b.mem i := putEq _ _ _ _ h'
  have cd (i : ℕ) (h':i≠h+16) : d.mem i=c.mem i := putEq _ _ _ _ h'
  have read (i : ℕ) (hi:i < 4) : s.mem (p+(8+i))=xs[i]! := by rw [←Nat.add_assoc];exact w _ (by omega)
  have below (i : ℕ) (hi:i < 4) : xs[i]!<R := by
    have hl : i < xs.length := by omega
    rw [getElem!_pos xs i hl];exact fit _ (List.getElem_mem hl)
  have act0 : BEval R (copy 0) s 1 a := store R h p 0 _ s r23 r63 h0 sep (by decide) pc (read 0 (by decide)) (below 0 (by decide))
  have act1 : BEval R (copy 1) a 1 b := store R h p 1 _ a ((ca _ (by omega)).trans r23) ((ca _ (by omega)).trans r63)
    h0 sep (by decide) pc ((ca _ (by omega)).trans (read 1 (by decide))) (below 1 (by decide))
  have act2 : BEval R (copy 2) b 1 c := store R h p 2 _ b ((cb _ (by omega)).trans ((ca _ (by omega)).trans r23))
    ((cb _ (by omega)).trans ((ca _ (by omega)).trans r63)) h0 sep (by decide) pc
    ((cb _ (by omega)).trans ((ca _ (by omega)).trans (read 2 (by decide)))) (below 2 (by decide))
  have act3 : BEval R (copy 3) c 1 d := store R h p 3 _ c ((cc _ (by omega)).trans ((cb _ (by omega)).trans ((ca _ (by omega)).trans r23)))
    ((cc _ (by omega)).trans ((cb _ (by omega)).trans ((ca _ (by omega)).trans r63))) h0 sep (by decide) pc
    ((cc _ (by omega)).trans ((cb _ (by omega)).trans ((ca _ (by omega)).trans (read 3 (by decide))))) (below 3 (by decide))
  refine ⟨d,.seq act0 (.seq act1 (.seq act2 act3)),?_,rfl,rfl,fun i t=>
    (cd i (by omega)).trans ((cc i (by omega)).trans ((cb i (by omega)).trans (ca i (by omega))))⟩
  intro i hi
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · rw [cd _ (by omega),cc _ (by omega),cb _ (by omega)];simp [a,NatState.put]
  · rw [cd _ (by omega),cc _ (by omega)];simp [b,NatState.put,show h+13+1=h+14 by omega]
  · rw [cd _ (by omega)];simp [c,NatState.put,show h+13+2=h+15 by omega]
  · simp [d,NatState.put,show h+13+3=h+16 by omega]

private theorem rowLength (a : NativeFringeDirectory.Row) : a.words.length=8 := rfl

theorem solution : NativeFringePhaseRow.Spec := by
  refine ⟨?_,?_⟩
  · intro R C p a j s ok
    obtain ⟨⟨⟨r23,r63,stop,out⟩,cntL,cntR,x,y⟩,⟨h0,sep,pEnd,cEnd,o0,oEnd⟩,row,fit,lp,rp,lfit,rfit,nlfit,nrfit,xfit,yfit⟩:=ok
    change wordsAt s.mem p (a.directory.words++a.tail) at row
    have first : wordsAt s.mem p a.directory.words := by
      intro i hi
      have lt : i < (a.directory.words++a.tail).length := by simp only [List.length_append];omega
      have hit:=row i lt
      change s.mem (p+i)=(a.directory.words++a.tail)[i]! at hit
      exact hit.trans (calc
        (a.directory.words++a.tail)[i]! = (a.directory.words++a.tail)[i]'lt := getElem!_pos (a.directory.words++a.tail) i lt
        _ = a.directory.words[i]'hi := List.getElem_append_left hi
        _ = a.directory.words[i]! := (getElem!_pos a.directory.words i hi).symm)
    have fitD (n : ℕ) (hn:n∈a.directory.words) : n < R := fit _ (List.mem_append_left _ hn)
    have fitT (n : ℕ) (hn:n∈a.tail) : n < R := fit _ (List.mem_append_right _ hn)
    obtain ⟨z,tr,prepared,zi,zo,frame⟩:=native_prepare_substring_directory_layer.1 R p C.header C.stop C.out a.directory j.lp j.view.left.length
      j.rp j.view.right.length j.view.first j.view.stop s (by omega) (by omega) h0 (by omega) o0 oEnd r23 r63 stop out lp cntL rp cntR x y first fitD lfit nlfit rfit nrfit xfit yfit
    have keepRow (i : ℕ) (above:p ≤ i) : z.mem i=s.mem i := frame i (by simp [NativeFringeDirectory.changed,NativeFringeDirectory.loads];omega) (by omega) (by omega) (by omega)
    have tail : wordsAt z.mem (p+8) a.tail := by
      intro i hi
      have l : a.directory.words.length=8 := rowLength _
      have lt : 8+i < (a.directory.words++a.tail).length := by simp only [List.length_append,l];omega
      have hit:=row (8+i) lt
      have m (hx:a.directory.words.length ≤ 8+i) : (a.directory.words++a.tail)[8+i]! =(a.tail)[8+i-a.directory.words.length]! := by
        have lt' : 8+i-a.directory.words.length < a.tail.length := by omega
        calc
          (a.directory.words++a.tail)[8+i]! = (a.directory.words++a.tail)[8+i]'lt := getElem!_pos (a.directory.words++a.tail) (8+i) lt
          _ = a.tail[8+i-a.directory.words.length]'lt' := List.getElem_append_right hx
          _ = a.tail[8+i-a.directory.words.length]! := (getElem!_pos a.tail _ lt').symm
      have shift : (a.directory.words++a.tail)[8+i]! =(a.tail)[i]! := by
        have out:=m (by omega)
        rwa [l,Nat.add_sub_cancel_left] at out
      rw [keepRow _ (by omega),Nat.add_assoc]
      exact hit.trans shift
    obtain ⟨d,tr',new,di,doo,outer⟩:=fill R C.header p a.tail z h0 sep (by omega) prepared.1 prepared.2.1 rfl tail fitT
    have reg (i : ℕ) (hi:i < 64) : d.mem i=z.mem i := outer _ (.inl (by omega))
    have before (i : ℕ) (hi:i < 13) : d.mem (C.header+i)=z.mem (C.header+i) := outer _ (.inl (by omega))
    have prep' : NativeFringeDirectory.Prepared d p C.header C.stop C.out a.directory j.lp j.view.left.length j.rp j.view.right.length j.view.first j.view.stop := by
      obtain ⟨a,b,c,e,g,h,i,j,k,l,m,n,o,q,r,t,u⟩:=prepared
      exact ⟨(reg 23 (by decide)).trans a,(reg 63 (by decide)).trans b,(before 11 (by decide)).trans c,(before 12 (by decide)).trans e,
        (reg 16 (by decide)).trans g,(reg 17 (by decide)).trans h,(reg 18 (by decide)).trans i,(reg 19 (by decide)).trans j,
        (reg 20 (by decide)).trans k,(reg 45 (by decide)).trans l,(reg 50 (by decide)).trans m,(reg 36 (by decide)).trans n,
        (reg 37 (by decide)).trans o,(reg 44 (by decide)).trans q,(reg 46 (by decide)).trans r,
        (before 1 (by decide)).trans t,(before 5 (by decide)).trans u.1,(before 6 (by decide)).trans u.2⟩
    exact ⟨d,.seq tr tr',⟨prep',new⟩,fun i a b c e g=>(outer i g).trans (frame i a b c e),di.trans zi,doo.trans zo⟩
  · refine ⟨native_prepare_substring_directory_layer.2,?_⟩
    dsimp [copyPlanes,copy,Cmd.room,pointer,cell,Expr.need]
    decide
