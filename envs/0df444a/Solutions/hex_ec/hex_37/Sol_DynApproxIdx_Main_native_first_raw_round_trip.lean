-- Prove2me | solution 1 for DynApproxIdx.Main.native_first_raw_round_trip
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T14:53:49.232337+00:00
-- url     : https://prove2.me/submissions/89240e8d-94f3-4f92-b6d2-f9e4cfe55319

import Definitions.hex_01.hex_8c.Def_DynApproxIdx_Main_NativeFirstRawRoundTrip
import Theorems.hex_50.hex_02.Thm_DynApproxIdx_Main_native_raw_header_swap
import Theorems.hex_75.hex_3e.Thm_DynApproxIdx_Main_native_first_raw_edit_link
import Theorems.hex_66.hex_8b.Thm_DynApproxIdx_Main_native_first_raw_ledger
import Theorems.hex_32.hex_85.Thm_DynApproxIdx_Main_native_fallback_ledger_stable

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.FixedScaleController (header directory firstSource levels)
open DynApproxIdx.Main.NativeFallbackWindowCapacity (Room perEdit peak initialTop arena inverse)
open DynApproxIdx.Main.NativeRawHeaderSwap (Swapped base fields)
open DynApproxIdx.Main.NativeFirstRawRoundTrip
open DynApproxIdx.Main.NativeCellCountFrame (cellsIn)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code, Block.size, *] <;> omega

private theorem parts {P A B : Program} {e : ℕ} (h : At P e (A++B)) :
    At P e A ∧ At P (e+A.length) B := by
  constructor
  · intro j hj
    exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
  · intro j hj
    have wh:=h (A.length+j) (by simp;omega)
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at wh
    simpa only [Nat.add_assoc] using wh

private theorem splitTime {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (c : Config w) (n m : ℕ) :
    run P ω c (n+m)=run P ω (run P ω c n) m := by
  rw [Nat.add_comm n m,run,Function.iterate_add_apply];rfl

private def Safe {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (c : Config w) (n : ℕ) :=
  (∀j<n,¬IsCompleted P (run P ω c j)) ∧ ∀j≤n,
    (run P ω c j).coinPos=c.coinPos ∧ usedCells (run P ω c j)≤usedCells c+j

private theorem join {w : ℕ} {P : Program} {ω : ℕ→BitVec w} {c : Config w} {n m : ℕ}
    (a : Safe P ω c n) (b : Safe P ω (run P ω c n) m) : Safe P ω c (n+m) := by
  constructor
  · intro j hj
    by_cases small:j<n
    · exact a.1 _ small
    rw [show j=n+(j-n) by omega,splitTime]
    exact b.1 _ (by omega)
  · intro j hj
    by_cases small:j≤n
    · exact a.2 _ small
    obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le (by omega : n ≤ j)
    rw [splitTime]
    obtain ⟨b1,b2⟩:=b.2 l (by omega)
    obtain ⟨a1,a2⟩:=a.2 n le_rfl
    refine ⟨b1.trans a1,b2.trans ?_⟩
    rw [Nat.cast_add,←add_assoc]
    exact add_le_add_left a2 _

private theorem beforeRaw {w b s k a X : ℕ} {c u : Config w}
    (r : NativeInitialWindow.Ready b s k a c)
    (bound : firstSource b s+15 ≤ X) (input : u.input=c.input)
    (swap : Swapped (levels b s) c.mem u.mem) :
    NativeFirstRawEditLink.Input s a u ∧ (u.mem header).toNat=k ∧
    (u.mem (header+2)).toNat=0 ∧ ∀A,cellsIn u.mem A+32≤(X : ℕ∞) := by
  let H:=levels b s
  have large : 160 ≤ base H := by unfold base directory;omega
  have eq (j : ℕ) (lt : j<160) (out : j∉fields) (small : j<61 ∨ 63<j) :
      u.mem j=c.mem j := swap.frame _ out (Or.inl (lt.trans_le large)) small
  have empty (i : ℕ) (hi : i<fields.length) : (u.mem fields[i]).toNat=0 := by
    rw [swap.active i hi,r.free _ (by unfold base;omega)]
    rfl
  refine ⟨⟨input.trans r.input,?_,?_,?_,?_,empty 0 (by decide),empty 3 (by decide),
    empty 14 (by decide),empty 5 (by decide)⟩,?_,?_,?_⟩
  · rw [eq 4 (by decide) (by decide) (by decide)];exact r.tag
  · rw [eq 45 (by decide) (by decide) (by decide)];exact r.position
  · rw [eq 46 (by decide) (by decide) (by decide)];exact r.letter
  · rw [eq (header+1) (by decide) (by decide) (by decide)];exact r.scale
  · rw [eq header (by decide) (by decide) (by decide)];exact r.threshold
  · rw [eq (header+2) (by decide) (by decide) (by decide)];exact r.counter
  · intro A
    have suffix (j : ℕ) (hj : base H+15≤j) : u.mem j=0 := by
      have off : j∉fields := fun h=>by
        have := (by decide : ∀j∈fields,j≤160) _ h
        omega
      rw [swap.frame j off (Or.inr hj) (by omega)]
      apply r.free
      change base H≤j
      omega
    have all : usedCells u ≤ ((base H+15 : ℕ) : ℕ∞) := by
      have sub : {j | u.mem j ≠ 0} ⊆ (↑(Finset.range (base H+15)) : Set ℕ) :=
        fun j hj => Finset.mem_range.mpr (lt_of_not_ge (fun ge => hj (suffix j ge)))
      exact (Set.encard_le_encard sub).trans_eq (by rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range])
    have le : cellsIn u.mem A ≤ usedCells u := Set.encard_le_encard (fun _ h => h.2)
    refine (add_le_add_left (le.trans all) _).trans ?_
    have h : base H+15+32≤X := by unfold firstSource at bound; unfold base H;omega
    exact_mod_cast h

private theorem untouched {j s id endAt : ℕ} (low : 128 ≤ j) (high : j < initialTop s)
    (out : j∉fields) :
    j ∉ NativeFirstRawEdit.layout.map Prod.fst ∧ j ≠ NativeRejectedHardQuery.flagCell ∧
    ¬ NativeRunRejectedEdit.writes (NativeEnterRejectedMode.width (arena s)) (inverse s)
      (NativeEnterRejectedMode.middle (arena s)) (NativeEnterRejectedMode.descriptor (arena s))
      (initialTop s) endAt id j := by
  simp [NativeRunRejectedEdit.writes,NativeRawBasePublish.changed,NativeFirstRawEdit.layout,
    NativeRejectedHardQuery.flagCell, NativeFallbackEditFrame.rootCell, NativeFallbackEditFrame.base,
    fields,header,directory,NativeEnterRejectedMode.width,NativeEnterRejectedMode.middle,
    NativeEnterRejectedMode.descriptor,initialTop,inverse,arena] at *
  omega

theorem solution : NativeFirstRawRoundTrip.Spec := by
  intro w b k s sc a M N X pc R η c H room count letter scale wide pos fit top x ready dir height entry installed
  have narrow : base H+fields.length < 2^w := by
    have len : fields.length=15 := rfl
    change base H+32 < 2^w at fit
    omega
  have beyond : base H+15 ≤ initialTop s := by
    change base H+32 ≤ initialTop s at top
    omega
  have large : 160 < base H := by unfold base directory;omega
  obtain ⟨len,exchange,twice⟩:=native_raw_header_swap
  obtain ⟨code₁,tail⟩:=parts (A:=NativeRawHeaderSwap.program.code pc)
    (B:=NativeFirstRawEditLink.code (rawAt pc) ++ NativeRawHeaderSwap.program.code (restoreAt pc)) installed
  rw [blen,len] at tail
  obtain ⟨code₂,code₃⟩:=parts tail
  rw [NativeFirstRawEditLink.code,blen] at code₃
  let u:=run R η c 65
  obtain ⟨pc₁,in₁,out₁,cu,early₁,peak₁⟩:=exchange w H pc R η c pos narrow dir height entry code₁
  obtain ⟨args,hk,ctr,cells⟩:=beforeRaw ready x in₁ cu
  obtain ⟨ticks,endRaw,id,z,L,work,pc₂,matchZ,spent,limit,one,positive,live,in₂,out₂,frame,early₂,peak₂⟩:=
    native_first_raw_edit_link s sc M N a w R η (rawAt pc) u room count letter scale args wide pc₁ code₂
  let v:=run R η u ticks
  obtain ⟨_,_,ledger⟩:=native_first_raw_ledger w s k a sc M N X endRaw id L u v z hk args.scale ctr
    cells room count letter spent limit one live frame matchZ
  have unmodified (j : ℕ) (lo : 128 ≤ j) (hi : j < initialTop s) (off : j∉fields) :
      v.mem j=u.mem j := by
    obtain ⟨noLayout,noFlag,noEdit⟩:=untouched (id:=id) (endAt:=endRaw) lo hi off
    exact BitVec.eq_of_toNat_eq ((matchZ.mem j (Or.inr lo)).trans (frame j lo noLayout noFlag noEdit))
  have prefixEq (j : ℕ) (lo : 128 ≤ j) (hi : j < base H) (off : j∉fields) :
      v.mem j=c.mem j := (unmodified j lo (by omega) off).trans (cu.frame _ off (Or.inl hi) (by omega))
  have dv : (v.mem (header+4)).toNat=directory := by
    rw [prefixEq _ (by decide) (by unfold header;omega) (by decide)];exact dir
  have hv : (v.mem (header+5)).toNat=H := by
    rw [prefixEq _ (by decide) (by unfold header;omega) (by decide)];exact height
  obtain ⟨pc₃,in₃,out₃,vd,early₃,peak₃⟩:=exchange w H (restoreAt pc) R η v pos narrow dv hv pc₂ code₃
  have safe₁ : Safe R η c 65 := ⟨early₁,peak₁⟩
  have safe₂ : Safe R η u ticks := ⟨fun i hi=>(early₂ i hi).2.2,peak₂⟩
  have safe₃ : Safe R η v 65 := ⟨early₃,peak₃⟩
  have all := join safe₁ (join safe₂ safe₃)
  refine ⟨65+(ticks+65),by omega,?_,?_,?_,?_,?_,all.1,fun j hj=>⟨(all.2 j hj).1.trans ready.coins,(all.2 j hj).2⟩⟩
  all_goals rw [splitTime R η c 65 (ticks+65),splitTime R η u ticks 65]
  · exact pc₃
  · exact in₃.trans in₂
  · exact out₃.trans (out₂.trans out₁)
  · intro j lo hi sep
    by_cases hj : j ∈ fields
    · obtain ⟨i,hidx,rfl⟩:=List.getElem_of_mem hj
      have off : base H+i∉fields := by
        intro h
        have := (by decide : ∀j∈fields,j≤160) _ h
        omega
      change i<15 at hidx
      exact (vd.active i hidx).trans ((unmodified _ (by omega) (by omega) off).trans (cu.saved i hidx))
    · have h : j < base H ∨ base H+fields.length ≤ j := sep
      exact (vd.frame _ hj h (by omega)).trans ((unmodified _ lo hi hj).trans (cu.frame _ hj h (by omega)))
  · intro m back
    have agree:=twice _ H _ _ m vd back
    exact ⟨native_fallback_ledger_stable _ _ _ _ _ _ _ _ _ _ _ ledger (fun j hj _=>agree j (by omega)),
      by rw [agree _ (by decide)];exact positive⟩
