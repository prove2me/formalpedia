-- Prove2me | solution 1 for DynApproxIdx.Main.native_transport_fringe_invocation
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:54:28.992282+00:00
-- url     : https://prove2.me/submissions/2be4cea7-28b7-4d37-988f-6fbb25765425

import Definitions.hex_78.hex_6c.Def_DynApproxIdx_Main_NativeFringeInvocationFrame
open DynApproxIdx.Main NumericParsePass NativeNumericFormation NativeNumericBatch NativeOrderedLookup SignatureArena OrderedNameTable RangeTree.RAM
open NativeSubstringArmExecution NativeSubstringPassInput NativeFringeInvocationFrame
set_option maxHeartbeats 2600000
namespace LayerControllerArena
theorem monotonePlaced {B R top top' m m' p} (a : Bin) (ok : placed B R top m p a)
    (later : top≤top') (same : ∀ i, 128 ≤ i → i<top → m' i=m i) : placed B R top' m' p a := by
  induction a generalizing p with
  | tip k n =>
    obtain ⟨lo,hi,row,rest⟩ := ok
    refine ⟨lo,by omega,?_,rest⟩
    intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
  | fork deg a b ia ib =>
    obtain ⟨lo,hi,row,ha,hb⟩ := ok
    refine ⟨lo,by omega,?_,?_,?_⟩
    · intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
    · rw [same (p+5) (by omega) (by omega)];exact ia ha
    · rw [same (p+6) (by omega) (by omega)];exact ib hb
theorem before {B R top m p} (t : Bin) (h : placed B R top m p t) : 128 ≤ p ∧ p+13 ≤ top := by
  cases t <;> exact ⟨h.1,h.2.1⟩
end LayerControllerArena
private theorem optTransport {B R top later} (x : Table) (s d : NatState) (r v : ℕ) (p : optionPlaced B R top s r x)
    (le : top≤later) (mem : d.mem v=s.mem r) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) : optionPlaced B R later d v x := by
  cases x with
  | none => exact mem.trans p
  | some t => change placed _ _ _ _ (d.mem v) _;rw [mem];exact LayerControllerArena.monotonePlaced _ p le heap
private theorem arrChange {m m' : ℕ → ℕ} {p a} (at' : wordsAt m p a) (same : ∀j,p≤j → j<p+a.length → m' j=m j) : wordsAt m' p a := by
  intro i hi;exact (same (p+i) (by omega) (by omega)).trans (at' i hi)


private theorem putEq (s : NatState) (r v j : ℕ) (h:j≠r) : (s.put r v).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne h]
private theorem moved (s d : NatState) (p : ℕ) (xs : List ℕ)
    (buf : Handles s.mem p xs) (frame : ∀i,Within p (6*xs.length) i → d.mem i=s.mem i) : Handles d.mem p xs := by
  induction xs generalizing p with
  | nil=>trivial
  | cons h t ih=>
    refine ⟨(frame _ ?_).trans buf.1,ih _ buf.2 ?_⟩
    · simp [Within];omega
    · intro i hi;apply frame;unfold Within at *;simp only [List.length_cons];omega

theorem solution : NativeFringeInvocationFrame.Spec := by
  intro R a s d ready r62 r63 frame bits
  obtain ⟨good,safe,bf,big,cnt,small,raw,ncap,topLow,hl,hc,il,ic,sep,heap,scratch,cap,p62,p63,rec,⟨root,hw,tree⟩,
    lp,rp,la,rb,lr,rr,le,re,lh,rh,plane,model,widths,choice,fit⟩:=ready
  have ht := arrChange hw (m':=d.mem) (fun i near far=>frame i (Or.inr (Or.inl ⟨near,far⟩)))
  have rec' := arrChange rec (m':=d.mem) (fun i near far=>frame i (Or.inr (Or.inr (Or.inl ⟨near,far⟩))))
  have dt:=optTransport _ (s.put 50 root) (d.put 50 root) 50 50 tree le_rfl (by simp [NatState.put])
    (fun i near far=>by rw [putEq _ _ _ _ (by omega),putEq _ _ _ _ (by omega),frame i (Or.inl ⟨near,far⟩)])
  have tables (b : Packet) (h:b∈a.job.plan.items) := And.intro
    ((frame (a.job.plan.widthBase+b.1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,by have :=(good.2.2.2.2.2.2.2.2.2 b h).1;omega⟩)))))).trans (plane b h).1) (bits b h)
  exact ⟨good,safe,bf,big,cnt,small,raw,ncap,topLow,hl,hc,il,ic,sep,heap,scratch,cap,r62.trans p62,r63.trans p63,rec',⟨root,ht,dt⟩,
    lp,rp,la,rb,lr,rr,le,re,moved _ _ _ _ lh (fun i h=>frame i (Or.inr (Or.inr (Or.inr (Or.inl h))))),
    moved _ _ _ _ rh (fun i h=>frame i (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),tables,model,widths,choice,fit⟩
