-- Prove2me | solution 1 for DynApproxIdx.Main.native_refresh_linked_fringe_widths
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:54:33.147543+00:00
-- url     : https://prove2.me/submissions/e5ad0e2a-f4fa-43cd-978a-d3a008db0f2e

import Definitions.hex_14.hex_d1.Def_DynApproxIdx_Main_NativeRefreshLinkedFringes
import Theorems.hex_8a.hex_2e.Thm_DynApproxIdx_Main_native_refresh_substring_fringe_widths
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main NumericParsePass NativeNumericFormation NativeNumericBatch NativeOrderedLookup SignatureArena OrderedNameTable RangeTree.RAM
open NativeFringeLayerController NativeRefreshFringeWidths NativeSubstringArmExecution SubstringFringeView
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
private theorem putEq (s : NatState) (r v j : ℕ) (h:j≠r) : (s.put r v).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne h]
private theorem idBound {L ss : List ParseSymbol} {ids : List ℕ} (h : spells L ids ss) (i : ℕ) (hi:i∈ids) : i<L.length := by
  induction h with
  | nil=>cases hi
  | cons hit tail ih=>
    rcases List.mem_cons.mp hi with rfl|later
    · exact (List.getElem?_eq_some_iff.mp hit).choose
    · exact ih later

theorem solution : NativeRefreshLinkedFringes.Spec := by
  intro σ w wb top words pc a v s L t left right P ω c outs before lo capW hl hc heap header lf rf r63 base widths wide here entry agrees
  obtain ⟨d,tr,plane,l,r,di,doo,frame⟩:=native_refresh_substring_fringe_widths.1 (cap σ) wb top words a v s L t left right outs
    before lo capW hl hc (.inr header) lf rf r63 base widths
  obtain ⟨k,kt,point,link,inside,peak⟩:=
    native_command_link NativeRefreshFringeWidths.program native_refresh_substring_fringe_widths.2 σ w wide s d _ tr P ω pc c entry here agrees
  obtain ⟨pre,model,trees,h3,l0,r0,p9,p10,p7,p8,coverage⟩:=outs
  have keep (i : ℕ) (nr:i∉NativeRefreshFringeWidths.touched) (rg:i < wb ∨ wb+L.length ≤ i) : d.mem i=s.mem i := by
    apply frame _ nr
    intro j hit
    have h : j<L.length := (List.mem_append.mp hit).elim (idBound l0.2.1 j) (idBound r0.2.1 j)
    omega
  have head (i : ℕ) : d.mem (a.header+i)=s.mem (a.header+i) :=
    keep _ (by simp [NativeRefreshFringeWidths.touched];omega) (.inr (by omega))
  have opt : optionPlaced a.job.base (cap σ) (top+words) (d.put 50 (d.mem (a.header+4))) 50 t := by
    apply optTransport (top:=top+words) (later:=top+words) _ _ _ _ _ trees le_rfl
    · simpa [NatState.put] using head 4
    · intro i near far
      rw [putEq _ _ _ _ (by omega),putEq _ _ _ _ (by omega)]
      exact keep _ (by simp [NativeRefreshFringeWidths.touched];omega) (.inl (by omega))
  have out : Outputs a top words (cap σ) v d L t left right :=
    ⟨pre,model,opt,(head 3).trans h3,l,r,(head 9).trans p9,(head 10).trans p10,(head 7).trans p7,(head 8).trans p8,coverage⟩
  refine ⟨k,d,kt,point,link,out,plane,link.input.trans (di.trans agrees.input.symm),link.output.trans (doo.trans agrees.output.symm),?_,
    fun i hi=>(inside i hi).2.2,peak⟩
  intro i hi nr rg
  exact BitVec.eq_of_toNat_eq ((link.mem i hi).trans ((keep i nr rg).trans (agrees.mem i hi).symm))
