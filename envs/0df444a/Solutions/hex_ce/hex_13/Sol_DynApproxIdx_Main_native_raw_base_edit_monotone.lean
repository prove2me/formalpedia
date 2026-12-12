-- Prove2me | solution 1 for DynApproxIdx.Main.native_raw_base_edit_monotone
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T20:12:06.441734+00:00
-- url     : https://prove2.me/submissions/f7bb016f-f163-4216-893f-c889414e9432

import Definitions.hex_92.hex_a1.Def_DynApproxIdx_Main_NativeRawBaseEdit
import Definitions.hex_4c.hex_f0.Def_DynApproxIdx_Main_NativeRawBaseEditMonotone
import Theorems.hex_a5.hex_c3.Thm_DynApproxIdx_Main_native_canonical_base_edit_ingress
import Theorems.hex_ad.hex_03.Thm_DynApproxIdx_Main_native_prepare_raw_base_replacement
import Theorems.hex_1f.hex_17.Thm_DynApproxIdx_Main_native_raw_base_splice_meaning
import Theorems.hex_be.hex_ac.Thm_DynApproxIdx_Main_native_splice_source_provenance
import Theorems.hex_8c.hex_50.Thm_DynApproxIdx_Main_native_preserve_signature_heap_frame
import Theorems.hex_13.hex_88.Thm_DynApproxIdx_Main_native_publish_raw_base_root
import Theorems.hex_4c.hex_3c.Thm_DynApproxIdx_Main_native_ordered_sequence_splice

open DynApproxIdx.Main DynApproxIdx.Main.NativeRawBaseEdit DynApproxIdx.Main.NativeRawBaseEditMonotone
open DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.SignatureProvenance DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.MeasuredSequence
open DynApproxIdx.Main.NativeLetterIngress (Edit entries highAt rootAt inverseAt allocated duration)
open DynApproxIdx.Main.NativeRawBaseEditMeaning (replacement edited named)
open DynApproxIdx.Main.NativeRawBaseReplacement (used)
open DynApproxIdx.Main.NativeRawBasePublish (changed)
open DynApproxIdx.Main.NativePatchRelay (widthPlane)
open DynApproxIdx.Main.FixedScaleController (header directory)
set_option maxHeartbeats 2600000

private theorem highSpliceRegisters (j : ℕ) (lo : 128 ≤ j) : j∉spliceRegisters := by
  simp [spliceRegisters,splitRegisters,joinWorkRegs] at *
  omega

private theorem cutCount (x : Bin) (a b : ℕ) : (x.fields a b)[12]! = x.raw.entries.length := by
  cases x <;> rfl

private theorem namedClip (T : List ℕ) (e : Edit) (i : ℕ) : ((e.operation i).apply T).length ≤ T.length+1 := by
  cases e with
  | insertion a => simp [Edit.operation,Op.apply,List.length_take,List.length_drop];omega
  | deletion => simp [Edit.operation,Op.apply,List.eraseIdx_eq_take_drop_succ,List.length_take,List.length_drop];omega

private theorem placementBound {R B top root : ℕ} {u : NatState} {x : Option Bin}
    (fit : top<R) (shape : rootAt B R top u root x) : root<R := by
  cases x with
  | none => change root=0 at shape;omega
  | some x =>
    change placed B R top u.mem root x at shape
    unfold SignatureArena.placed at shape
    have h : root+13 ≤ top := shape.2.1
    omega

theorem solution : NativeRawBaseEditMonotone.Spec := by
  constructor
  · intro R B top wb mid row rb root i t L e old T s ready
    let B':=e.radix B
    let T':=(e.operation i).apply T
    have ingress := ready.ingress
    obtain ⟨floor,lowRadix,hiRadix,source,side,words,descriptors,cap⟩:=ingress.limits
    obtain ⟨bFit,tFit⟩:=ready.fits
    have wordFit : wb<R := by omega
    have treeFit : top < R := by omega
    have pFit := placementBound treeFit ingress.baseRoot
    have iFit : i<R := by
      have valid:=ingress.valid
      cases e <;> simp [Edit.operation,Op.Valid] at valid <;> omega
    have widen : B ≤ B' := by cases e <;> simp [B',Edit.radix]
    obtain ⟨a,n,u,L',ab,nb,enter,ui,uo,made⟩:=native_canonical_base_edit_ingress.1 R B top wb mid row rb root i t L e (old.map encode) T s ingress
    let id:=u.mem 56
    let before:=top+n
    let start:=before+used e
    let rep:=replacement e id
    let x':=edited e old i id
    have idBound : id < L'.length := (List.getElem?_eq_some_iff.mp made.named).choose
    have namesSize : L'.length≤L.length+1 := made.bound.trans (by cases e <;> simp [Edit.newLength])
    have leafBound := ready.reserve id (by omega)
    have computation : start+spliceWords old rep i e.oldLength≤wb := by dsimp [start,before,rep];omega
    have beforeFit : start < R := by omega
    have sameOld (j : ℕ) (floor : 160≤j) (tiny : j < top) : u.mem j=s.mem j :=
      made.heap j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl tiny) (Or.inl (by omega)) (Or.inl (by omega))
    have leafInput : NativeRawBaseReplacement.Input R B' before root i id e u := by
      refine ⟨⟨by omega,beforeFit,bFit,pFit,iFit,by omega⟩,
        ⟨made.sourceEnd,(sameOld _ (by omega) (by omega)).trans ingress.baseSlot,made.rank,rfl,made.oldLength,made.newLength⟩,?_⟩
      cases e with
      | deletion => trivial
      | insertion a =>
        refine ⟨made.letter,by change 0 < max B (a+1);omega,by change a < max B (a+1);omega⟩
    obtain ⟨b,v,bb,build,topV,rootV,rankV,removedV,leafPtr,part,vi,vo,heapV⟩:=native_prepare_raw_base_replacement.1
      R B' before root i id e u leafInput
    have oldLayout : optionPlaced B' R start v 50 old ∧ highAt v root (old.map encode) := by
      cases old with
      | none =>
        have p : root=0 := ingress.baseRoot
        exact ⟨rootV.trans p,trivial⟩
      | some x =>
        have base := ingress.baseRoot
        change placed B R top s.mem root (encode x) at base
        have high : ∀j∈roots s.mem root (encode x),161≤j := ready.highBase
        obtain ⟨placed,carry⟩:=native_preserve_signature_heap_frame B R top 161 B' start root s v (encode x) base
          widen (by dsimp [start,before];omega) high
          (fun j lo hi=>(heapV j (by omega) (Or.inl (by dsimp [before];omega))).trans (sameOld j (by omega) hi))
        refine ⟨?_,?_⟩
        · change SignatureArena.placed B' R start v.mem (v.mem 50) (encode x)
          rwa [rootV]
        · intro j key
          exact high j (carry ▸ key)
    have oldHigh : ∀j∈SignatureProvenance.optional v 50 old,161≤j := by
      cases old with
      | none => simp [SignatureProvenance.optional]
      | some x =>
        have h:=oldLayout.2
        rw [show SignatureProvenance.optional v 50 (some x)=roots v.mem (v.mem 50) (encode x) from rfl,rootV]
        exact h
    have descHigh : ∀j∈SignatureProvenance.optional v 51 rep,161≤j := by
      intro j included
      cases e with
      | deletion => simp [rep,replacement,SignatureProvenance.optional] at included
      | insertion a =>
        have cell : 128 ≤ v.mem 51 ∧ v.mem 51+13 ≤ start := ⟨part.1,part.2.1⟩
        have atTip (w : ℕ) (w0 : w∈SignatureProvenance.optional v 51 rep) : w=v.mem 51 := by
          simpa [rep,replacement,SignatureProvenance.optional,encode,roots] using w0
        have recordFloor : 161≤v.mem 51 := by
          have addr : v.mem 51=before := by simpa [Edit.newLength] using leafPtr
          rw [addr]
          dsimp [before]
          omega
        exact (atTip j included).symm ▸ recordFloor
    have idNamed : named e L' id := by cases e <;> (first | trivial | exact made.named)
    obtain ⟨soundRep,soundNow,spellNow⟩:=native_raw_base_splice_meaning old L L' T e i id ready.sound made.extendsNames idNamed ingress.baseSpells
    have counts : optCount old+optCount rep<R := by
      rw [ready.count]
      have size : optCount rep=e.newLength := by cases e <;> rfl
      rw [size]
      cases e <;> simp [Edit.newLength] <;> omega
    have countRemoved : e.oldLength<R := by cases e <;> simp [Edit.oldLength] <;> omega
    obtain ⟨c,m,w,cb,mb,splice,wi,wo,newTop,newImage,provenance,heapW⟩:=native_splice_source_provenance R B' start i e.oldLength
      old rep v bFit (by dsimp [start,before];omega) (by omega) counts iFit countRemoved ready.sound soundRep topV rankV removedV oldLayout.1 part
    let endAt:=start+m
    let p:=w.mem 54
    have endBound : endAt≤wb := by dsimp [endAt];omega
    have endFit : endAt<R := by omega
    have highTree (j : ℕ) (inside : j∈SignatureProvenance.optional w 54 x') : 161≤j := by
      by_cases source : j < start
      · rcases Finset.mem_union.mp (provenance j inside source) with old | rep
        · exact oldHigh j old
        · exact descHigh j rep
      · dsimp [start,before] at source
        omega
    have newRoot : rootAt B' R endAt w p (x'.map encode) := by
      cases hx : x' with
      | none =>
        change optionPlaced B' R endAt w 54 x' at newImage
        simpa [hx,rootAt,optionPlaced,p] using newImage
      | some z =>
        change optionPlaced B' R endAt w 54 x' at newImage
        simpa [hx,rootAt,optionPlaced,p] using newImage
    have nextSize : T'.length<R := (namedClip T e i).trans_lt tFit
    have pBound := placementBound endFit newRoot
    have countData : (p=0 ∧ T'.length=0) ∨ (128 ≤ p ∧ w.mem (p+12)=T'.length) := by
      change NumericParsePass.spells L' ((entries (x'.map encode)).map Prod.snd) (T'.map ParseSymbol.letter) at spellNow
      have count := spellNow.length_eq
      cases h : x' with
      | none =>
        exact Or.inl ⟨by simpa [h,rootAt] using newRoot,by simpa [h,entries] using count.symm⟩
      | some y =>
        have placed : SignatureArena.placed B' R endAt w.mem p (encode y) := by simpa [h,rootAt] using newRoot
        have sequence : (encode y).raw.entries.length=T'.length := by simpa [h,entries] using count
        unfold SignatureArena.placed at placed
        have fields := placed.2.2.1 (⟨12,by decide⟩ : Fin 13)
        exact Or.inr ⟨placed.1,fields.trans ((cutCount _ _ _).trans sequence)⟩
    have make : NativeRawBasePublish.Input R endAt p T'.length w :=
      ⟨⟨by change 160<R;omega,endFit,pBound,nextSize⟩,⟨newTop,rfl⟩,countData⟩
    obtain ⟨d,pub,dTop,dRoot,dLength,di,doo,heapD⟩:=native_publish_raw_base_root.1 R endAt p T'.length w make
    have sameD (j : ℕ) (lo : 161≤j) : d.mem j=w.mem j := heapD j (by omega) (by simp [changed,header,directory];omega)
    have outRoot : rootAt B' R endAt d (d.mem directory) (x'.map encode) ∧ highAt d (d.mem directory) (x'.map encode) := by
      rw [dRoot]
      cases h : x' with
      | none => exact ⟨by simpa [h,rootAt] using newRoot,trivial⟩
      | some x =>
        have prior : placed B' R endAt w.mem p (encode x) := by simpa [h,rootAt] using newRoot
        have members : ∀j∈roots w.mem p (encode x),161≤j := by
          intro j member
          apply highTree
          simpa [SignatureProvenance.optional,h,p] using member
        obtain ⟨shape,carry⟩:=native_preserve_signature_heap_frame B' R endAt 161 B' endAt p w d (encode x)
          prior le_rfl le_rfl members (fun j floor _=>sameD j floor)
        exact ⟨shape,fun j atNode=>members j (carry ▸ atNode)⟩
    have untouched (j : ℕ) (floor : 128 ≤ j) (no : j∉changed) (apart : j<before ∨ endAt≤j) : d.mem j=u.mem j := by
      have offLeaf : j<before ∨ start≤j := by dsimp [endAt] at apart;omega
      have offSplice : j<start ∨ endAt≤j := by dsimp [start] at *;omega
      exact (heapD _ (by omega) no).trans ((heapW _ (highSpliceRegisters _ floor) offSplice).trans (heapV _ floor offLeaf))
    have dictPtr : d.mem (header+9)=u.mem 137 := untouched _ (by decide) (by decide) (Or.inl (by dsimp [before,header];omega))
    have newRadix : d.mem (header+10)=B' :=
      (untouched _ (by decide) (by decide) (Or.inl (by dsimp [before,header];omega))).trans made.radix
    have dict : rootAt B' R endAt d (d.mem (header+9)) ((e.dictionary t).map encode) ∧
        highAt d (d.mem (header+9)) ((e.dictionary t).map encode) := by
      rw [dictPtr]
      cases h : (e.dictionary t).map encode with
      | none =>
        exact ⟨by simpa only [h,rootAt] using made.dictionary,trivial⟩
      | some x =>
        have prior : placed B' R before u.mem (u.mem 137) x := by simpa only [h,rootAt] using made.dictionary
        have good : ∀j∈roots u.mem (u.mem 137) x,161≤j := by
          change ∀j∈roots u.mem (u.mem 137) x,160<j
          simpa only [h,highAt] using made.dictHigh
        obtain ⟨shape,keep⟩:=native_preserve_signature_heap_frame B' R before 161 B' endAt (u.mem 137) u d x prior
          le_rfl (by dsimp [before,start,endAt];omega) good
          (fun j low upper=>untouched j (by omega) (by simp [changed,header,directory];omega) (Or.inl upper))
        exact ⟨shape,fun j inNew=>good j (keep ▸ inNew)⟩
    have inverse : inverseAt rb d.mem L' := by
      intro j k hit
      exact (untouched _ (by omega) (by simp [changed,header,directory];omega) (Or.inr (by omega))).trans (made.inverse j k hit)
    have widths : widthPlane wb d.mem L' := by
      intro j k hit
      exact (untouched _ (by omega) (by simp [changed,header,directory];omega) (Or.inr (by omega))).trans (made.widths j k hit)
    have image : ResultImage R B endAt wb rb i id t L' e old T d :=
      ⟨dTop,dLength,newRadix,outRoot.1,outRoot.2,soundNow,spellNow,made.model,inverse,widths,dict.1,dict.2⟩
    change a ≤ duration t (old.map encode) e at ab
    change c ≤ spliceTicks old rep i e.oldLength at cb
    have ticks : a+(b+(c+5)) ≤ duration t (old.map encode) e+29+spliceTicks old rep i e.oldLength := by omega
    have use : endAt ≤ top+allocated t e+used e+spliceWords old rep i e.oldLength := by
      change m ≤ spliceWords old rep i e.oldLength at mb
      change n ≤ allocated t e at nb
      dsimp only [endAt,start,before]
      omega
    refine ⟨a+(b+(c+5)),endAt,id,d,L',ticks,use,?_,.seq enter (.seq build (.seq splice pub)),image,
      made.extendsNames,made.bound,di.trans (wi.trans (vi.trans ui)),doo.trans (wo.trans (vo.trans uo)),?_⟩
    · dsimp [endAt,start,before]
      omega
    intro j low safe d9 d10 wid raw arena midOff rowOff
    have during : j<before ∨ endAt≤j := by dsimp [before];omega
    have arena' : j<top ∨ top+n≤j := by dsimp [endAt,start,before] at *;omega
    exact (untouched _ low safe during).trans (made.heap j low (by simp [changed,header] at safe;tauto)
      d9 d10 wid raw arena' midOff rowOff)
  · exact ⟨native_canonical_base_edit_ingress.2,native_prepare_raw_base_replacement.2,native_ordered_sequence_splice.1.2,
      native_publish_raw_base_root.2⟩
