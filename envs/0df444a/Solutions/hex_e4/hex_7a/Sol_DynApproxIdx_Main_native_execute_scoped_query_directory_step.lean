-- Prove2me | solution 1 for DynApproxIdx.Main.native_execute_scoped_query_directory_step
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T08:02:51.937523+00:00
-- url     : https://prove2.me/submissions/4727baac-63c3-42c0-af91-7fc73ef71b96

import Definitions.hex_16.hex_fd.Def_DynApproxIdx_Main_NativeScopedQueryDirectoryStep
import Theorems.hex_15.hex_33.Thm_DynApproxIdx_Main_native_bind_separated_query_side_planes
import Theorems.hex_cb.hex_78.Thm_DynApproxIdx_Main_native_publish_scoped_query_layer
import Theorems.hex_0c.hex_92.Thm_DynApproxIdx_Main_native_publish_framed_query_layer
import Theorems.hex_77.hex_be.Thm_DynApproxIdx_Main_native_advance_query_parse_level
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeFramedQueryDirectoryStep
open DynApproxIdx.Main.NativeScopedQueryDirectoryStep
open DynApproxIdx.Main.FixedScaleQueryArena (frame)
open DynApproxIdx.Main.NativeNumericFormation (Pass wordsAt)
open DynApproxIdx.Main.NativeRunAndPublishQueryLayer (turn)
open DynApproxIdx.Main.SignatureArena (observe)
set_option maxHeartbeats 2600000

private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code,Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem afterAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem consecutive {w : ℕ} (P : Program) (η : ℕ → BitVec w) (s : Config w) (i j : ℕ) :
    run P η s (i+j)=run P η (run P η s i) j := by
  rw [Nat.add_comm i j,run,Function.iterate_add_apply]
  rfl
private theorem observed {w : ℕ} (c : Config w) : Matches (observe c) (view c) :=
  ⟨fun _ _=>rfl,rfl,rfl⟩

private theorem wordsSame {m n : ℕ→ℕ} {a : ℕ} {xs : List ℕ}
    (atWords : wordsAt m a xs) (same : ∀j<xs.length,n (a+j)=m (a+j)) : wordsAt n a xs :=
  fun i hi=>(same i hi).trans (atWords i hi)

theorem solution : NativeScopedQueryDirectoryStep.Spec := by
  constructor
  · intro σ w U H N j depth rate pc mode η P c ready entry stored
    let f:=frame U H
    obtain ⟨big,capNames,jLive,hFit,fFit,depthFit,fAt,controlAt,wBind,wBump,prep⟩:=ready
    have low : 128 ≤ f := by
      unfold f FixedScaleQueryArena.frame FixedScaleQueryArena.limit
      omega
    unfold code at stored
    have bindCode := leftAt stored
    have middle := afterAt stored
    rw [blen] at middle
    have layerCode := leftAt middle
    have bumpCode := afterAt middle
    change At P (layerAt mode pc+(NativePublishFramedQueryLayer.code mode (layerAt mode pc)).length)
      (bump.emit.code (bumpAt mode pc)) at bumpCode
    rw [native_publish_framed_query_layer.2] at bumpCode
    obtain ⟨natU,bindEval,ctrl,sampler,relay,r59,r60,natIn,natOut,natHeap⟩:=
      native_bind_separated_query_side_planes.1 (cap σ) U H N j depth mode (observe c) big capNames
        (by omega) fFit depthFit fAt controlAt
    obtain ⟨a,aBound,aPC,aMatch,aEarly,aPeak⟩:=native_command_link (bind mode)
      (native_bind_separated_query_side_planes.2.1 mode) σ w wBind (observe c) natU 22 bindEval
      P η pc c entry bindCode (observed c)
    let u:=run P η c a
    have uCoin : u.coinPos=c.coinPos := (aPeak _ le_rfl).1
    have high (i : ℕ) (h : 128 ≤ i) : (observe u).mem i=natU.mem i := aMatch.mem i (.inr h)
    have layout : BoundLayout U H N j depth mode (observe c) (observe u) := by
      refine ⟨wordsSame ctrl (fun i _=>high _ (by omega)),wordsSame sampler (fun i _=>high _ (by omega)),
        wordsSame relay (fun i _=>high _ (by omega)),(aMatch.mem _ (.inl (by decide))).trans r59,
        (aMatch.mem _ (.inl (by decide))).trans r60,aMatch.input.trans natIn,aMatch.output.trans natOut,?_⟩
      intro i nReg nHeap region
      exact (aMatch.mem i region).trans (natHeap i nReg nHeap)
    obtain ⟨q,qReady,qRate⟩:=prep u layout uCoin
    obtain ⟨b,names,nodes,root,done,L',bBound,ext,len,model,spelled,atB,coins,measured,rootAt,perm,tmp,jAt,logAt,rowAt,
      r62,r63,r6,dict,data,width,r57,s58,s59,s60,frameLine,newFrame,bIn,bOut,bEarly,bPeak⟩:=
      native_publish_scoped_query_layer.1
        σ w q.top q.src q.last f N q.base q.cursor q.low q.work q.journal mode q.arena q.next q.width q.side q.names
          q.input q.sideSet q.ids q.table q.live q.planes q.permanent q.temporary u P η (layerAt mode pc)
          qReady.layer qReady.retain qReady.range qReady.capacity qReady.plan qReady.widthRegion qReady.earlierWidths
          qReady.lengths qReady.width aPC layerCode
    let v:=run P η u b
    have atCounter : (v.mem (f+24)).toNat=j := by
      rw [frameLine _ (by omega)]
      have keep : ¬NativeBindBridgedQueryLayout.writes f (f+24) := by
        unfold NativeBindBridgedQueryLayout.writes;omega
      change (observe u).mem (f+24)=j
      rw [layout.2.2.2.2.2.2.2 _ (by simp [NativeBindBridgedQueryLayout.writtenRegs,NativeBindBridgedQueryLayout.slots];omega)
        keep (.inr (by omega))]
      have cell := controlAt 0 (by change 0<5;decide)
      exact cell
    let natD:=(observe v).put (f+24) (j+1)
    have bumpEval := native_advance_query_parse_level.1 (cap σ) f j (observe v)
      low (by omega) (by omega) r63 atCounter
    obtain ⟨t,tBound,tPC,tMatch,tEarly,tPeak⟩:=native_command_link bump native_advance_query_parse_level.2
      σ w wBump (observe v) natD 1 bumpEval P η (bumpAt mode pc) v atB bumpCode (observed v)
    let d:=run P η v t
    have dRun : run P η c (a+b+t)=d := by rw [consecutive P η c (a+b) t,consecutive P η c a b]
    have unchanged (i : ℕ) (loc : Outside 64 i) (off : i≠f+24) : d.mem i=v.mem i :=
      BitVec.eq_of_toNat_eq ((tMatch.mem i loc).trans (by simp [natD,NatState.put,Function.update_of_ne off];rfl))
    refine ⟨a+b+t,u,v,q,names,nodes,root,done,L',?_,layout,uCoin,qReady,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · change b ≤ q.cost mode η u at bBound
      omega
    · exact ⟨ext,len,model,spelled,coins,measured,rootAt,perm,tmp,jAt,logAt,rowAt,r62,r63,r6,dict,data,width,r57,s58,s59,s60,frameLine,newFrame,bIn,bOut⟩
    · rw [dRun];exact tPC
    · rw [dRun]
      change (d.mem (f+24)).toNat=j+1
      exact (tMatch.mem _ (.inr (by omega))).trans (by simp [natD,NatState.put])
    · rw [dRun,unchanged 63 (.inl (by decide)) (by omega)]
      exact r63
    · rw [dRun];exact unchanged
    · rw [dRun];exact (tPeak _ le_rfl).1
    · rw [dRun]
      exact tMatch.input.trans (bIn.trans layout.2.2.2.2.2.1)
    · rw [dRun]
      exact tMatch.output.trans (bOut.trans layout.2.2.2.2.2.2.1)
    · intro i hi
      by_cases ha : i<a
      · exact (aEarly i ha).2.2
      · by_cases hb : i<a+b
        · rw [show i=a+(i-a) by omega,consecutive]
          exact bEarly _ (by omega)
        · rw [show i=a+b+(i-(a+b)) by omega,consecutive P η c (a+b),consecutive P η c a b]
          exact (tEarly _ (by omega)).2.2
    · intro i hi
      by_cases ha : i ≤ a
      · exact (aPeak _ ha).2.trans (add_le_add le_rfl (ENat.natCast_le_natCast.mpr (by omega)))
      · have au : usedCells u ≤ usedCells c+a := (aPeak _ le_rfl).2
        by_cases hb : i ≤ a+b
        · rw [show i=a+(i-a) by omega,consecutive]
          calc
            _ ≤ usedCells u+b := bPeak _ (by omega)
            _ ≤ (usedCells c+a)+b := add_le_add au le_rfl
            _ ≤ ((usedCells c+a)+b)+t := le_add_of_nonneg_right zero_le
            _ = usedCells c+(a+b+t) := by simp only [add_assoc]
        · rw [show i=a+b+(i-(a+b)) by omega,consecutive P η c (a+b),consecutive P η c a b]
          have cv : usedCells v ≤ (usedCells c+a)+b := (bPeak _ le_rfl).trans (add_le_add au le_rfl)
          calc
            _ ≤ usedCells v+(i-(a+b):ℕ) := (tPeak _ (by omega)).2
            _ ≤ ((usedCells c+a)+b)+t := add_le_add cv (ENat.natCast_le_natCast.mpr (by omega))
            _ = usedCells c+(a+b+t) := by simp only [add_assoc]
  · intro mode pc
    unfold code endAt bumpAt layerAt
    simp only [List.length_append,blen]
    have h := native_publish_framed_query_layer.2 mode (pc+(bind mode).emit.size)
    omega
