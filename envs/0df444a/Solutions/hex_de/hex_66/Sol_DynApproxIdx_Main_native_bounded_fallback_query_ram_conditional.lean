-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_query_ram_conditional
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T00:11:41.126236+00:00
-- url     : https://prove2.me/submissions/a8f63a24-4c4a-4508-b21d-328e591d5be5

import Definitions.hex_5a.hex_5c.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAMConditional
import Theorems.hex_56.hex_63.Thm_DynApproxIdx_Main_native_bounded_fallback_query_input
import Theorems.hex_ee.hex_d2.Thm_DynApproxIdx_Main_native_empty_answer_skip
import Theorems.hex_38.hex_72.Thm_DynApproxIdx_Main_native_materialize_raw_text_snapshot
import Theorems.hex_81.hex_eb.Thm_DynApproxIdx_Main_native_exact_raw_query_search
import Theorems.hex_55.hex_76.Thm_DynApproxIdx_Main_exact_raw_query_answers

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeBoundedFallbackQueryRAMConditional
open DynApproxIdx.Main.NativeBoundedFallbackQueryRAMSafe (program fallbackTime)
open DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeRawSearch (Args answersFrom)
open DynApproxIdx.Main.NativeRawApproximatePath (Anchor)
open DynApproxIdx.Main.NativeRawApproximateStart (Ready)

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop := e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (hr : r<64) (hv : s.mem r=v) (bound : v<R) :
    val R s (reg r) v := ⟨hv,Or.inl hr,hv ▸ bound⟩
private theorem zeroVal {R} (s : NatState) (bound : 0<R) : val R s (0:Expr) 0 := ⟨rfl,bound⟩
private theorem noVal {R s a b av bv c d n t} (ha : val R s a av) (hb : val R s b bv)
    (ge : bv≤av) (run : BEval R d s n t) : BEval R (.ifLt a b c d) s (1+n) t :=
  .no ⟨ha.2,hb.2⟩ (ha.1 ▸ hb.1 ▸ ge) run

private theorem fallbackNatural {R B top root inv a b tmp k : ℕ} {x : Option SignatureArena.Bin}
    {names : List ParseSymbol} {P T : List ℕ} {κ : QKind} {s : NatState}
    (h : NativeSnapshotFallback.Input R B top root inv a b tmp k x names P T κ s) :
    ∃i d, i≤NativeRawSnapshot.work x T.length+NativeRawSearch.work P.length T.length k κ ∧
      BEval R NativeSnapshotFallback.program s i d ∧
      d.input=s.input ∧ d.output=s.output++answersFrom k P T κ 0 (T.length+1) := by
  obtain ⟨snapCost,v,snapLe,snapRun,textWords,vi,vo,snapFrame,sourceV⟩ :=
    native_materialize_raw_text_snapshot.1 R B top root inv b x names T s h.source
  have bLow : 128≤b := sourceV.imageLow
  have low16 : 16<b := by omega
  have low31 : 31<b := by omega
  have low37 : 37<b := by omega
  have bTmp : b≤tmp := Nat.le_trans (Nat.le_add_right b T.length) h.imageHigh
  have firstTmp : a+P.length≤tmp := Nat.le_trans h.firstHigh bTmp
  have anchor : Anchor R tmp a b P T (ShortWindow.canEdit κ) v := by
    have v16 : v.mem 16=a := by
      calc v.mem 16=s.mem 16 := snapFrame 16 (by decide) (Or.inl low16)
        _=a := h.patternBase
    have v31 : v.mem 31=(if ShortWindow.canEdit κ then 1 else 0) := by
      calc v.mem 31=s.mem 31 := snapFrame 31 (by decide) (Or.inl low31)
        _=if ShortWindow.canEdit κ then 1 else 0 := h.mode
    have patternV : wordsAt v.mem a P := by
      intro i hi
      have iBound : i<P.length := hi
      have aLow : 128≤a := h.firstLow
      have pBound : a+P.length≤b := h.firstHigh
      have notScratch : a+i∉NativeRawSnapshot.scratch := by
        simp [NativeRawSnapshot.scratch]
        omega
      have belowPattern : a+i<a+P.length := Nat.add_lt_add_left iBound a
      have belowImage : a+i<b := Nat.lt_of_lt_of_le belowPattern pBound
      have memEq := snapFrame (a+i) notScratch (Or.inl belowImage)
      rw [memEq]
      exact h.patternWords i hi
    refine ⟨v16,sourceV.image,v31,h.firstLow,sourceV.imageLow,firstTmp,h.imageHigh,
      h.patternLetters,sourceV.letters,patternV,textWords⟩
  have ready : Ready R tmp a b P T (ShortWindow.canEdit κ) v := ⟨anchor,by
    calc v.mem 37=s.mem 37 := snapFrame 37 (by decide) (Or.inl low37)
      _=tmp := h.temp⟩
  have v0 : v.mem 0=s.mem 0 := snapFrame 0 (by decide) (Or.inl (by omega))
  have v1 : v.mem 1=s.mem 1 := snapFrame 1 (by decide) (Or.inl (by omega))
  have v2 : v.mem 2=s.mem 2 := snapFrame 2 (by decide) (Or.inl (by omega))
  have v4 : v.mem 4=s.mem 4 := snapFrame 4 (by decide) (Or.inl (by omega))
  have argsV : Args v k P.length T.length (reportingKind κ) := by
    rcases h.args with ⟨credit,pattern,text,report⟩
    exact ⟨(v0.trans credit), (v1.trans pattern), (v2.trans text), (v4.trans report)⟩
  have tmpLow : 128≤tmp := Nat.le_trans sourceV.imageLow
    (Nat.le_trans (Nat.le_add_right b T.length) h.imageHigh)
  obtain ⟨searchCost,d,searchLe,searchRun,di,doo,searchFrame,readyD⟩ :=
    native_exact_raw_query_search.1.1 R tmp a b k P T κ v tmpLow h.workspace h.creditFit h.scriptFit
      ready argsV
  refine ⟨snapCost+searchCost,d,?_,?_,di.trans vi,?_⟩
  · exact Nat.add_le_add snapLe searchLe
  · simpa [NativeSnapshotFallback.program] using (.seq snapRun searchRun)
  · calc d.output=v.output++answersFrom k P T κ 0 (T.length+1) := doo
      _=s.output++answersFrom k P T κ 0 (T.length+1) := by rw [vo]

theorem solution : NativeBoundedFallbackQueryRAMConditional.Spec := by
  constructor
  · intro R frame B top root inv a b tmp k x names P T tail κ s input
    obtain ⟨read,snapshot⟩ := input
    have wideR : 64<R := by rcases read.frameBounds with ⟨_,h⟩; omega
    obtain ⟨ingressCost,u,ingressBound,ingressRun,inputU,outputU,branch⟩ :=
      native_bounded_fallback_query_input.1 R frame a b tmp root inv k T.length κ P tail s read
    rcases branch with ⟨long,flag⟩ | ⟨short,flag,args,d16,d17,d37,d40,d48,d31,words,preserve⟩
    ·
      have kBound : k<R := read.values k (by simp)
      obtain ⟨v,skip,empty,identity⟩ := native_empty_answer_skip.1 R T.length k P T κ u
        ⟨⟨wideR,rfl,kBound⟩,flag,long⟩
      have run : BEval R (program frame) s (ingressCost+1) v := by
        simpa [program] using (.seq ingressRun skip)
      refine ⟨ingressCost+1,v,[],?_,run,empty,?_,?_,Or.inl ⟨long,by rfl⟩⟩
      · simp [fallbackTime]; omega
      · simpa [identity] using inputU
      · simpa [identity,outputU]
    · have preservedFrame : ∀j,128≤j → (j<a ∨ a+P.length≤j) → u.mem j=s.mem j := by
        intro j lo outside
        have notScratch : j∉NativeBoundedFallbackQueryInput.scratch := by
          intro h
          simp [NativeBoundedFallbackQueryInput.scratch,NativeFallbackQueryInput.scratch,
            NativeDrainPatternInput.scratch] at h
          omega
        exact preserve j notScratch outside
      have snapInput := snapshot u args d16 d17 d37 d40 d48 d31 words preservedFrame short
      obtain ⟨q,v,qBound,queryRun,queryIn,queryOut⟩ := fallbackNatural snapInput
      have argFlag : u.mem 58=0 := flag
      have zeroSmall : val R u (0:Expr) 0 := zeroVal u (by omega)
      have regSmall : val R u (reg 58) 0 := regVal u 58 0 (by decide) argFlag (by omega)
      have wrapped : BEval R NativeEmptyAnswerSkip.program u (1+q) v :=
        noVal zeroSmall regSmall (by omega) queryRun
      have run : BEval R (program frame) s (ingressCost+(1+q)) v := by
        simpa [program] using (.seq ingressRun wrapped)
      refine ⟨ingressCost+(1+q),v,answersFrom k P T κ 0 (T.length+1),?_,run,
        exact_raw_query_answers.2 k P T κ,?_,?_,Or.inr ⟨short,rfl⟩⟩
      · simp [fallbackTime]
        omega
      · exact queryIn.trans inputU
      · calc v.output=u.output++answersFrom k P T κ 0 (T.length+1) := queryOut
          _=s.output++answersFrom k P T κ 0 (T.length+1) := by rw [outputU]
  · intro frame
    constructor
    · exact native_bounded_fallback_query_input.2 frame
    · exact native_empty_answer_skip.2
