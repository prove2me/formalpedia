-- Prove2me | solution 1 for DynApproxIdx.Main.native_sort_terminal_catalog_references
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:41:13.13824+00:00
-- url     : https://prove2.me/submissions/ba9fa3b7-abf5-4841-bf02-e25dd6a431b3

import Definitions.hex_a8.hex_37.Def_DynApproxIdx_Main_NativeSortCatalog
import Theorems.hex_4c.hex_2e.Thm_DynApproxIdx_Main_native_merge_pass_catalog_references
open DynBrooks DynApproxIdx.Main RangeTree.RAM NativeNumericFormation NativeMergeCatalog NativeCatalogSortPass NativeSortCatalog
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 4200000

private theorem mergeSorted (m : Model) (xs ys : List ℕ) (x : ordered m xs) (y : ordered m ys) : ordered m (m.merge xs ys) := by
  have t (a b c : ℕ) : decide (m.key a ≤ m.key b)=true → decide (m.key b ≤ m.key c)=true → decide (m.key a ≤ m.key c)=true := by
    simp only [decide_eq_true_eq];exact le_trans
  have tot (a b : ℕ) : (decide (m.key a ≤ m.key b) || decide (m.key b ≤ m.key a))=true := by
    simp only [Bool.or_eq_true,decide_eq_true_eq];exact le_total ..
  have q := List.pairwise_merge t tot xs ys
    (by simpa only [ordered,decide_eq_true_eq] using x) (by simpa only [ordered,decide_eq_true_eq] using y)
  simpa only [ordered,Model.merge,decide_eq_true_eq] using q

private theorem unitRuns (m : Model) (xs : List ℕ) : Runs m 1 xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih=>exact .more [x] xs rfl (by simp [ordered]) ih

private theorem extract (m : Model) (w : ℕ) (xs : List ℕ) (h : Runs m w xs) : ordered m (xs.take w) ∧ Runs m w (xs.drop w) := by
  cases h with
  | nil => simpa [ordered] using (Runs.nil : Runs m w [])
  | last a le sorted =>
    rw [List.take_of_length_le le,List.drop_eq_nil_of_le le]
    exact ⟨sorted,.nil⟩
  | more a tail width sorted runs =>
    have t : (a++tail).take w=a := by rw [←width,List.take_left]
    have d : (a++tail).drop w=tail := by rw [←width,List.drop_left]
    rw [t,d];exact ⟨sorted,runs⟩

private theorem doubled (m : Model) (w : ℕ) (xs : List ℕ) (wpos : 0 < w) (h : Runs m w xs) :
    Runs m (2*w) (paired m w xs) := by
  by_cases nz : 0 < xs.length
  · let A:=xs.take w
    let B:=(xs.drop w).take w
    let C:=xs.drop (2*w)
    obtain ⟨left,tail⟩:=extract m w xs h
    obtain ⟨right,remain⟩:=extract m w (xs.drop w) tail
    rw [List.drop_drop,←two_mul] at remain
    have result : paired m w xs=m.merge A B++paired m w C := by rw [paired,dif_pos ⟨wpos,nz⟩]
    have lengths : (m.merge A B).length=min (2*w) xs.length := by
      simp only [Model.merge,List.length_merge,List.length_take,List.length_drop,A,B];omega
    have sorted := mergeSorted m A B left right
    rw [result]
    by_cases small : xs.length ≤ 2*w
    · have eq : C=[] := List.drop_eq_nil_of_le small
      have zero : paired m w C=[] := by rw [eq,paired];simp
      rw [zero,List.append_nil]
      exact .last _ (by rw [lengths];omega) sorted
    · exact .more _ _ (by rw [lengths,Nat.min_eq_left (by omega)]) sorted (doubled m w C wpos remain)
  · have eq : xs=[] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    rw [paired]
    simpa using (Runs.nil : Runs m (2*w) [])
termination_by xs.length
decreasing_by simp only [List.length_drop];omega

private theorem finalOrder (m : Model) (w : ℕ) (xs : List ℕ) (h : Runs m w xs) (enough : xs.length ≤ w) : ordered m xs := by
  cases h with
  | nil => simp [ordered]
  | last a b c => exact c
  | more a t size sorted _ =>
    have zero : t=[] := List.length_eq_zero_iff.mp (by simp at enough;omega)
    simpa [zero] using sorted

private theorem keep (s : NatState) (p v j : ℕ) (h : j≠p) : (s.put p v).mem j=s.mem j := by
  simp [NatState.put,Function.update_of_ne h]
private theorem atReg {R r v : ℕ} (s : NatState) (lo : r < 64) (fit : v < R) (eq : s.mem r=v) : (reg r).small R s.mem :=
  ⟨.inl lo,eq.trans_lt fit⟩
private theorem setVal {R r v : ℕ} {e : Expr} (s : NatState) (h : e.small R s.mem) (eq : e.eval s.mem=v) :
    BEval R (.set r e) s 1 (s.put r v) := by rw [←eq];exact .set h
private theorem loadSlot (m : Model) (j w : ℕ) (s : NatState) (lo : 128 ≤ m.g) (space : m.g+18 < m.R)
    (idx : j < 18) (gp : s.mem 6=m.g) (word : s.mem (m.g+j)=w) (fit : w < m.R) :
    (NativeRopePrefix.value j).small m.R s.mem ∧ (NativeRopePrefix.value j).eval s.mem=w := by
  have p : (NativeRopePrefix.slot j).eval s.mem=m.g+j := by change s.mem 6+j=m.g+j;rw [gp]
  refine ⟨⟨⟨atReg s (by decide) (by omega) gp,by change j < m.R;omega⟩,?_,?_⟩,?_⟩
  · rw [p];exact .inr (by omega)
  · rw [p,word];exact fit
  · change s.mem ((NativeRopePrefix.slot j).eval s.mem)=w;rw [p,word]
private theorem saveSlot (m : Model) (j w : ℕ) (e : Expr) (s : NatState) (lo : 128 ≤ m.g) (space : m.g+18 < m.R)
    (idx : j < 18) (gp : s.mem 6=m.g) (small : e.small m.R s.mem) (value : e.eval s.mem=w) :
    BEval m.R (NativeRopePrefix.put j e) s 1 (s.put (m.g+j) w) := by
  have p : (NativeRopePrefix.slot j).eval s.mem=m.g+j := by change s.mem 6+j=m.g+j;rw [gp]
  have cap : (NativeRopePrefix.slot j).small m.R s.mem := ⟨atReg s (by decide) (by omega) gp,by change j < m.R;omega⟩
  have outside : Outside 64 ((NativeRopePrefix.slot j).eval s.mem) := by rw [p];exact .inr (by omega)
  unfold NativeRopePrefix.put
  rw [←p,←value];exact .store cap outside small

private theorem keepLayout (m : Model) (src dst n : ℕ) (h : Fit m src dst n) : Fit m dst src n := by
  unfold Fit at h ⊢
  tauto

private theorem arrayFrame {p : ℕ} {a : List ℕ} {s d : NatState} (h : wordsAt s.mem p a)
    (f : ∀j,p ≤ j → j < p+a.length → d.mem j=s.mem j) : wordsAt d.mem p a := by
  intro i hi;exact (f _ (by omega) (by omega)).trans (h i hi)

private theorem writeInitial (m : Model) (src dst n : ℕ) (s : NatState) (stable : Stable m) (fit : Fit m src dst n)
    (r : NativeSortCatalog.Ready m src dst n s) :
    ∃ d,BEval m.R initial s 1 d ∧ NativeSortCatalog.Ready m src dst n d ∧ d.mem (m.g+16)=1 ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,j≠m.g+16 → d.mem j=s.mem j := by
  obtain ⟨floor,space,_,_,_,_,_,_,_,_,_,fields,_,_⟩:=fit
  obtain ⟨ok,g,sr,dt,nn⟩:=r
  let d:=s.put (m.g+16) 1
  have run : BEval m.R initial s 1 d := saveSlot m 16 1 1 s floor space (by decide) g (by change 1 < m.R;omega) rfl
  have df (j : ℕ) (h : j≠m.g+16) : d.mem j=s.mem j := keep _ _ _ _ h
  have c : NativeCatalogSortPass.control m (m.g+16) := by unfold NativeCatalogSortPass.control;omega
  have good : m.valid d := stable s _ _ ok (.inr (.inr (.inr (fields _ c).2)))
  refine ⟨d,run,⟨good,(df _ (by omega)).trans g,(df _ (by omega)).trans sr,(df _ (by omega)).trans dt,(df _ (by omega)).trans nn⟩,?_,rfl,rfl,df⟩
  simp [d,NatState.put]

private theorem writeOffset (m : Model) (src dst n w : ℕ) (s : NatState) (stable : Stable m) (fit : Fit m src dst n)
    (r : NativeSortCatalog.Ready m src dst n s) (w0 : s.mem (m.g+16)=w) :
    ∃ d,BEval m.R (NativeRopePrefix.put 17 0) s 1 d ∧ NativeCatalogSortPass.Ready m src dst n w 0 d ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,j≠m.g+17 → d.mem j=s.mem j := by
  obtain ⟨floor,space,_,_,_,_,_,_,_,_,_,fields,_,_⟩:=fit
  obtain ⟨ok,g,sr,dt,nn⟩:=r
  let d:=s.put (m.g+17) 0
  have run : BEval m.R (NativeRopePrefix.put 17 0) s 1 d := saveSlot m 17 0 0 s floor space (by decide) g (by change 0 < m.R;omega) rfl
  have df (j : ℕ) (h : j≠m.g+17) : d.mem j=s.mem j := keep _ _ _ _ h
  have c : NativeCatalogSortPass.control m (m.g+17) := by unfold NativeCatalogSortPass.control;omega
  have good : m.valid d := stable s _ _ ok (.inr (.inr (.inr (fields _ c).2)))
  exact ⟨d,run,⟨good,(df _ (by omega)).trans g,(df _ (by omega)).trans sr,(df _ (by omega)).trans dt,(df _ (by omega)).trans nn,
    (df _ (by omega)).trans w0,by simp [d,NatState.put]⟩,rfl,rfl,df⟩

private theorem switch (m : Model) (src dst n w : ℕ) (s : NatState) (stable : Stable m) (fit : Fit m src dst n)
    (r : NativeSortCatalog.Ready m src dst n s) (w0 : s.mem (m.g+16)=w) (width : w < m.R) :
    ∃ d,BEval m.R swap s 4 d ∧ NativeSortCatalog.Ready m dst src n d ∧ d.mem (m.g+16)=2*w ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,128 ≤ j → ¬NativeCatalogSortPass.control m j → d.mem j=s.mem j := by
  obtain ⟨floor,space,_,_,sFit,dFit,_,_,_,_,_,fields,_,_⟩:=fit
  obtain ⟨ok,g,sr,dt,nn⟩:=r
  let a:=s.put 60 src
  let b:=a.put (m.g+13) dst
  let c:=b.put (m.g+14) src
  let d:=c.put (m.g+16) (2*w)
  have t0 : BEval m.R (.set 60 NativeCatalogSortPass.source) s 1 a :=
    let v:=loadSlot m 13 src s floor space (by decide) g sr (by omega)
    setVal s v.1 v.2
  have ag : a.mem 6=m.g := g
  have atgt : a.mem (m.g+14)=dst := (keep _ _ _ _ (by omega)).trans dt
  have arg := loadSlot m 14 dst a floor space (by decide) ag atgt (by omega)
  have t1 : BEval m.R (NativeRopePrefix.put 13 NativeCatalogSortPass.target) a 1 b :=
    saveSlot m 13 dst _ a floor space (by decide) ag arg.1 arg.2
  have tmp : b.mem 60=src := (keep _ _ _ _ (by omega)).trans (by simp [a,NatState.put])
  have bg : b.mem 6=m.g := (keep _ _ _ _ (by omega)).trans ag
  have t2 : BEval m.R (NativeRopePrefix.put 14 (reg 60)) b 1 c :=
    saveSlot m 14 src _ b floor space (by decide) bg (atReg b (by decide) (by omega) tmp) tmp
  have cg : c.mem 6=m.g := (keep _ _ _ _ (by omega)).trans bg
  have cw : c.mem (m.g+16)=w := (keep _ _ _ _ (by omega)).trans ((keep _ _ _ _ (by omega)).trans ((keep _ _ _ _ (by omega)).trans w0))
  have raw := loadSlot m 16 w c floor space (by decide) cg cw width
  have t3 : BEval m.R (NativeRopePrefix.put 16 (2*widthInput)) c 1 d :=
    saveSlot m 16 (2*w) _ c floor space (by decide) cg ⟨by change 2 < m.R;omega,raw.1⟩
      (congrArg (2*·) raw.2)
  have av : m.valid a := stable s _ _ ok (.inl rfl)
  have cell (j : ℕ) (h : 12 ≤ j ∧ j < 18) : m.writable (m.g+j) := fields _ ⟨by omega,by omega⟩ |>.2
  have bv : m.valid b := stable a _ _ av (.inr (.inr (.inr (cell 13 (by decide)))))
  have cv : m.valid c := stable b _ _ bv (.inr (.inr (.inr (cell 14 (by decide)))))
  have valid : m.valid d := stable c _ _ cv (.inr (.inr (.inr (cell 16 (by decide)))))
  refine ⟨d,.seq t0 (.seq t1 (.seq t2 (.seq t3 (.skip _)))),⟨valid,(keep _ _ _ _ (by omega)).trans cg,?_,?_,?_⟩,?_,rfl,rfl,?_⟩
  · rw [keep c _ _ (m.g+13) (by omega),keep b _ _ (m.g+13) (by omega)];simp [b,NatState.put]
  · rw [keep c _ _ (m.g+14) (by omega)];simp [c,NatState.put]
  · exact (keep _ _ _ _ (by omega)).trans ((keep _ _ _ _ (by omega)).trans ((keep _ _ _ _ (by omega)).trans ((keep _ _ _ _ (by omega)).trans nn)))
  · simp [d,NatState.put]
  · intro j low safe
    have no13 : j≠m.g+13 := fun eq=>safe (eq ▸ ⟨by omega,by omega⟩)
    have no14 : j≠m.g+14 := fun eq=>safe (eq ▸ ⟨by omega,by omega⟩)
    have no16 : j≠m.g+16 := fun eq=>safe (eq ▸ ⟨by omega,by omega⟩)
    exact (keep _ _ _ _ no16).trans ((keep _ _ _ _ no14).trans ((keep _ _ _ _ no13).trans (keep _ _ _ _ (by omega))))

private theorem runSort (m : Model) (src dst n level w : ℕ) (xs : List ℕ) (s : NatState) (stable : Stable m) (oracle : Oracle m)
    (layout : Fit m src dst n) (wordCap : 2*(n+1) < m.R) (len : xs.length=n) (wp : w=2^level) (wf : w < m.R)
    (r : NativeSortCatalog.Ready m src dst n s) (w0 : s.mem (m.g+16)=w) (arr : wordsAt s.mem src xs)
    (inputFit : ∀j∈xs,j < m.R) (groups : Runs m w xs) :
    ∃ (cost base : ℕ) (d : NatState) (out : List ℕ),cost ≤ 1+Rate m n*(Nat.clog 2 (max 1 n)-level) ∧
      BEval m.R (NativeSortCatalog.loop m.compare) s cost d ∧ (base=src ∨ base=dst) ∧ d.mem (m.g+13)=base ∧
      d.mem 6=m.g ∧ m.valid d ∧ out.Perm xs ∧ ordered m out ∧ wordsAt d.mem base out ∧ d.input=s.input ∧ d.output=s.output ∧ frame m src dst n s d := by
  have light := layout
  obtain ⟨floor,space,slo,dlo,sR,_,_,ssep,dsep,hs,hd,_,_,_⟩:=light
  have g : s.mem 6=m.g := r.2.1
  have nr : s.mem (m.g+15)=n := r.2.2.2.2
  obtain ⟨ws,wv⟩:=loadSlot m 16 w s floor space (by decide) g w0 wf
  obtain ⟨ns,nv⟩:=loadSlot m 15 n s floor space (by decide) g nr (by omega)
  by_cases live : w < n
  · have wPos : 0 < w := wp.symm ▸ (show 0 < 2^level by exact Nat.two_pow_pos _)
    have stepIndex : level < Nat.clog 2 (max 1 n) := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
      (by rw [←wp];exact live.trans_le (le_max_right ..))
    obtain ⟨u,prep,uReady,ui,uo,uf⟩:=writeOffset m src dst n w s stable layout r w0
    have input : wordsAt u.mem (src+0) xs := by
      simpa only [Nat.add_zero] using arrayFrame arr (fun j lo hi=>uf j (by omega))
    obtain ⟨k,endPos,v,kt,run,_,vReady,vOut,vi,vo,vf⟩:=native_merge_pass_catalog_references.1 m src dst n w 0 xs u stable oracle layout wPos
      (by omega) (by omega) (by simpa using len) uReady input inputFit
    have vBase : NativeSortCatalog.Ready m src dst n v := ⟨vReady.1,vReady.2.1,vReady.2.2.1,vReady.2.2.2.1,vReady.2.2.2.2.1⟩
    obtain ⟨b,rotate,bReady,bWidth,bi,bo,bf⟩:=switch m src dst n w v stable layout vBase vReady.2.2.2.2.2.1 wf
    let us:=paired m w xs
    have perm : us.Perm xs := native_merge_pass_catalog_references.2.2 m w xs
    have usLen : us.length=n := perm.length_eq.trans len
    have usFit : ∀j∈us,j < m.R := fun j h=>inputFit j (perm.mem_iff.mp h)
    have input' : wordsAt b.mem dst us := by
      have stored : wordsAt v.mem dst us := by simpa only [Nat.add_zero] using vOut
      exact arrayFrame stored (fun j low high=>bf j (by omega) (by
        intro h;obtain ⟨a,b⟩:=h;omega))
    have nextWidth : 2*w=2^(level+1) := by rw [wp,pow_succ];omega
    obtain ⟨time,base,d,out,dt,rec,where_,p,gp,valid,perm',sorted,result,di,doo,df⟩:=runSort m dst src n (level+1) (2*w) us b stable oracle
      (keepLayout m src dst n layout) wordCap usLen nextWidth (by omega) bReady bWidth input' usFit (doubled m w xs wPos groups)
    have actual : BEval m.R (NativeSortCatalog.step m.compare) s ((1+k)+4) b := .seq (.seq prep run) rotate
    have count : Nat.clog 2 (max 1 n)-level=Nat.clog 2 (max 1 n)-(level+1)+1 := by omega
    have timeFit : 1+((1+k)+4)+time ≤ 1+Rate m n*(Nat.clog 2 (max 1 n)-level) := by
      have work : 1+((1+k)+4) ≤ Rate m n := by unfold Rate;rw [len] at kt;omega
      calc
        _ ≤ Rate m n+time := Nat.add_le_add_right work _
        _ ≤ Rate m n+(1+Rate m n*(Nat.clog 2 (max 1 n)-(level+1))) := Nat.add_le_add_left dt _
        _ = _ := by rw [count,Nat.mul_add,Nat.mul_one];omega
    refine ⟨1+((1+k)+4)+time,base,d,out,timeFit,.more ⟨ws,ns⟩ ?_ actual rec,where_.elim Or.inr Or.inl,p,gp,valid,perm'.trans perm,sorted,result,
      di.trans (bi.trans (vi.trans ui)),doo.trans (bo.trans (vo.trans uo)),?_⟩
    · change (NativeRopePrefix.value 16).eval s.mem < (NativeRopePrefix.value 15).eval s.mem
      rw [wv,nv];exact live
    · intro j held lo outsideW outsideS outsideD
      have skip : j≠m.g+17 := fun eq=>outsideW (eq ▸ ⟨by omega,by omega⟩)
      have outside : outside (dst+0) xs.length j := by simpa [len] using outsideD
      exact (df _ held lo outsideW outsideD outsideS).trans ((bf _ lo outsideW).trans ((vf _ held lo outsideW outside).trans (uf _ skip)))
  · have stop : BEval m.R (NativeSortCatalog.loop m.compare) s 1 s := .stop ⟨ws,ns⟩ (by
      change (NativeRopePrefix.value 15).eval s.mem ≤ (NativeRopePrefix.value 16).eval s.mem
      rw [nv,wv];omega)
    exact ⟨1,src,s,xs,by omega,stop,.inl rfl,r.2.2.1,g,r.1,.refl _,finalOrder m w xs groups (by omega),arr,rfl,rfl,fun _ _ _ _ _ _=>rfl⟩
termination_by Nat.clog 2 (max 1 n)-level
decreasing_by omega

theorem solution : NativeSortCatalog.Spec := by
  refine ⟨?_,?_,doubled⟩
  · intro m src dst xs s stable oracle layout bound ready arr values
    obtain ⟨u,prep,r,w,ui,uo,uf⟩:=writeInitial m src dst xs.length s stable layout ready
    have keepM (j : ℕ) (lo : src ≤ j) (hi : j < src+xs.length) : u.mem j=s.mem j := by
      have disj:=layout.2.2.2.2.2.2.2.1
      exact uf j (by omega)
    obtain ⟨k,base,d,out,kt,run,rbase,at_,gp,valid,perm,sorted,output,di,doo,df⟩:=runSort m src dst xs.length 0 1 xs u stable oracle layout bound
      rfl rfl (by omega) r w (arrayFrame arr keepM) values (unitRuns m xs)
    have t : k ≤ 1+Rate m xs.length*Nat.clog 2 (max 1 xs.length) := by simpa using kt
    refine ⟨1+k,base,d,out,by omega,.seq prep run,rbase,at_,gp,valid,perm,sorted,output,di.trans ui,doo.trans uo,?_⟩
    intro j h lo ctrl a b
    exact (df j h lo ctrl a b).trans (uf j (fun eq=>ctrl (eq ▸ ⟨by omega,by omega⟩)))
  · intro cmp room
    have passRoom := native_merge_pass_catalog_references.2.1 cmp room
    dsimp only [NativeSortCatalog.program,NativeSortCatalog.initial,NativeSortCatalog.loop,NativeSortCatalog.step,swap,
      NativeCatalogSortPass.source,NativeCatalogSortPass.target,widthInput,lengthInput,NativeRopePrefix.put,NativeRopePrefix.slot,NativeRopePrefix.value,
      cmds,List.foldr_nil,List.foldr_cons,Cmd.room,Expr.need]
    repeat' first | exact passRoom | apply And.intro | exact True.intro | decide
