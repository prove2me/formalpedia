-- Prove2me | solution 1 for DynApproxIdx.Main.native_install_stably_sorted_terminal_at_offset
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:40:24.422138+00:00
-- url     : https://prove2.me/submissions/db8fabd7-9d04-4a30-8fa5-ad5b8a331062

import Definitions.hex_ab.hex_67.Def_DynApproxIdx_Main_NativeStableTerminalOffset
import Theorems.hex_bd.hex_36.Thm_DynApproxIdx_Main_native_stable_sort_catalog_references
import Theorems.hex_a7.hex_90.Thm_DynApproxIdx_Main_native_publish_errata_catalog_at_offset
open DynBrooks DynApproxIdx.Main RangeTree.RAM NativeNumericFormation NativeMergeCatalog NativeCatalogSortPass NativeSortAndInstallTerminal
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 3200000

private theorem keep (s : NatState) (p v j : ℕ) (h : j≠p) : (s.put p v).mem j=s.mem j := by
  simp [NatState.put,Function.update_of_ne h]
private theorem atReg {R r v : ℕ} (s : NatState) (lo : r < 64) (fit : v < R) (eq : s.mem r=v) : (reg r).small R s.mem :=
  ⟨.inl lo,eq.trans_lt fit⟩
private theorem setVal {R r v : ℕ} {e : Expr} (s : NatState) (h : e.small R s.mem) (eq : e.eval s.mem=v) :
    BEval R (.set r e) s 1 (s.put r v) := by rw [←eq];exact .set h

private theorem readHeader (m : Model) (regs : List (ℕ×ℕ)) (s : NatState) (stable : Stable m) (glo : 128 ≤ m.g) (gf : m.g+24 < m.R)
    (valid : m.valid s) (gp : s.mem 6=m.g) (nodup : (regs.map Prod.fst).Nodup)
    (bounds : ∀j∈regs,j.1 < 64 ∧ j.1≠6 ∧ j.2 < 24 ∧ m.writable j.1 ∧ s.mem (m.g+j.2) < m.R) :
    ∃ d,BEval m.R (loads regs) s regs.length d ∧ m.valid d ∧ (∀j∈regs,d.mem j.1=s.mem (m.g+j.2)) ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,j∉regs.map Prod.fst → d.mem j=s.mem j := by
  induction regs generalizing s with
  | nil => exact ⟨s,.skip _,valid,by simp,rfl,rfl,fun _ _=>rfl⟩
  | cons j regs ih =>
    obtain ⟨r,i⟩:=j
    have bound := bounds (r,i) (List.mem_cons_self)
    let x:=s.mem (m.g+i)
    let a:=s.put r x
    have p : (NativeRopePrefix.slot i).eval s.mem=m.g+i := by change s.mem 6+i=m.g+i;rw [gp]
    have small : (NativeRopePrefix.value i).small m.R s.mem := by
      refine ⟨⟨atReg s (by decide) (by omega) gp,by change i < m.R;have z:=bound.2.2.1;omega⟩,?_,?_⟩
      · rw [p];exact .inr (by omega)
      · rw [p];exact bound.2.2.2.2
    have run : BEval m.R (.set r (NativeRopePrefix.value i)) s 1 a := setVal s small (by change s.mem ((NativeRopePrefix.slot i).eval s.mem)=x;rw [p])
    have next : m.valid a := stable s _ _ valid (.inr (.inr (.inr bound.2.2.2.1)))
    obtain ⟨rFresh,tail⟩:=List.nodup_cons.mp nodup
    have aFrame (j : ℕ) (h : 128 ≤ j) : a.mem j=s.mem j := keep _ _ _ _ (by have z:=bound.1;omega)
    have rest (j : ℕ×ℕ) (hj : j∈regs) : j.1 < 64 ∧ j.1≠6 ∧ j.2 < 24 ∧ m.writable j.1 ∧ a.mem (m.g+j.2) < m.R := by
      rw [aFrame _ (by omega)];exact bounds _ (List.mem_cons_of_mem _ hj)
    obtain ⟨d,work,dValid,output,di,doo,frame⟩:=ih a next ((keep _ _ _ _ bound.2.1.symm).trans gp) tail rest
    have all : BEval m.R (loads ((r,i)::regs)) s (1+regs.length) d := .seq run work
    refine ⟨d,by simpa [Nat.add_comm] using all,dValid,?_,di,doo,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact (frame r rFresh).trans (by simp [a,NatState.put,x])
      · exact (output j hj).trans (aFrame _ (by omega))
    · intro j ht
      simp only [List.map_cons,List.mem_cons,not_or] at ht
      exact (frame j ht.2).trans (keep _ _ _ _ ht.1)

private theorem readyHeader (m : Model) (a : Parameters) (base n : ℕ) (s : NatState) (stable : Stable m)
    (low : 128 ≤ m.g) (cap : m.g+24 < m.R) (baseFit : base < m.R) (table : Table m a n s)
    (fits : ∀v∈a.header n,v < m.R) (write : ∀v∈fields,m.writable v.1) (valid : m.valid s) (gp : s.mem 6=m.g)
    (base0 : s.mem (m.g+13)=base) :
    ∃ d,BEval m.R NativeSortAndInstallTerminal.prepare s 7 d ∧ m.valid d ∧ Decoded a base n d ∧ d.input=s.input ∧ d.output=s.output ∧ d.mem 6=m.g ∧ ∀j,128 ≤ j → d.mem j=s.mem j := by
  have v0 : s.mem (m.g+18)=a.bank := by simpa [Nat.add_assoc,Parameters.header] using table 0 (by change 0 < 6;decide)
  have v1 : s.mem (m.g+19)=a.destination := table 1 (by change 1 < 6;decide)
  have v2 : s.mem (m.g+20)=a.arena := table 2 (by change 2 < 6;decide)
  have v3 : s.mem (m.g+21)=a.origin := table 3 (by change 3 < 6;decide)
  have v4 : s.mem (m.g+22)=a.side := table 4 (by change 4 < 6;decide)
  have v5 : s.mem (m.g+23)=n := table 5 (by change 5 < 6;decide)
  have capFields (j : ℕ×ℕ) (h : j∈fields) : j.1 < 64 ∧ j.1≠6 ∧ j.2 < 24 ∧ m.writable j.1 ∧ s.mem (m.g+j.2) < m.R := by
    have allow := write j h
    simp only [fields,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨by decide,by decide,by decide,allow,base0.symm ▸ baseFit⟩
    · exact ⟨by decide,by decide,by decide,allow,v0.symm ▸ fits _ (by simp [Parameters.header])⟩
    · exact ⟨by decide,by decide,by decide,allow,v1.symm ▸ fits _ (by simp [Parameters.header])⟩
    · exact ⟨by decide,by decide,by decide,allow,v2.symm ▸ fits _ (by simp [Parameters.header])⟩
    · exact ⟨by decide,by decide,by decide,allow,v3.symm ▸ fits _ (by simp [Parameters.header])⟩
    · exact ⟨by decide,by decide,by decide,allow,v4.symm ▸ fits _ (by simp [Parameters.header])⟩
    · exact ⟨by decide,by decide,by decide,allow,v5.symm ▸ fits _ (by simp [Parameters.header])⟩
  obtain ⟨d,run,good,output,di,doo,frame⟩:=readHeader m fields s stable low cap valid gp (by simp [fields]) capFields
  refine ⟨d,run,good,⟨(output (38,13) (by decide)).trans base0,(output (37,18) (by decide)).trans v0,
    (output (40,19) (by decide)).trans v1,(output (59,20) (by decide)).trans v2,(output (49,21) (by decide)).trans v3,
    (output (36,22) (by decide)).trans v4,(output (39,23) (by decide)).trans v5⟩,di,doo,(frame 6 (by simp [fields])).trans gp,?_⟩
  intro j hj
  apply frame
  simp [fields];omega

private theorem restoreFramePointer {R g frame : ℕ} (u : NatState) (glo : 128 ≤ g) (gfit : g+24 < R)
    (gp : u.mem 6=g) (stored : u.mem (g+24)=frame) (fit : frame < R) :
    ∃ d,BEval R NativeStableTerminalOffset.loadFrame u 1 d ∧ d.mem 63=frame ∧ d.input=u.input ∧ d.output=u.output ∧
      ∀ j,j≠63 → d.mem j=u.mem j := by
  let d:=u.put 63 frame
  have atSlot : (NativeRopePrefix.slot 24).eval u.mem=g+24 := by change u.mem 6+24=_;rw [gp]
  have get : (NativeRopePrefix.value 24).small R u.mem := by
    refine ⟨⟨atReg u (by decide) (by omega) gp,by change 24 < R;omega⟩,?_,?_⟩
    · rw [atSlot]
      exact Or.inr (by omega)
    · rwa [atSlot,stored]
  have run : BEval R NativeStableTerminalOffset.loadFrame u 1 d :=
    setVal _ get (by change u.mem ((NativeRopePrefix.slot 24).eval u.mem)=frame;rw [atSlot,stored])
  exact ⟨d,run,by simp [d,NatState.put],rfl,rfl,fun _ ne=>by simp [d,NatState.put,Function.update_of_ne ne]⟩

theorem solution : NativeStableTerminalOffset.Spec := by
  refine ⟨?_,?_⟩
  · intro back σ src dst frameBase m a prior xs decode s capEq stable oracle layout wid gFit frameFit ready words ids hdr frameAt frameHeld frameL frameR write fit hold dictionary construct
    obtain ⟨n,base,u,out,nt,run,where_,bank,gp,valid,perm,_,stableOrder,sortedWords,ui,uo,frames⟩:=native_stable_sort_catalog_references.1 m src dst xs s stable oracle layout wid
      ready words ids
    have glo := layout.1
    have baseFit : base < m.R := by
      rcases where_ with rfl|rfl
      · have a:=layout.2.2.2.2.1;omega
      · have a:=layout.2.2.2.2.2.1;omega
    have header : Table m a xs.length u := by
      intro i hi
      have bound : i < 6 := hi
      obtain ⟨held,left,right⟩:=hold (m.g+18+i) (by omega) (by omega)
      have controlled : ¬NativeCatalogSortPass.control m (m.g+18+i) := fun h=>by have x:=h.2;omega
      exact (frames _ held (by omega) controlled left right).trans (hdr i hi)
    obtain ⟨v,pick,validV,args,vi,vo,gV,frame⟩:=readyHeader m a base xs.length u stable glo gFit baseFit header fit write valid gp bank
    have destLo : 128 ≤ base := where_.elim (fun h=>h.symm ▸ layout.2.2.1) (fun h=>h.symm ▸ layout.2.2.2.1)
    have after : wordsAt v.mem base out := fun j hj=>(frame _ (by omega)).trans (sortedWords j hj)
    have frameU : u.mem (m.g+24)=frameBase := by
      have no : ¬NativeCatalogSortPass.control m (m.g+24) := fun h=>by have := h.2;omega
      exact (frames _ frameHeld (by omega) no frameL frameR).trans frameAt
    obtain ⟨w,init,frameW,wi,wo,keptW⟩:=restoreFramePointer v glo gFit gV ((frame _ (by omega)).trans frameU) frameFit
    have setup : Decoded a base xs.length w := by
      obtain ⟨a1,a2,a3,a4,a5,a6,a7⟩:=args
      exact ⟨(keptW _ (by decide)).trans a1,(keptW _ (by decide)).trans a2,(keptW _ (by decide)).trans a3,
        (keptW _ (by decide)).trans a4,(keptW _ (by decide)).trans a5,(keptW _ (by decide)).trans a6,(keptW _ (by decide)).trans a7⟩
    have refsW : wordsAt w.mem base out := fun j hj=>(keptW _ (by omega)).trans (after j hj)
    have active := construct base out w perm where_ frameW setup refsW
    obtain ⟨d,install,catalog,posts,cursor,baseD,di,doo,df⟩:=native_publish_errata_catalog_at_offset.1 back (cap σ)
      frameBase a.arena a.bank a.origin a.side a.domain base a.destination prior (out.map decode) w active
    let label := fun p : ℕ => ((decode p).owner,(decode p).key.text back)
    have order : NativeBuildTerminalCatalog.abstractEntries back (out.map decode) =
        (NativeBuildTerminalCatalog.abstractEntries back (xs.map decode)).mergeSort (fun x y=>x.2≤y.2) := by
      simp only [NativeBuildTerminalCatalog.abstractEntries,List.map_map,Function.comp_def]
      change out.map label=(xs.map label).mergeSort (fun x y=>decide (x.2≤y.2))
      rw [stableOrder]
      apply List.map_mergeSort
      intro i hi j hj
      change decide (m.key i ≤ m.key j) = decide ((decode i).key.text back ≤ (decode j).key.text back)
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,(dictionary _ hi).2,(dictionary _ hj).2]
    have body : BEval (cap σ) (NativeStableTerminalOffset.program m.compare) s (n+(7+(1+(14*(out.map decode).length+9)))) d := by
      rw [capEq] at run pick init
      exact .seq run (.seq pick (.seq init install))
    have lengthEq : (out.map decode).length=xs.length := by simpa using perm.length_eq
    refine ⟨_,d,out,?_,body,perm,stableOrder,order,catalog,posts,by simpa only [lengthEq] using cursor,baseD,
      di.trans (wi.trans (vi.trans ui)),doo.trans (wo.trans (vo.trans uo)),?_⟩
    · rw [lengthEq];omega
    · intro j low cursorNe hj controlled left right rows post
      have rows' : NativePublishTerminalCatalog.untouched a.arena a.bank a.destination (out.map decode).length j := by
        rw [lengthEq]
        exact rows
      exact (df j low cursorNe rows' post).trans
        ((keptW j (by omega)).trans ((frame j low).trans (frames j hj low controlled left right)))
  · intro cmp room
    have sort := native_stable_sort_catalog_references.2 cmp room
    have install := native_publish_errata_catalog_at_offset.2
    refine ⟨sort,?_,?_,install⟩
    · dsimp [NativeSortAndInstallTerminal.prepare,loads,fields,NativeRopePrefix.value,NativeRopePrefix.slot,Cmd.room,Expr.need]
      decide
    · dsimp [NativeStableTerminalOffset.loadFrame,NativeRopePrefix.value,NativeRopePrefix.slot,Cmd.room,Expr.need]
      decide
