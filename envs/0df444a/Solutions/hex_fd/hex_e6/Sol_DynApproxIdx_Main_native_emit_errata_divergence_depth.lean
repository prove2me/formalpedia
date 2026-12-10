-- Prove2me | solution 1 for DynApproxIdx.Main.native_emit_errata_divergence_depth
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:48:41.991129+00:00
-- url     : https://prove2.me/submissions/62258fc1-d24d-46bd-beb7-f472db0e5222

import Definitions.hex_24.hex_59.Def_DynApproxIdx_Main_NativeErrataDepthTag
import Theorems.hex_b2.hex_c2.Thm_DynApproxIdx_Main_native_compare_static_catalog_keys
open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataDepthTag DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeRopePrefix (value slot)
open DynApproxIdx.Main.NativeLexCatalogOrder (Key writes)
open DynApproxIdx.Main.NativeFragmentSplit (emin)
open DynApproxIdx.Main.ErrataDivergence (lcp)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem stored {R g : ℕ} (s : NatState) (r v : ℕ) (r6 : s.mem 6=g) (rlo : 128 ≤ g)
    (room : g+r < R) (hit : s.mem (g+r)=v) (fit : v < R) :
    val R s (value r) v := by
  have addr : (slot r).eval s.mem=g+r := by change s.mem 6+r=g+r;rw [r6]
  refine ⟨?_,?_,?_,?_⟩
  · change s.mem ((slot r).eval s.mem)=v
    rw [addr,hit]
  · exact ⟨⟨Or.inl (by decide),r6 ▸ (by omega)⟩,by change r < R;omega⟩
  · rw [addr]
    exact Or.inr (by omega)
  · rw [addr,hit]
    exact fit

private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩

private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2


private theorem lcpBound (a b : List ℕ) : ErrataDivergence.lcp a b ≤ a.length := by
  induction a generalizing b with
  | nil => simp [ErrataDivergence.lcp]
  | cons x a ih =>
    cases b with
    | nil => simp [ErrataDivergence.lcp]
    | cons y b =>
      by_cases eq:x=y
      · have tail := ih b
        simp [ErrataDivergence.lcp,eq]
        omega
      · simp [ErrataDivergence.lcp,eq]



private theorem cut (a b : List ℕ) (n : ℕ) :
    lcp (a.take n) b=min n (lcp a b) := by
  induction n generalizing a b with
  | zero => simp [lcp]
  | succ n ih =>
    cases a with
    | nil => simp [lcp]
    | cons x a =>
      cases b with
      | nil => simp [lcp]
      | cons y b =>
        by_cases equal : x=y
        · subst y
          simp [List.take_succ_cons,lcp,ih]
          omega
        · simp [List.take_succ_cons,lcp,equal]

private theorem beginRun {R g table ref i : ℕ} (s : NatState) (low : 128 ≤ g) (room : g+32<R)
    (lf : table+ref<R) (rf : table+i<R) (base : s.mem 6=g)
    (tb : s.mem (g+24)=table) (r : s.mem (g+20)=ref) (ci : s.mem 62=i) :
    BEval R prepare s 2 (loaded table ref i s) := by
  let u:=s.put 60 (table+ref)
  have st:=stored (R:=R) s 24 table base low (by omega) tb (by omega)
  have rr:=stored (R:=R) s 20 ref base low (by omega) r (by omega)
  have left : val R s (value 24+value 20) (table+ref) := by
    refine ⟨?_,st.2,rr.2⟩
    change (value 24).eval s.mem+(value 20).eval s.mem=table+ref
    rw [st.1,rr.1]
  have frame (j : ℕ) (ne : j≠60) : u.mem j=s.mem j := Function.update_of_ne ne _ _
  have gU : u.mem 6=g := (frame 6 (by decide)).trans base
  have ut:=stored (R:=R) u 24 table gU low (by omega) ((frame _ (by omega)).trans tb) (by omega)
  have ui:=regVal (R:=R) u 62 i (by decide) ((frame _ (by decide)).trans ci) (by omega)
  have right : val R u (value 24+reg 62) (table+i) := by
    refine ⟨?_,ut.2,ui.2⟩
    change (value 24).eval u.mem+u.mem 62=table+i
    rw [ut.1,show u.mem 62=i from ui.1]
  exact .seq (putValue left) (.seq (putValue right) (.skip _))

private theorem putTag {R g dest i length common : ℕ} (s : NatState) (low : 128 ≤ g) (room : g+32<R)
    (destLow : 128 ≤ dest) (dst : dest+i<R) (lenFit : length<R) (commonFit : common<R)
    (base : s.mem 6=g) (atDest : s.mem (g+30)=dest) (atIdx : s.mem 62=i)
    (atLen : s.mem (g+22)=length) (atCommon : s.mem 23=common) :
    BEval R record s 1 (s.put (dest+i) (min length common)) := by
  have dd:=stored (R:=R) s 30 dest base low (by omega) atDest (by omega)
  have ll:=stored (R:=R) s 22 length base low (by omega) atLen lenFit
  have j:=regVal (R:=R) s 62 i (by decide) atIdx (by omega)
  have d:=regVal (R:=R) s 23 common (by decide) atCommon commonFit
  have address : val R s (value 30+reg 62) (dest+i) := by
    refine ⟨?_,dd.2,j.2⟩
    change (value 30).eval s.mem+s.mem 62=dest+i
    rw [dd.1,atIdx]
  have out : val R s (emin (reg 23) (value 22)) (min length common) := by
    refine ⟨?_,d.2,ll.2⟩
    change min (s.mem 23) ((value 22).eval s.mem)=min length common
    rw [atCommon,ll.1,Nat.min_comm]
  have ext : Outside 64 ((value 30+reg 62:Expr).eval s.mem) := by rw [address.1];exact Or.inr (by omega)
  change BEval R (Cmd.store (value 30+reg 62) (emin (reg 23) (value 22))) s 1 (s.put (dest+i) (min length common))
  rw [←address.1,←out.1]
  exact .store address.2 ext out.2

private theorem keptLoad {table ref i : ℕ} (s : NatState) (j : ℕ) (left : j≠60) (right : j≠61) :
    (loaded table ref i s).mem j=s.mem j := by simp [loaded,NatState.put,Function.update_of_ne left,Function.update_of_ne right]

theorem solution : NativeErrataDepthTag.Spec := by
  constructor
  · intro back σ g h q table dest ref i len pieces depth name inv x y s data
    obtain ⟨low,room,lf,rf,dk,df,lenFit,⟨base,tb,rr,rl,dd,ix⟩,held,keys,ws⟩:=data
    let u:=loaded table ref i s
    have prep:=beginRun s low room lf rf base tb rr ix
    obtain ⟨j,w,jb,run,_,shared,ip,ot,preserve⟩:=native_compare_static_catalog_keys.2.2.2.1
      back σ g h q (table+ref) (table+i) pieces depth name inv x y u keys ws
    have gW : w.mem 6=g := (preserve _ (held _ (by simp)) (by simp [writes];omega)).trans
      ((keptLoad s 6 (by decide) (by decide)).trans base)
    have iW : w.mem 62=i := (preserve _ (held _ (by simp)) (by simp [writes];omega)).trans
      ((keptLoad s 62 (by decide) (by decide)).trans ix)
    have lW : w.mem (g+22)=len := (preserve _ (held _ (by simp)) (by simp [writes])).trans
      ((keptLoad s _ (by omega) (by omega)).trans rl)
    have dW : w.mem (g+30)=dest := (preserve _ (held _ (by simp)) (by simp [writes])).trans
      ((keptLoad s _ (by omega) (by omega)).trans dd)
    have letterFit : (x.text back).length < cap σ := by
      obtain ⟨_,_,_,_,_,_,_,_,bound,_⟩:=keys
      exact bound _ (by simp [Key.words])
    let common:=lcp (x.text back) (y.text back)
    have cf : common<cap σ := (lcpBound ..).trans_lt letterFit
    let d:=w.put (dest+i) (min len common)
    have save := putTag w low room dk df lenFit cf gW dW iW lW shared
    refine ⟨2+(j+1),d,by omega,.seq prep (.seq run save),?_,ip,ot,?_⟩
    · simp [d,NatState.put,tag,cut,common]
    · intro p occ
      obtain ⟨held,nw,a,b,v⟩:=occ
      exact (Function.update_of_ne v _ _).trans ((preserve p held nw).trans (keptLoad s p a b))
  · intro back
    have first : prepare.room := by
      dsimp [prepare,cmds,value,slot,Cmd.room,Expr.need]
      decide
    have finish : record.room := by
      dsimp [record,value,slot,emin,Cmd.room,Expr.need]
      decide
    exact ⟨first,native_compare_static_catalog_keys.2.2.2.2 back,finish⟩
