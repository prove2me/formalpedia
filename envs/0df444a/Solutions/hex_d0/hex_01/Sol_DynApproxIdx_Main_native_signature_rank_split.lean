-- Prove2me | solution 1 for DynApproxIdx.Main.native_signature_rank_split
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:40:36.773243+00:00
-- url     : https://prove2.me/submissions/9007be6b-e69e-4660-8a3d-727b57a57669

import Definitions.hex_af.hex_0d.Def_DynApproxIdx_Main_NativeRankSplit
import Theorems.hex_3c.hex_90.Thm_DynApproxIdx_Main_native_balanced_signature_join
import Theorems.hex_8b.hex_7a.Thm_DynApproxIdx_Main_native_signature_rank_routing

open DynApproxIdx.Main NativeOrderedLookup SignatureArena OrderedNameTable MeasuredSequence RangeTree.RAM
open RangeTree.RAM.Expr (reg)

private theorem monotonePlaced {B R top top' m m' p} (a : Bin) (ok : placed B R top m p a)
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
private theorem before {B R top m p} (t : Bin) (h : placed B R top m p t) : 128 ≤ p ∧ p+13 ≤ top := by
  cases t <;> exact ⟨h.1,h.2.1⟩

private theorem htCount {h t} (ok : Good orderOps h t) : t.height=h ∧ h<t.count := by
  induction ok with
  | leaf => exact ⟨rfl,by change 0<1;decide⟩
  | @two h a b _ _ ha hb => exact ⟨congrArg Nat.succ ha.1,by change h+1<a.count+b.count;omega⟩
  | @three h a b c _ _ _ ha hb hc => exact ⟨congrArg Nat.succ ha.1,by change h+1<a.count+b.count+c.count;omega⟩
private theorem optTransport {B R top later} (x : Table) (s d : NatState) (r v : ℕ) (p : optionPlaced B R top s r x)
    (le : top≤later) (mem : d.mem v=s.mem r) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) : optionPlaced B R later d v x := by
  cases x with
  | none => exact mem.trans p
  | some t => change placed _ _ _ _ (d.mem v) _;rw [mem];exact monotonePlaced _ p le heap
private theorem optFits {B R top} (x : Table) (s : NatState) (r : ℕ) (p : optionPlaced B R top s r x) (cap : top<R) : s.mem r<R := by
  cases x with | none => change s.mem r=0 at p;omega | some t => have h := (before _ p).2;omega
private theorem copyRoot {R B top} (s : NatState) (src dst : ℕ) (x : Table) (sh : src<64) (dh : dst<64)
    (cap : top<R) (p : optionPlaced B R top s src x) :
    ∃ d : NatState,BEval R (.set dst (reg src)) s 1 d ∧ d.input=s.input ∧ d.output=s.output ∧ optionPlaced B R top d dst x ∧
      ∀j,j≠dst → d.mem j=s.mem j := by
  let d := s.put dst (s.mem src)
  have keep (j : ℕ) (n : j≠dst) : d.mem j=s.mem j := by simp [d,NatState.put,Function.update_of_ne n]
  exact ⟨d,.set ⟨Or.inl sh,optFits x s src p cap⟩,rfl,rfl,optTransport x s d src dst p le_rfl (by simp [d,NatState.put])
    (fun j hj _ => keep j (by omega)),keep⟩
private theorem rootCat {R B top} (a b : Table) (s : NatState) (bf : B<R) (big : 128 ≤ top)
    (cap : top+41*joinCost a b<R) (width : optCount a+optCount b<R) (ag : Sound orderOps a) (bg : Sound orderOps b)
    (free : s.mem 6=top) (ap : optionPlaced B R top s 30 a) (bp : optionPlaced B R top s 31 b) :
    ∃ (cost words : ℕ) (d : NatState),cost≤56*joinCost a b ∧ words≤41*joinCost a b ∧ BEval R nativeCat s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ optionPlaced B R (top+words) d 20 (cat orderOps a b) ∧
      Sound orderOps (cat orderOps a b) ∧ ∀j,j∉joinWorkRegs → (j<top ∨ top+words≤j) → d.mem j=s.mem j := by
  have tcap : top<R := by omega
  have s30 : (reg 30).small R s.mem := ⟨Or.inl (by decide),optFits a s 30 ap tcap⟩
  have s31 : (reg 31).small R s.mem := ⟨Or.inl (by decide),optFits b s 31 bp tcap⟩
  have zero : (0 : Expr).small R s.mem := by change 0<R;omega
  cases a with
  | none =>
    change s.mem 30=0 at ap
    obtain ⟨d,c,di,do',pl,frame⟩ := copyRoot s 31 20 b (by decide) (by decide) tcap bp
    refine ⟨2,0,d,by simp [joinCost],by simp,.no ⟨zero,s30⟩ (by change s.mem 30≤0;omega) c,di,do',
      (frame 6 (by decide)).trans free,pl,bg,fun j nr _ => frame j (by simp [joinWorkRegs] at nr;tauto)⟩
  | some x =>
    have px := (before _ ap).1
    cases b with
    | none =>
      change s.mem 31=0 at bp
      obtain ⟨d,c,di,do',pl,frame⟩ := copyRoot s 30 20 (some x) (by decide) (by decide) tcap ap
      refine ⟨3,0,d,by change 3≤56;decide,by simp,.yes ⟨zero,s30⟩ (by change 0<s.mem 30;omega)
        (.no ⟨zero,s31⟩ (by change s.mem 31≤0;omega) c),di,do',(frame 6 (by decide)).trans free,pl,ag,
        fun j nr _ => frame j (by simp [joinWorkRegs] at nr;tauto)⟩
    | some y =>
      have py := (before _ bp).1
      obtain gx := ag x (by simp)
      obtain gy := bg y (by simp)
      have hx := (htCount gx).2
      have hy := (htCount gy).2
      change x.count+y.count<R at width
      change top+41*(1+heightDistance x y)<R at cap
      obtain ⟨n,w,d,nt,wt,act,di,do',d6,pl,g,frame⟩ := native_balanced_signature_join.1 R B top x y s bf (by omega) (by omega) width gx gy free ap bp
      refine ⟨_,w,d,?_,?_,.yes ⟨zero,s30⟩ (by change 0<s.mem 30;omega) (.yes ⟨zero,s31⟩ (by change 0<s.mem 31;omega) act),di,do',d6,pl,?_,frame⟩
      · change 1+(1+n)≤56*(1+heightDistance x y);omega
      · change w≤41*(1+heightDistance x y);omega
      · intro t h;change t∈(some (join orderOps x y)) at h;have eq := Option.mem_some_iff.mp h;subst t;exact g

private theorem catRun {R B top} (l r dst : ℕ) (_lr : 38≤l) (lh : l<64) (rr : 38≤r) (rh : r<64) (dr : 38≤dst) (dh : dst<64)
    (a b : Table) (s : NatState) (bf : B<R) (big : 128 ≤ top) (cap : top+41*joinCost a b<R) (width : optCount a+optCount b<R)
    (ag : Sound orderOps a) (bg : Sound orderOps b) (free : s.mem 6=top) (ap : optionPlaced B R top s l a) (bp : optionPlaced B R top s r b) :
    ∃ (cost words : ℕ) (d : NatState),cost≤60*joinCost a b ∧ words≤41*joinCost a b ∧ BEval R (catCall l r dst) s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ optionPlaced B R (top+words) d dst (cat orderOps a b) ∧
      Sound orderOps (cat orderOps a b) ∧ ∀j,j∉callRegisters dst → (j<top ∨ top+words≤j) → d.mem j=s.mem j := by
  have tcap : top<R := by omega
  obtain ⟨u,first,ui,uo,left,uf⟩ := copyRoot s l 30 a lh (by decide) tcap ap
  have ub := optTransport b s u r r bp le_rfl (uf r (by omega)) (fun j hj _ => uf j (by omega))
  obtain ⟨v,second,vi,vo,right,vf⟩ := copyRoot u r 31 b rh (by decide) tcap ub
  have va := optTransport a u v 30 30 left le_rfl (vf 30 (by decide)) (fun j hj _ => vf j (by omega))
  have v6 := (vf 6 (by decide)).trans ((uf 6 (by decide)).trans free)
  obtain ⟨n,w,t,nt,wt,act,ti,to',t6,root,good,tf⟩ := rootCat a b v bf big cap width ag bg v6 va right
  obtain ⟨d,last,di,do',pl,df⟩ := copyRoot t 20 dst _ (by decide) dh (by omega) root
  have pos : 1≤joinCost a b := by cases a <;> cases b <;> simp [joinCost]
  refine ⟨_,w,d,by omega,wt,.seq first (.seq second (.seq act last)),di.trans (ti.trans (vi.trans ui)),
    do'.trans (to'.trans (vo.trans uo)),(df 6 (by omega)).trans t6,pl,good,?_⟩
  intro j nr range
  simp [callRegisters] at nr
  exact (df _ nr.1).trans ((tf _ nr.2.2.2 range).trans ((vf _ nr.2.2.1).trans (uf _ nr.2.1)))
private theorem weights {h} (rev : Bool) (t : Node) (ok : Good orderOps (h+1) t) :
    (siblings rev t).weight+(deeper rev t).count=t.count := by
  cases ok <;> cases rev <;> simp [siblings,deeper,pair,triple,Tree.count,Sides.weight] <;> omega
private theorem nextGood {h} (rev : Bool) (t : Node) (ok : Good orderOps (h+1) t) : Good orderOps h (deeper rev t) := by
  cases ok <;> cases rev <;> assumption
private theorem recover {h} (rev : Bool) (f : ℕ) (t s : Node) (ok : Good orderOps (h+1) t) :
    merged rev (siblings rev t) (spine orderOps rev f (deeper rev t) s)=spine orderOps rev (f+1) t s := by
  cases ok with
  | @two _ a b ag bg =>
    cases rev with
    | false => cases e : spine orderOps false f b s <;> simp [siblings,deeper,spine,pair,merged,e]
    | true => cases e : spine orderOps true f a s <;> simp [siblings,deeper,spine,pair,merged,e]
  | @three _ a b c ag bg cg =>
    cases rev with
    | false => cases e : spine orderOps false f c s <;> simp [siblings,deeper,spine,triple,merged,e]
    | true => cases e : spine orderOps true f a s <;> simp [siblings,deeper,spine,triple,merged,e]

private theorem mergedWeight (rev : Bool) (a : Sides) (z : Fragment) : fragWeight (merged rev a z)=a.weight+fragWeight z := by
  cases rev <;> cases a <;> cases z <;> simp [merged,pairAt,tripleAt,fragWeight,Sides.weight,pair,triple,Tree.count] <;> omega
private theorem spineWeight {h} (rev : Bool) (f : ℕ) (x y : Node) (ok : Good orderOps (h+f) x) :
    fragWeight (spine orderOps rev f x y)=x.count+y.count := by
  induction f generalizing x with
  | zero => rfl
  | succ f ih => rw [←recover rev f x y ok,mergedWeight,ih _ (nextGood rev x ok)];have w:=weights rev x ok;omega
private theorem optCountCat {x y : Table} (gx : Sound orderOps x) (gy : Sound orderOps y) :
    optCount (cat orderOps x y)=optCount x+optCount y := by
  cases x with
  | none => simp [cat,optCount]
  | some a =>
    cases y with
    | none => simp [cat,optCount]
    | some b =>
      have aok := gx a (by simp);have bok := gy b (by simp)
      have finishCount (r : Bool) (z : Fragment) : (finish orderOps r z).count=fragWeight z := by
        cases z <;> cases r <;> simp [finish,pairAt,pair,Tree.count,fragWeight];omega
      change (join orderOps a b).count=a.count+b.count
      unfold join
      split
      · rename_i h;rw [finishCount];exact spineWeight (h:=b.height) _ _ a b (by convert aok using 1;omega)
      · rename_i h;rw [finishCount,spineWeight (h:=a.height) _ _ b a (by convert bok using 1;omega)];omega
private def Reads (B R top : ℕ) (s : NatState) (e : Expr) (x : Bin) : Prop := e.small R s.mem ∧ placed B R top s.mem (e.eval s.mem) x
private def Val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop := e.small R s.mem ∧ e.eval s.mem=x
private theorem forkInfo {B R top ar l r} (s : NatState) (cap : top<R) (cf : l.raw.entries.length<R) (af : ar<R)
    (root : placed B R top s.mem (s.mem 38) (.fork ar l r)) :
    Reads B R top s (cell 38 5) l ∧ Reads B R top s (cell 38 6) r ∧ Val R s (cell 38 1) l.raw.entries.length ∧ Val R s (cell 38 7) ar := by
  obtain ⟨hb,he,fields,pl,pr⟩ := root
  have lb := (before _ pl).2;have rb := (before _ pr).2
  have c1 : s.mem (s.mem 38+1)=l.raw.entries.length := fields 1
  have c7 : s.mem (s.mem 38+7)=ar := fields 7
  have check (j : ℕ) (js : j<R) (val : s.mem (s.mem 38+j)<R) : (cell 38 j).small R s.mem :=
    ⟨⟨⟨Or.inl (by decide),by omega⟩,js⟩,Or.inr (by change 128 ≤ s.mem 38+j;omega),val⟩
  exact ⟨⟨check 5 (by omega) (by omega),pl⟩,⟨check 6 (by omega) (by omega),pr⟩,
    ⟨check 1 (by omega) (by omega),c1⟩,⟨check 7 (by omega) (by omega),c7⟩⟩
private theorem midInfo {B R top a b c} (s : NatState) (cap : top<R) (af : a.raw.entries.length<R) (bf : b.raw.entries.length<R)
    (root : placed B R top s.mem (s.mem 38) (.fork 3 a (.fork 2 b c))) :
    Reads B R top s (innerCell 38 5) b ∧ Reads B R top s (innerCell 38 6) c ∧ Val R s (innerCell 38 1) b.raw.entries.length := by
  have start := before _ root
  obtain ⟨sm,hb,he,fields,pl,pr⟩ := (forkInfo s cap af (by omega) root).2.1
  have lb := (before _ pl).2;have rb := (before _ pr).2
  have c1 : s.mem ((cell 38 6).eval s.mem+1)=b.raw.entries.length := fields 1
  have check (j : ℕ) (js : j<R) (val : s.mem ((cell 38 6).eval s.mem+j)<R) : (innerCell 38 j).small R s.mem :=
    ⟨⟨sm,js⟩,Or.inr (by change 128 ≤ (cell 38 6).eval s.mem+j;omega),val⟩
  exact ⟨⟨check 5 (by omega) (by omega),pl⟩,⟨check 6 (by omega) (by omega),pr⟩,⟨check 1 (by omega) (by omega),c1⟩⟩
private theorem someSound {h t} (ok : Good orderOps h t) : Sound orderOps (some t) := by
  intro x mem;obtain rfl := Option.mem_some_iff.mp mem;exact (htCount ok).1.symm ▸ ok
private theorem labels {h t} (ok : Good orderOps h t) : (encode t).raw.entries.length=t.count := by
  induction ok with
  | leaf e => cases e;rfl
  | @two _ a b _ _ ia ib => change ((encode a).raw.entries++(encode b).raw.entries).length=a.count+b.count;rw [List.length_append,ia,ib]
  | @three _ a b c _ _ _ ia ib ic => change ((encode a).raw.entries++((encode b).raw.entries++(encode c).raw.entries)).length=a.count+b.count+c.count;rw [List.length_append,List.length_append,ia,ib,ic,Nat.add_assoc]
private theorem viewRead {R B top h y} (t : Node) (s : NatState) (c : ChildView) (cg : c.value t=some y)
    (ok : Good orderOps (h+1) t) (cap : top<R) (cf : t.count<R) (root : placed B R top s.mem (s.mem 38) (encode t)) :
    Reads B R top s c.expr (encode y) ∧ Sound orderOps (some y) := by
  have p := before _ root
  cases ok with
  | @two _ a b ag bg =>
    change a.count+b.count<R at cf
    have ac := labels ag
    obtain ⟨l,r,_,_⟩ := forkInfo (ar:=2) (l:=encode a) (r:=encode b) s cap (by omega) (by omega) root
    cases c with
    | left => change some a=some y at cg;cases cg;exact ⟨l,someSound ag⟩
    | right => change some b=some y at cg;cases cg;exact ⟨r,someSound bg⟩
    | middle | last => cases cg
  | @three _ a b c ag bg cg' =>
    change a.count+b.count+c.count<R at cf
    have ac:=labels ag;have bc:=labels bg
    obtain ⟨l,r,_,_⟩ := forkInfo (ar:=3) (l:=encode a) (r:=.fork 2 (encode b) (encode c)) s cap (by omega) (by omega) root
    obtain ⟨mid,last,_⟩ := midInfo (a:=encode a) (b:=encode b) (c:=encode c) s cap (by omega) (by omega) root
    cases ‹ChildView› with
    | left => change some a=some y at cg;cases cg;exact ⟨l,someSound ag⟩
    | right => change some (pair orderOps b c)=some y at cg;cases cg;exact ⟨r,someSound (Good.two bg cg')⟩
    | middle => change some b=some y at cg;cases cg;exact ⟨mid,someSound bg⟩
    | last => change some c=some y at cg;cases cg;exact ⟨last,someSound cg'⟩

private def SoundTable (B R top : ℕ) (s : NatState) (T : SplitTable) :=
  ∀r,40≤r → r<64 → ∀x,T r=some x → Sound orderOps x ∧ optionPlaced B R top s r x
private theorem updateTable {B R top later s d T r v} (prior : SoundTable B R top s T) (le : top≤later)
    (ok : Sound orderOps v) (root : optionPlaced B R later d r v)
    (regs : ∀j,40≤j → j<64 → j≠r → d.mem j=s.mem j) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) :
    SoundTable B R later d (Function.update T r (some v)) := by
  intro j jl jh x e
  by_cases eq : j=r
  · subst j;rw [Function.update_self] at e;cases e;exact ⟨ok,root⟩
  · rw [Function.update_of_ne eq] at e
    have pr := prior j jl jh x e
    exact ⟨pr.1,optTransport x s d j j pr.2 le (regs _ jl jh eq) heap⟩
private theorem high {j} (jl : 33≤j) : j∉joinWorkRegs := by simp [joinWorkRegs];omega
private theorem action {R B top h} (t : Node) (T : SplitTable) (i : SplitAction) (s : NatState) (bf : B<R) (big : 128 ≤ top)
    (cf : t.count<R) (good : Good orderOps (h+1) t) (cap : top+41*i.bill T<R) (free : s.mem 6=top)
    (root : placed B R top s.mem (s.mem 38) (encode t)) (table : SoundTable B R top s T) (ok : i.valid R t T) :
    ∃ (cost words : ℕ) (d : NatState),cost≤60*i.bill T ∧ words≤41*i.bill T ∧ BEval R i.emit s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ SoundTable B R (top+words) d (i.next t T) ∧
      ∀j,j∉joinWorkRegs → j≠30 → j≠31 → j≠i.dest → (j<top ∨ top+words≤j) → d.mem j=s.mem j := by
  cases i with
  | project c dst =>
    obtain ⟨⟨dl,dh⟩,isSome⟩ := ok
    change 40≤dst at dl;change dst<64 at dh
    obtain ⟨x,eq⟩ := Option.isSome_iff_exists.mp isSome
    obtain ⟨⟨sm,xr⟩,xg⟩ := viewRead t s c eq good (by omega) cf root
    let d := s.put dst (c.expr.eval s.mem)
    have frame (j : ℕ) (ne : j≠dst) : d.mem j=s.mem j := by simp [d,NatState.put,Function.update_of_ne ne]
    have out : optionPlaced B R top d dst (some x) := by
      change placed _ _ _ _ (d.mem dst) _
      rw [show d.mem dst=c.expr.eval s.mem by simp [d,NatState.put]];exact monotonePlaced _ xr le_rfl (fun j hj _ => frame _ (by omega))
    refine ⟨1,0,d,by change 1≤60;decide,by simp,.set sm,rfl,rfl,(frame 6 (by omega)).trans free,?_,fun j _ _ _ ne _ => frame j ne⟩
    simpa [SplitAction.next,SplitAction.dest,eq] using updateTable table le_rfl xg out (fun j _ _ => frame j) (fun j hj _ => frame j (by omega))
  | append a b dst =>
    obtain ⟨⟨dl,dh⟩,⟨al,ah⟩,⟨bl,bh⟩,x,y,hx,hy,width⟩ := ok
    change 40≤dst at dl;change dst<64 at dh
    obtain ⟨xg,xp⟩ := table _ al ah _ hx
    obtain ⟨yg,yp⟩ := table _ bl bh _ hy
    have bill : (SplitAction.append a b dst).bill T=joinCost x y := by simp [SplitAction.bill,hx,hy]
    rw [bill] at cap ⊢
    obtain ⟨n,w,d,nt,wt,act,di,do',d6,pl,g,df⟩ := catRun a b dst (by omega) ah (by omega) bh (by omega) dh x y s bf big cap width xg yg free xp yp
    have frame (j : ℕ) (nr : j∉joinWorkRegs) (j30 : j≠30) (j31 : j≠31) (ne : j≠dst) :
        (j<top ∨ top+w≤j) → d.mem j=s.mem j := df j (by simp [callRegisters,ne,j30,j31,nr])
    refine ⟨n,w,d,nt,wt,act,di,do',d6,?_,frame⟩
    simpa [SplitAction.next,SplitAction.dest,hx,hy] using updateTable table (show top≤top+w by omega) g pl
      (fun j jl jh ne => frame j (high (by omega)) (by omega) (by omega) ne (Or.inl (by omega)))
      (fun j hj ht => frame j (high (by omega)) (by omega) (by omega) (by omega) (Or.inl ht))

private theorem compilePlan {R B h} (prog : List SplitAction) (t : Node) (T : SplitTable) (s : NatState) (top : ℕ)
    (bf : B<R) (big : 128 ≤ top) (cf : t.count<R) (good : Good orderOps (h+1) t)
    (cap : top+41*SplitPlan.bill t T prog<R) (free : s.mem 6=top) (root : placed B R top s.mem (s.mem 38) (encode t))
    (table : SoundTable B R top s T) (ok : SplitPlan.valid R t T prog) :
    ∃ (cost words : ℕ) (d : NatState),cost≤60*SplitPlan.bill t T prog ∧ words≤41*SplitPlan.bill t T prog ∧
      BEval R (SplitPlan.emit prog) s cost d ∧ d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧
      SoundTable B R (top+words) d (SplitPlan.run t T prog) ∧
      ∀j,j∉joinWorkRegs → j≠30 → j≠31 → j∉prog.map SplitAction.dest → (j<top ∨ top+words≤j) → d.mem j=s.mem j := by
  induction prog generalizing T s top with
  | nil => exact ⟨0,0,s,Nat.zero_le _,Nat.zero_le _,.skip _,rfl,rfl,free,table,fun _ _ _ _ _ _ => rfl⟩
  | cons i is ih =>
    simp only [SplitPlan.bill] at cap ⊢
    obtain ⟨n,w,u,nt,wt,one,ui,uo,u6,ut,uf⟩ := action t T i s bf big cf good (by omega) free root table ok.1
    have dl := ok.1.1.1
    have dh := ok.1.1.2
    have heap (j : ℕ) (hj : 128 ≤ j) (ht : j<top) : u.mem j=s.mem j :=
      uf j (high (by omega)) (by omega) (by omega) (by omega) (Or.inl ht)
    have uroot : placed B R (top+w) u.mem (u.mem 38) (encode t) := by
      rw [uf 38 (high (by decide)) (by decide) (by decide) (by omega) (Or.inl (by omega))]
      exact monotonePlaced _ root (by omega) heap
    obtain ⟨m,v,d,mt,vt,tail,di,do',d6,dt,df⟩ := ih (i.next t T) u (top+w) (by omega) (by omega) u6 uroot ut ok.2
    refine ⟨_,w+v,d,by omega,by omega,.seq one tail,di.trans ui,do'.trans uo,by simpa [Nat.add_assoc] using d6,
      by simpa [SplitPlan.run,Nat.add_assoc] using dt,?_⟩
    intro j nr n30 n31 nd range
    simp only [List.map_cons,List.mem_cons,not_or] at nd
    exact (df _ nr n30 n31 nd.2 (by omega)).trans (uf _ nr n30 n31 nd.1 (by omega))

private def originalChild (t : Node) (i : ℕ) : Node := match t with
  | x@(.leaf ..) => x
  | .two _ _ _ a b => if i=0 then a else b
  | .three _ _ _ a b c => if i=0 then a else if i=1 then b else c
private def planFor (t : Node) (i : ℕ) : List SplitAction := if i=0 then SplitPlan.rightCut else match t with
  | .three .. => if i=1 then SplitPlan.middleCut else SplitPlan.lastCut
  | _ => SplitPlan.leftCut
private def initial (z : Table×Table) (j : ℕ) : Option Table := if j=40 then some z.1 else if j=41 then some z.2 else none
private theorem equalPair {h a b} (ag : Good orderOps h a) (bg : Good orderOps h b) :
    cat orderOps (some a) (some b)=some (pair orderOps a b) ∧ joinCost (some a) (some b)=1 := by
  have eq := (htCount ag).1.trans (htCount bg).1.symm
  simp [cat,join,joinCost,eq,spine,finish,pairAt]
private theorem optSome (t : Node) : optCount (some t)=t.count := rfl
private theorem pairCount (a b : Node) : (pair orderOps a b).count=a.count+b.count := rfl
private theorem eqLeft (a b : Node) : (pair orderOps a b).height=a.height+1 := rfl
private theorem symbolic {h R} (t : Node) (i : ℕ) (z : Table×Table) (good : Good orderOps (h+1) t)
    (cap : t.count<R) (cover : optCount z.1+optCount z.2=(originalChild t i).count) :
    SplitPlan.valid R t (initial z) (planFor t i) ∧
      SplitPlan.run t (initial z) (planFor t i) 40=some (mergeCut t i z).1 ∧
      SplitPlan.run t (initial z) (planFor t i) 41=some (mergeCut t i z).2 ∧
      SplitPlan.bill t (initial z) (planFor t i)≤3*mergeCharge t i z := by
  cases good with
  | @two _ a b ag bg =>
    change a.count+b.count<R at cap
    by_cases q : i=0
    · simp [originalChild,pair,q] at cover
      simp [planFor,pair,q,SplitPlan.rightCut,SplitPlan.valid,SplitAction.valid,SplitAction.dest,ChildView.value,
        SplitAction.next,SplitPlan.run,SplitPlan.bill,SplitAction.bill,initial,Function.update,mergeCut,mergeCharge,optSome]
      omega
    · simp [originalChild,pair,q] at cover
      simp [planFor,pair,q,SplitPlan.leftCut,SplitPlan.valid,SplitAction.valid,SplitAction.dest,ChildView.value,
        SplitAction.next,SplitPlan.run,SplitPlan.bill,SplitAction.bill,initial,Function.update,mergeCut,mergeCharge,optSome]
      omega
  | @three _ a b c ag bg cg =>
    change a.count+b.count+c.count<R at cap
    by_cases q : i=0
    · simp [originalChild,triple,q] at cover
      simp [planFor,triple,q,SplitPlan.rightCut,SplitPlan.valid,SplitAction.valid,SplitAction.dest,ChildView.value,
        SplitAction.next,SplitPlan.run,SplitPlan.bill,SplitAction.bill,initial,Function.update,mergeCut,mergeCharge,optSome,pairCount]
      omega
    · by_cases u : i=1
      · simp [originalChild,triple,u] at cover
        simp [planFor,triple,u,SplitPlan.middleCut,SplitPlan.valid,SplitAction.valid,SplitAction.dest,ChildView.value,
          SplitAction.next,SplitPlan.run,SplitPlan.bill,SplitAction.bill,initial,Function.update,mergeCut,mergeCharge,optSome]
        omega
      · simp [originalChild,triple,q,u] at cover
        obtain ⟨eq,cost⟩ := equalPair ag bg
        simp [planFor,triple,q,u,SplitPlan.lastCut,SplitPlan.valid,SplitAction.valid,SplitAction.dest,ChildView.value,
          SplitAction.next,SplitPlan.run,SplitPlan.bill,SplitAction.bill,initial,Function.update,mergeCut,mergeCharge,optSome,pairCount,eq,cost]
        omega
private theorem oldPopulation {h} (t : Node) (i : ℕ) (z : Table×Table) (g : Good orderOps (h+1) t)
    (gl : Sound orderOps z.1) (gr : Sound orderOps z.2) (cover : optCount z.1+optCount z.2=(originalChild t i).count) :
    optCount (mergeCut t i z).1+optCount (mergeCut t i z).2=t.count := by
  cases g with
  | @two _ a b ag bg =>
    by_cases zero : i=0
    · simp [originalChild,pair,zero] at cover
      simp only [pair,mergeCut,if_pos zero];rw [optCountCat gr (someSound bg),optSome];change _=a.count+b.count;omega
    · simp [originalChild,pair,zero] at cover
      simp only [pair,mergeCut,if_neg zero];rw [optCountCat (someSound ag) gl,optSome];change _=a.count+b.count;omega
  | @three _ a b c ag bg cg =>
    by_cases zero : i=0
    · simp [originalChild,triple,zero] at cover
      simp only [triple,mergeCut,if_pos zero];rw [optCountCat gr (someSound (Good.two bg cg)),optSome,pairCount];change _=a.count+b.count+c.count;omega
    · by_cases one : i=1
      · simp [originalChild,triple,one] at cover
        simp only [triple,mergeCut,if_neg zero,if_pos one];rw [optCountCat (someSound ag) gl,optCountCat gr (someSound cg),optSome,optSome];change _=a.count+b.count+c.count;omega
      · simp [originalChild,triple,zero,one] at cover
        simp only [triple,mergeCut,if_neg zero,if_neg one];rw [optCountCat (someSound (Good.two ag bg)) gl,optSome,pairCount];change _=a.count+b.count+c.count;omega

private def parentWrites : Finset ℕ := {6,7,8,9,14,15,16,17,19,20,21,22,26,27,28,30,31,40,41,42,43}
private def Both (B R top : ℕ) (s : NatState) (p : Table×Table) :=
  optionPlaced B R top s 40 p.1 ∧ optionPlaced B R top s 41 p.2
private def SoundBoth (p : Table×Table) := Sound orderOps p.1 ∧ Sound orderOps p.2
private theorem initialOk {B R top s z} (ok : SoundBoth z) (p : Both B R top s z) : SoundTable B R top s (initial z) := by
  intro j _ _ x e
  by_cases a : j=40
  · subst j;change some z.1=some x at e;cases e;exact ⟨ok.1,p.1⟩
  by_cases b : j=41
  · subst j;change some z.2=some x at e;cases e;exact ⟨ok.2,p.2⟩
  simp [initial,a,b] at e
private theorem chargePos (t : Node) (i : ℕ) (z : Table×Table) : 1 ≤ mergeCharge t i z := by cases t <;> simp [mergeCharge]
private theorem destinations {j} (t : Node) (i : ℕ) (nr : j∉parentWrites) :
    j∉joinWorkRegs ∧ j≠30 ∧ j≠31 ∧ j∉(planFor t i).map SplitAction.dest := by
  simp [parentWrites] at nr
  have jn : j∉joinWorkRegs := by simp [joinWorkRegs];tauto
  refine ⟨jn,by tauto,by tauto,?_⟩
  by_cases a : i=0
  · simp [planFor,a,SplitPlan.rightCut,SplitAction.dest];tauto
  · cases t <;> by_cases b : i=1 <;>
      simp [planFor,a,b,SplitPlan.leftCut,SplitPlan.middleCut,SplitPlan.lastCut,SplitAction.dest] <;> tauto
private theorem guardPlan {B R top h n i} (t : Node) (s d : NatState) (good : Good orderOps (h+1) t)
    (cap : top<R) (cf : t.count<R) (slot : s.mem 37=i) (slotFit : i<R) (root : placed B R top s.mem (s.mem 38) (encode t))
    (act : BEval R (SplitPlan.emit (planFor t i)) s n d) : ∃k,k≤n+3 ∧ BEval R splitParent s k d := by
  have p := before _ root
  have sr : (reg 37).small R s.mem := ⟨Or.inl (by decide),by omega⟩
  have t1 : (1 : Expr).small R s.mem := by change 1<R;omega
  have t2 : (2 : Expr).small R s.mem := by change 2<R;omega
  have t3 : (3 : Expr).small R s.mem := by change 3<R;omega
  by_cases z : i=0
  · simp [planFor,z] at act
    exact ⟨_,by omega,.yes ⟨sr,t1⟩ (by change s.mem 37<1;omega) act⟩
  · cases good with
    | @two _ a b ag bg =>
      have ac := labels ag;change a.count+b.count<R at cf
      have deg := (forkInfo (ar:=2) (l:=encode a) (r:=encode b) s cap (by omega) (by omega) root).2.2.2
      simp [planFor,z,pair] at act
      exact ⟨_,by omega,.no ⟨sr,t1⟩ (by change 1 ≤ s.mem 37;omega) (.yes ⟨deg.1,t3⟩ (by rw [deg.2];change 2<3;decide) act)⟩
    | @three _ a b c ag bg cg =>
      have ac:=labels ag;change a.count+b.count+c.count<R at cf
      have deg := (forkInfo (ar:=3) (l:=encode a) (r:=.fork 2 (encode b) (encode c)) s cap (by omega) (by omega) root).2.2.2
      have dc : (3 : Expr).eval s.mem≤(cell 38 7).eval s.mem := by rw [deg.2];change 3≤3;decide
      by_cases m : i=1
      · simp [planFor,triple,m] at act
        exact ⟨_,by omega,.no ⟨sr,t1⟩ (by change 1 ≤ s.mem 37;omega)
          (.no ⟨deg.1,t3⟩ dc (.yes ⟨sr,t2⟩ (by change s.mem 37<2;omega) act))⟩
      · simp [planFor,triple,z,m] at act
        exact ⟨_,by omega,.no ⟨sr,t1⟩ (by change 1 ≤ s.mem 37;omega)
          (.no ⟨deg.1,t3⟩ dc (.no ⟨sr,t2⟩ (by change 2 ≤ s.mem 37;omega) act))⟩
private theorem layer {R B top h} (t : Node) (i : ℕ) (z : Table×Table) (s : NatState) (bf : B<R) (big : 128 ≤ top)
    (good : Good orderOps (h+1) t) (cf : t.count<R) (cap : top+123*mergeCharge t i z<R) (free : s.mem 6=top)
    (slot : s.mem 37=i) (slotFit : i<R) (root : placed B R top s.mem (s.mem 38) (encode t)) (ok : SoundBoth z) (p : Both B R top s z)
    (cover : optCount z.1+optCount z.2=(originalChild t i).count) :
    ∃ (cost words : ℕ) (d : NatState),cost≤183*mergeCharge t i z ∧ words≤123*mergeCharge t i z ∧ BEval R splitParent s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ Both B R (top+words) d (mergeCut t i z) ∧
      SoundBoth (mergeCut t i z) ∧ optCount (mergeCut t i z).1+optCount (mergeCut t i z).2=t.count ∧
      ∀j,j∉parentWrites → (j<top ∨ top+words≤j) → d.mem j=s.mem j := by
  obtain ⟨valid,outl,outr,bill⟩ := symbolic t i z good cf cover
  obtain ⟨n,w,d,nt,wt,act,di,do',d6,tab,df⟩ := compilePlan (planFor t i) t (initial z) s top bf big cf good (by omega) free root (initialOk ok p) valid
  obtain ⟨k,kt,run⟩ := guardPlan t s d good (by omega) cf slot slotFit root act
  have pos := chargePos t i z
  have left := tab 40 (by decide) (by decide) _ outl
  have right := tab 41 (by decide) (by decide) _ outr
  refine ⟨k,w,d,by omega,by omega,run,di,do',d6,⟨left.2,right.2⟩,⟨left.1,right.1⟩,oldPopulation t i z good ok.1 ok.2 cover,?_⟩
  intro j nr range
  obtain ⟨jn,n30,n31,nd⟩ := destinations t i nr
  exact df j jn n30 n31 nd range

private theorem keepBoth {R B top later s d z} (p : Both B R top s z) (le : top≤later)
    (r40 : d.mem 40=s.mem 40) (r41 : d.mem 41=s.mem 41) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) : Both B R later d z :=
  ⟨optTransport _ _ _ _ _ p.1 le r40 heap,optTransport _ _ _ _ _ p.2 le r41 heap⟩

private theorem stackMove {B R top later m m' p} (xs : List (Node×ℕ)) (ok : rankStack B R top m p xs)
    (le : top≤later) (same : ∀j,128 ≤ j → j<top → m' j=m j) : rankStack B R later m' p xs := by
  induction xs generalizing p with
  | nil => exact ok
  | cons a ts ih =>
    obtain ⟨tree,slot⟩ := a
    obtain ⟨hb,he,tag,h,s⟩ := ok
    refine ⟨hb,by omega,(same _ (by omega) (by omega)).trans tag,?_,?_⟩
    · rw [same (p+1) (by omega) (by omega)];exact monotonePlaced _ h le same
    · rw [same p hb (by omega)];exact ih s
private theorem stackFits {B R top m p} (xs : List (Node×ℕ)) (ok : rankStack B R top m p xs) : p≤top := by
  cases xs with | nil => change p=0 at ok;omega | cons a es => exact (Nat.le_add_right p 3).trans ok.2.1

private theorem pop {R B top h} (t : Node) (i : ℕ) (ps : List (Node×ℕ)) (z : Table×Table) (s : NatState) (bf : B<R)
    (good : Good orderOps (h+1) t) (cf : t.count<R) (cap : top+123*mergeCharge t i z<R) (free : s.mem 6=top)
    (slotFit : i<R) (st : rankStack B R top s.mem (s.mem 34) ((t,i)::ps)) (ok : SoundBoth z) (p : Both B R top s z)
    (cover : optCount z.1+optCount z.2=(originalChild t i).count) :
    ∃ (cost words : ℕ) (d : NatState),cost≤186*mergeCharge t i z ∧ words≤123*mergeCharge t i z ∧ BEval R splitPop s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ Both B R (top+words) d (mergeCut t i z) ∧
      SoundBoth (mergeCut t i z) ∧ optCount (mergeCut t i z).1+optCount (mergeCut t i z).2=t.count ∧
      rankStack B R (top+words) d.mem (d.mem 34) ps ∧ ∀j,j∉splitRegisters → (j<top ∨ top+words≤j) → d.mem j=s.mem j := by
  obtain ⟨lo,hi,tag,root,rest⟩ := st
  let parent := s.mem (s.mem 34+1)
  let prev := s.mem (s.mem 34)
  let u := s.put 38 parent
  let v := u.put 37 i
  let y := v.put 34 prev
  have pfit := (before _ root).2
  have qfit := stackFits ps rest
  have uf (j : ℕ) (ne : j≠38) : u.mem j=s.mem j := by simp [u,NatState.put,Function.update_of_ne ne]
  have vf (j : ℕ) (j37 : j≠37) (j38 : j≠38) : v.mem j=s.mem j := by simp [v,NatState.put,Function.update_of_ne j37,uf j j38]
  have keep (j : ℕ) (j34 : j≠34) (j37 : j≠37) (j38 : j≠38) : y.mem j=s.mem j := by simp [y,NatState.put,Function.update_of_ne j34,vf j j37 j38]
  have up : u.mem 34=s.mem 34 := uf _ (by decide)
  have vp : v.mem 34=s.mem 34 := vf _ (by decide) (by decide)
  have ut : u.mem (u.mem 34+2)=i := by rw [up,uf _ (by omega)];exact tag
  have vq : v.mem (v.mem 34)=prev := by rw [vp];exact vf _ (by omega) (by omega)
  have y37 : y.mem 37=i := by simp [y,v,NatState.put]
  have y38 : y.mem 38=parent := by simp [y,v,u,NatState.put]
  have y34 : y.mem 34=prev := by simp [y,NatState.put]
  have heap (j : ℕ) (hj : 128 ≤ j) (_ : j<top) : y.mem j=s.mem j := keep j (by omega) (by omega) (by omega)
  have first : BEval R (.set 38 (.load (reg 34+1))) s 1 u := .set
    ⟨⟨⟨Or.inl (by decide),by omega⟩,by change 1<R;omega⟩,Or.inr (by change 128 ≤ s.mem 34+1;omega),
      by change s.mem (s.mem 34+1)<R;omega⟩
  have second : BEval R (.set 37 (.load (reg 34+2))) u 1 v := by
    change BEval _ _ _ _ (u.put 37 i);rw [←ut]
    exact .set ⟨⟨⟨Or.inl (by decide),by omega⟩,by change 2<R;omega⟩,Or.inr (by change 128 ≤ u.mem 34+2;omega),by change u.mem (u.mem 34+2)<R;omega⟩
  have third : BEval R (.set 34 (.load (reg 34))) v 1 y := by
    change BEval _ _ _ _ (v.put 34 prev);rw [←vq]
    exact .set ⟨⟨Or.inl (by decide),by omega⟩,Or.inr (by change 128 ≤ v.mem 34;omega),by change v.mem (v.mem 34)<R;change prev≤top at qfit;omega⟩
  have old : placed B R top y.mem (y.mem 38) (encode t) := by rw [y38];exact monotonePlaced _ root le_rfl heap
  have live := keepBoth p le_rfl (keep 40 (by decide) (by decide) (by decide)) (keep 41 (by decide) (by decide) (by decide)) heap
  obtain ⟨n,w,d,nt,wt,act,di,do',d6,pl,g,size,df⟩ := layer t i z y bf (by omega) good cf cap
    ((keep 6 (by decide) (by decide) (by decide)).trans free) y37 slotFit old ok live cover
  have d34 := (df 34 (by decide) (Or.inl (by omega))).trans y34
  have pos := chargePos t i z
  refine ⟨_,w,d,by omega,wt,.seq first (.seq second (.seq third act)),di,do',d6,pl,g,size,?_,?_⟩
  · rw [d34];exact stackMove ps rest (by omega) (fun j hj lt => (df _ (by simp [parentWrites];omega) (Or.inl lt)).trans (heap j hj lt))
  · intro j nr range
    simp [splitRegisters,joinWorkRegs] at nr
    exact (df _ (by simp [parentWrites];tauto) range).trans (keep j (by tauto) (by tauto) (by tauto))

private def folded (z : Table×Table) : List (Node×ℕ) → Table×Table
  | [] => z | (t,i)::ts => folded (mergeCut t i z) ts
private def spent (z : Table×Table) : List (Node×ℕ) → ℕ
  | [] => 0 | (t,i)::ts => mergeCharge t i z+spent (mergeCut t i z) ts
private def endNode (x : Node) : List (Node×ℕ) → Node
  | [] => x | (t,_)::ts => endNode t ts
private def linked (R h : ℕ) (x : Node) : List (Node×ℕ) → Prop
  | [] => True | (t,i)::ts => Good orderOps (h+1) t ∧ t.count<R ∧ i≤2 ∧ originalChild t i=x ∧ linked R (h+1) t ts
private theorem foldSnoc (ps : List (Node×ℕ)) (z : Table×Table) (t : Node) (i : ℕ) :
    folded z (ps++[(t,i)])=mergeCut t i (folded z ps) ∧ spent z (ps++[(t,i)])=spent z ps+mergeCharge t i (folded z ps) := by
  induction ps generalizing z with
  | nil => exact ⟨rfl,by simp [spent,folded]⟩
  | cons p ps ih =>
    obtain ⟨x,j⟩:=p
    have g:=ih (mergeCut x j z)
    exact ⟨g.1,by simp only [List.cons_append,spent,folded,g.2,Nat.add_assoc]⟩
private theorem endSnoc (ps : List (Node×ℕ)) (x t : Node) (i : ℕ) : endNode x (ps++[(t,i)])=t := by
  induction ps generalizing x with | nil => rfl | cons p ps ih => exact ih _
private theorem linkSnoc {R} (ps : List (Node×ℕ)) (h : ℕ) (x t : Node) (i : ℕ) (old : linked R h x ps)
    (ok : Good orderOps (h+ps.length+1) t) (size : t.count<R) (slot : i≤2) (child : originalChild t i=endNode x ps) : linked R h x (ps++[(t,i)]) := by
  induction ps generalizing h x with
  | nil => exact ⟨ok,size,slot,child,trivial⟩
  | cons p ps ih =>
    obtain ⟨y,j⟩:=p
    refine ⟨old.1,old.2.1,old.2.2.1,old.2.2.2.1,ih _ _ old.2.2.2.2 ?_ child⟩
    convert ok using 1;simp only [List.length_cons];omega
private theorem childFacts {h} (n : ℕ) (t : Node) (ok : Good orderOps (h+1) t) :
    let ch:=rankChild n t
    Good orderOps h ch.tree ∧ ch.slot≤2 ∧ ch.tree.count≤t.count ∧ originalChild t ch.slot=ch.tree := by
  cases ok with
  | @two _ a b ag bg =>
    by_cases q : n≤a.count
    · simp only [pair,rankChild,if_pos q]; exact ⟨ag,by decide,by change a.count≤a.count+b.count;omega,rfl⟩
    · simp only [pair,rankChild,if_neg q]; exact ⟨bg,by decide,by change b.count≤a.count+b.count;omega,rfl⟩
  | @three _ a b c ag bg cg =>
    by_cases q : n≤a.count
    · simp only [triple,rankChild,if_pos q];exact ⟨ag,by decide,by change a.count≤a.count+b.count+c.count;omega,rfl⟩
    · by_cases w : n-a.count≤b.count
      · simp only [triple,rankChild,if_neg q,if_pos w];exact ⟨bg,by decide,by change b.count≤a.count+b.count+c.count;omega,rfl⟩
      · simp only [triple,rankChild,if_neg q,if_neg w];exact ⟨cg,by decide,by change c.count≤a.count+b.count+c.count;omega,rfl⟩
private theorem splitEquation {h} (n : ℕ) (t : Node) (ok : Good orderOps (h+1) t) :
    let ch := rankChild n t
    let z := split orderOps ch.tree ch.rank
    mergeCut t ch.slot z=split orderOps t n ∧
      splitCost orderOps ch.tree ch.rank+mergeCharge t ch.slot z=splitCost orderOps t n := by
  cases ok with
  | @two _ a b ag bg =>
    by_cases q : n≤a.count
    · cases e : split orderOps a n with | mk l r => simp [rankChild,pair,q,split,splitCost,mergeCut,mergeCharge,e];omega
    · cases e : split orderOps b (n-a.count) with | mk l r => simp [rankChild,pair,q,split,splitCost,mergeCut,mergeCharge,e];omega
  | @three _ a b c ag bg cg =>
    by_cases q : n≤a.count
    · cases e : split orderOps a n with | mk l r => simp [rankChild,triple,q,split,splitCost,mergeCut,mergeCharge,e];omega
    · by_cases w : n-a.count≤b.count
      · have nw : n≤a.count+b.count := by omega
        cases e : split orderOps b (n-a.count) with | mk l r => simp [rankChild,triple,q,w,nw,split,splitCost,mergeCut,mergeCharge,e];omega
      · have nw : ¬n≤a.count+b.count := by omega
        cases e : split orderOps c (n-a.count-b.count) with | mk l r => simp [rankChild,triple,q,w,nw,split,splitCost,mergeCut,mergeCharge,e];omega
private theorem path {R} (h : ℕ) (t : Node) (n : ℕ) (ok : Good orderOps h t) (space : t.count<R) :
    let v := rankRoute h t n
    let z := floorLeaves v.rank v.focus
    Good orderOps 0 v.focus ∧ v.parents.length=h ∧ linked R 0 v.focus v.parents ∧ endNode v.focus v.parents=t ∧
      folded z v.parents=split orderOps t n ∧ spent z v.parents+1=splitCost orderOps t n := by
  induction h generalizing t n with
  | zero =>
    refine ⟨ok,rfl,trivial,rfl,?_,?_⟩
    · cases ok with | leaf x => rfl
    · cases ok with | leaf x => rfl
  | succ h ih =>
    obtain ⟨good,slot,bound,child⟩ := childFacts n t ok
    have z := ih (rankChild n t).tree (rankChild n t).rank good (by omega)
    obtain ⟨fg,plen,ready,eNode,eq,cost⟩ := z
    let route := rankRoute h (rankChild n t).tree (rankChild n t).rank
    have ends := foldSnoc route.parents (floorLeaves route.rank route.focus) t (rankChild n t).slot
    obtain ⟨recEq,recCost⟩ := splitEquation n t ok
    change folded (floorLeaves route.rank route.focus) route.parents=_ at eq
    change spent (floorLeaves route.rank route.focus) route.parents+1=_ at cost
    change route.parents.length=h at plen
    change endNode route.focus route.parents=_ at eNode
    change linked R 0 route.focus route.parents at ready
    change _ ∧ (route.parents++[_]).length=_ ∧ linked _ _ _ (route.parents++[_]) ∧ endNode _ (route.parents++[_])=_ ∧
      folded _ (route.parents++[_])=_ ∧ spent _ (route.parents++[_])+1=_
    refine ⟨fg,by simp [plen],linkSnoc _ 0 _ _ _ ready (by simpa [plen] using ok) space slot (child.trans eNode.symm),endSnoc ..,?_,?_⟩
    · change folded (floorLeaves route.rank route.focus) (route.parents++[(t,(rankChild n t).slot)])=_
      rw [ends.1,eq];exact recEq
    · change spent (floorLeaves route.rank route.focus) (route.parents++[(t,(rankChild n t).slot)])+1=_
      rw [ends.2,eq];omega

private theorem upLoop {R B} (ps : List (Node×ℕ)) (top h : ℕ) (x : Node) (z : Table×Table) (s : NatState) (bf : B<R)
    (big : 128 ≤ top) (cap : top+123*spent z ps<R) (free : s.mem 6=top) (ready : linked R h x ps)
    (st : rankStack B R top s.mem (s.mem 34) ps) (ok : SoundBoth z) (p : Both B R top s z) (cov : optCount z.1+optCount z.2=x.count) :
    ∃ (cost words : ℕ) (d : NatState),cost≤187*spent z ps+1 ∧ words≤123*spent z ps ∧ BEval R splitAscent s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ Both B R (top+words) d (folded z ps) ∧
      SoundBoth (folded z ps) ∧ optCount (folded z ps).1+optCount (folded z ps).2=(endNode x ps).count ∧
      ∀j,j∉splitRegisters → (j<top ∨ top+words≤j) → d.mem j=s.mem j := by
  induction ps generalizing top h x z s with
  | nil =>
    change s.mem 34=0 at st
    exact ⟨1,0,s,by change 1≤1;decide,Nat.zero_le _,.stop ⟨by change 0<R;omega,⟨Or.inl (by decide),by omega⟩⟩
      (by change s.mem 34≤0;omega),rfl,rfl,free,p,ok,cov,fun _ _ _ => rfl⟩
  | cons a ps ih =>
    obtain ⟨t,i⟩:=a
    obtain ⟨good,cf,slot,child,ready⟩:=ready
    have hb := st.1
    have hl := stackFits ((t,i)::ps) st
    have charge := chargePos t i z
    simp only [spent] at cap ⊢
    obtain ⟨m,w,u,mt,wt,one,ui,uo,u6,up,ug,size,us,uf⟩ := pop t i ps z s bf good cf (by omega) free (by omega) st ok p (child ▸ cov)
    obtain ⟨n,v,d,nt,vt,rest,di,do',d6,dp,dg,popn,df⟩ := ih (top+w) (h+1) t (mergeCut t i z) u
      (by omega) (by omega) u6 ready us ug up size
    refine ⟨_,w+v,d,by omega,by omega,.more ⟨by change 0<R;omega,⟨Or.inl (by decide),by omega⟩⟩
      (by change 0<s.mem 34;omega) one rest,di.trans ui,do'.trans uo,by simpa [Nat.add_assoc] using d6,
      by simpa [folded,Nat.add_assoc] using dp,dg,popn,?_⟩
    intro j nr range
    exact (df _ nr (by omega)).trans (uf _ nr (by omega))

private theorem fringe {R B top} (s : NatState) (x : Node) (n : ℕ) (root : placed B R top s.mem (s.mem 38) (encode x))
    (reg : s.mem 35=n) (nf : n<R) (cap : top<R) :
    ∃ d : NatState,BEval R fringeProgram s 3 d ∧ d.input=s.input ∧ d.output=s.output ∧ Both B R top d (floorLeaves n x) ∧
      ∀j,j≠40 → j≠41 → d.mem j=s.mem j := by
  have p := before _ root
  have sm : (RangeTree.RAM.Expr.reg 35).small R s.mem := ⟨Or.inl (by decide),by omega⟩
  have ptr : (RangeTree.RAM.Expr.reg 38).small R s.mem := ⟨Or.inl (by decide),by omega⟩
  have zr : (0 : Expr).small R s.mem := by change 0<R;omega
  by_cases z : n=0
  · let u := s.put 40 0
    let d := u.put 41 (s.mem 38)
    have u38 : u.mem 38=s.mem 38 := by simp [u,NatState.put]
    have f (j : ℕ) (j40 : j≠40) (j41 : j≠41) : d.mem j=s.mem j := by simp [d,u,NatState.put,Function.update_of_ne,j40,j41]
    have second : BEval R (.set 41 (Expr.reg 38)) u 1 d := by
      change BEval _ _ _ _ (u.put 41 (s.mem 38));rw [←u38];exact .set ⟨Or.inl (by decide),by omega⟩
    have first : BEval R (.set 40 0) s 1 u := .set zr
    have exec : BEval R fringeProgram s 3 d := Executes.no (a:=(0 : Expr)) (b:=Expr.reg 35) (s:=s) ⟨zr,sm⟩ (by change s.mem 35≤0;omega) (.seq first second)
    refine ⟨d,exec,rfl,rfl,?_,f⟩
    rw [floorLeaves,if_pos z]
    refine ⟨by change d.mem 40=0;simp [d,u,NatState.put],?_⟩
    exact optTransport (some x) s d 38 41 root le_rfl (by simp [d,NatState.put]) (fun j hj _ => f j (by omega) (by omega))
  · let u := s.put 40 (s.mem 38)
    let d := u.put 41 0
    have f (j : ℕ) (j40 : j≠40) (j41 : j≠41) : d.mem j=s.mem j := by simp [d,u,NatState.put,Function.update_of_ne,j40,j41]
    have first : BEval R (.set 40 (Expr.reg 38)) s 1 u := .set ptr
    have second : BEval R (.set 41 0) u 1 d := .set (by change 0<R;omega)
    refine ⟨d,.yes ⟨zr,sm⟩ (by change 0<s.mem 35;omega) (.seq first second),rfl,rfl,?_,f⟩
    rw [floorLeaves,if_neg z]
    exact ⟨optTransport (some x) s d 38 40 root le_rfl (by simp [d,u,NatState.put]) (fun j hj _ => f j (by omega) (by omega)),
      by change d.mem 41=0;simp [d,NatState.put]⟩
private theorem seedSound {x h} (n : ℕ) (good : Good orderOps h x) : SoundBoth (floorLeaves n x) ∧
    optCount (floorLeaves n x).1+optCount (floorLeaves n x).2=x.count := by
  have noneGood : Sound orderOps (none : Table) := by simp [Sound]
  by_cases z : n=0
  · rw [floorLeaves,if_pos z];exact ⟨⟨noneGood,someSound good⟩,by simp [optCount]⟩
  · rw [floorLeaves,if_neg z];exact ⟨⟨someSound good,noneGood⟩,by simp [optCount]⟩

private theorem ordBound (h : ℕ) (t : Node) (n : ℕ) : (rankRoute h t n).rank≤n := by
  have pick (x : Node) (r : ℕ) : (rankChild r x).rank≤r := by
    cases x with
    | leaf => exact le_rfl
    | two _ _ _ a b => by_cases q : r≤a.count <;> simp [rankChild,q]
    | three _ _ _ a b c => by_cases q : r≤a.count <;> by_cases k : r-a.count≤b.count <;> simp [rankChild,q,k];omega
  induction h generalizing t n with | zero => exact le_rfl | succ h ih => exact (ih _ _).trans (pick t n)
private theorem catRoom : nativeCat.room := ⟨⟨by decide,by decide⟩,⟨⟨by decide,by decide⟩,native_balanced_signature_join.2,
    ⟨by decide,by decide⟩⟩,⟨by decide,by decide⟩⟩
private theorem callRoom (a b d : ℕ) (dh : d<64) : (catCall a b d).room :=
    ⟨⟨by decide,by change 64+1≤128;decide⟩,⟨by decide,by change 64+1≤128;decide⟩,catRoom,dh,by decide⟩
private theorem static : nativeSplit.room := by
  have progRoom (xs : List SplitAction) (limit : ∀i∈xs,i.dest<64) : (SplitPlan.emit xs).room := by
    induction xs with
    | nil => trivial
    | cons i is ih =>
      refine ⟨?_,ih (fun a ha => limit a (by simp [ha]))⟩
      have dst := limit i (by simp)
      cases i with
      | append a b d => exact callRoom a b d dst
      | project c d => exact ⟨dst,by cases c <;> decide⟩
  have r : (SplitPlan.emit SplitPlan.rightCut).room := progRoom _ (by intro i hi;simp [SplitPlan.rightCut] at hi;rcases hi with rfl|rfl <;> decide)
  have l : (SplitPlan.emit SplitPlan.leftCut).room := progRoom _ (by intro i hi;simp [SplitPlan.leftCut] at hi;rcases hi with rfl|rfl <;> decide)
  have m : (SplitPlan.emit SplitPlan.middleCut).room := progRoom _ (by intro i hi;simp [SplitPlan.middleCut] at hi;rcases hi with rfl|rfl|rfl|rfl <;> decide)
  have c : (SplitPlan.emit SplitPlan.lastCut).room := progRoom _ (by intro i hi;simp [SplitPlan.lastCut] at hi;rcases hi with rfl|rfl|rfl|rfl <;> decide)
  have parent : splitParent.room := ⟨⟨by decide,by decide⟩,r,⟨by decide,by decide⟩,l,⟨by decide,by decide⟩,m,c⟩
  have pop : splitPop.room := ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩,⟨by decide,by decide⟩,parent⟩
  have leaf : fringeProgram.room := by dsimp [fringeProgram,Cmd.room,Expr.need];decide
  exact ⟨⟨by decide,by decide⟩,native_signature_rank_routing.2,leaf,⟨by decide,by decide⟩,pop⟩

private theorem splitProof : NativeRankSplitSpec := by
  refine ⟨?_,static⟩
  intro R B top n h t s bf cap cf nf good free nr root
  have p := before _ root
  have big : 128 ≤ top := by omega
  let u := s.put 34 0
  have uf (j : ℕ) (ne : j≠34) : u.mem j=s.mem j := by simp [u,NatState.put,Function.update_of_ne ne]
  have init : BEval R (.set 34 0) s 1 u := .set (by change 0<R;omega)
  have old : placed B R top u.mem (u.mem 38) (encode t) := by rw [uf 38 (by decide)];exact monotonePlaced _ root le_rfl (fun j hj _ => uf j (by omega))
  obtain ⟨k,v,kt,down,vi,vo,v6,v35,pl,stack,vf⟩ := native_signature_rank_routing.1 R B top n h t [] u (by omega) cf nf good
    ((uf 6 (by decide)).trans free) ((uf 35 (by decide)).trans nr) old (by change u.mem 34=0;simp [u,NatState.put])
  simp only [List.append_nil] at stack
  let route := rankRoute h t n
  have ob := ordBound h t n
  obtain ⟨fg,_,linked,ended,eq,cost⟩ := path h t n good cf
  obtain ⟨d,seed,di,do',cut,df⟩ := fringe v route.focus route.rank pl v35 (by dsimp [route];omega) (by omega)
  have heap (j : ℕ) (hj : 128 ≤ j) (_ : j<top+3*h) : d.mem j=v.mem j := df j (by omega) (by omega)
  have st : rankStack B R (top+3*h) d.mem (d.mem 34) route.parents := by rw [df 34 (by decide) (by decide)];exact stackMove _ stack le_rfl heap
  have ⟨g,sz⟩ := seedSound route.rank fg
  change spent (floorLeaves route.rank route.focus) route.parents+1=_ at cost
  obtain ⟨m,w,e,mt,wt,up,ei,eo,e6,result,gs,popn,ef⟩ := upLoop route.parents (top+3*h) 0 route.focus (floorLeaves route.rank route.focus) d bf
    (by omega) (by omega) ((df 6 (by decide) (by decide)).trans v6) linked st g cut sz
  have total : top+3*h+w=top+(3*h+w) := by omega
  change folded (floorLeaves route.rank route.focus) route.parents=_ at eq
  change endNode route.focus route.parents=t at ended
  rw [eq,total] at result
  rw [eq] at gs
  rw [eq,ended] at popn
  refine ⟨_,3*h+w,e,by omega,by omega,.seq init (.seq down (.seq seed up)),ei.trans (di.trans vi),eo.trans (do'.trans vo),e6.trans total,
    result.1,result.2,gs.1,gs.2,popn,?_⟩
  intro j no range
  have nr : j∉rankRegs := by simp [splitRegisters,joinWorkRegs] at no;simp [rankRegs];tauto
  refine (ef j no (by omega)).trans ((df _ ?_ ?_).trans ((vf j nr (by omega)).trans (uf _ ?_)))
  all_goals simp [splitRegisters,joinWorkRegs] at no;tauto


theorem solution : NativeRankSplitSpec ∧ NativeOptionalAppendSpec := by
  refine ⟨splitProof,?_,fun _ _ => optCountCat,callRoom⟩
  intro R B top l r dst a b s al ah bl bh dl dh
  exact catRun (R:=R) (B:=B) (top:=top) l r dst al ah bl bh dl dh a b s
