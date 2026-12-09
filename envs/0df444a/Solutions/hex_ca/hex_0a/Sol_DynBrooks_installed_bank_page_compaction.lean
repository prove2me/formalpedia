-- Prove2me | solution 1 for DynBrooks.installed_bank_page_compaction
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:24:47.225599+00:00
-- url     : https://prove2.me/submissions/078e8b98-7ae8-4615-89b2-f274c50b89af

import Definitions.hex_3f.hex_c0.Def_DynBrooks_InstalledBankCompaction

open DynBrooks DynBrooks.PhysicalBankChanges

private theorem room {R B w z : ℕ} (fit : bankFits (sharedBankGuard R B) w z) :
    2*(sharedBankBase R B+sharedBankStride B*(2*z+2))<2^(w-1) := by
  apply lt_of_le_of_lt _ fit
  dsimp only [sharedBankGuard,sharedBankBase,sharedBankStride]
  ring_nf
  omega


private theorem coordinate (base stride f j : ℕ) :
    packedPageField base stride 0 f+2*stride*j=packedPageField base stride j f := by
  unfold packedPageField; ring

private theorem fieldBound {R B w z i f : ℕ} (h : bankFits (sharedBankGuard R B) w z)
    (hi : i ≤ 2*z+1) (hf : f < sharedBankStride B) :
    packedPageField (sharedBankBase R B) (sharedBankStride B) i f < 2^w := by
  have maxAddr := room h
  have bigger : 2^(w-1)≤2^w := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have m := Nat.mul_le_mul_left (sharedBankStride B) hi
  unfold packedPageField
  nlinarith only [maxAddr,bigger,m,hf]

private theorem disjointFields {base stride i j f g : ℕ} (hf : f < stride) (hg : g < stride) (different : f≠g) :
    packedPageField base stride i f≠packedPageField base stride j g := by
  intro eq
  have small : stride*i+f=stride*j+g := by unfold packedPageField at eq; nlinarith only [eq]
  have z := congrArg (·%stride) small
  exact different (by simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hg] using z)

private theorem row_disjoint {base stride m i j : ℕ} (hm : m ≤ stride) (hij : i< j) :
    packedPageField base stride i 0 + 2*m ≤ packedPageField base stride j 0 := by
  have h := Nat.mul_le_mul_left stride (show i+1≤ j by omega)
  unfold packedPageField
  nlinarith only [h,hm]

private theorem at_row {base stride m i j f : ℕ} (hm : m ≤ stride) (hf : f < m) :
    inPage (packedPageField base stride i f) (packedPageField base stride j 0) m ↔ i=j := by
  have eq : packedPageField base stride i f=packedPageField base stride i 0+2*f := by simp [packedPageField]
  rw [eq]
  constructor
  · intro ⟨_,lo,hi⟩
    rcases lt_trichotomy i j with h|h|h
    · have h' := row_disjoint (base:=base) hm h
      omega
    · exact h
    · have h' := row_disjoint (base:=base) hm h
      omega
  · rintro rfl
    unfold inPage
    refine ⟨by simp [packedPageField,Nat.add_mod],by omega,by omega⟩

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

private def prepOps (R B : ℕ) : List BankWordAction :=
  [.literal 16 (2*sharedBankStride B),.mul 18 (last R B) 16,.mul 14 (row R B) 16,
   .literal 12 (2*sharedBankBase R B),.add 2 18 12,.add 4 14 12,.literal 16 (8*B),
   .add 18 2 16,.load 10 18,.copy 12 (bucket R B),.literal 6 2,.sub 8 8 8]
private def copyOps : ℕ → List BankWordAction
  | 0 => [.store 10 14,.store 12 8]
  | t+1 => [.load 0 2,.store 4 0,.store 2 8,.add 2 2 6,.add 4 4 6]++copyOps t
private theorem copy_code (n : ℕ) : BankWordAction.code (copyOps n)=relocatePageBlock n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [copyOps,BankWordAction.code,List.flatMap_append,relocatePageBlock]
    exact congrArg (fun L => [.load 0 2,.store 4 0,.store 2 8,.add 2 2 6,.add 4 4 6]++L) ih
private theorem link_eq (R B e : ℕ) :
    (compact R B).emit e=BankWordAction.code (prepOps R B) ++ relocatePageBlock (4*B+1) := by
  simp [compact,RelocatableBankBlock.chain,RelocatableBankBlock.seq,RelocatableBankBlock.simple,
    RelocatableBankBlock.literal,prepOps,BankWordAction.code,BankWordAction.emit,List.append_assoc]
private theorem valid_copy (n : ℕ) : ∀ a∈copyOps n,a.valid := by
  induction n with
  | zero => simp [copyOps,BankWordAction.valid]
  | succ n ih => intro a ha;simp only [copyOps,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at ha
                 rcases ha with (rfl|rfl|rfl|rfl|rfl)|h <;> first | trivial | exact ih _ h
private theorem valid_prep (R B : ℕ) : ∀ a∈prepOps R B,a.valid := by
  intro a ha
  simp only [prepOps,List.mem_cons,List.mem_nil_iff,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [BankWordAction.valid]
private theorem prep_mem {w} (R B n i : ℕ) (m : ℕ → BitVec w) (hb : 0< B) (le : i≤ n)
    (fit : bankFits (sharedBankGuard R B) w n)
    (old : m (last R B)=BitVec.ofNat w n) (dst : m (row R B)=BitVec.ofNat w i) :
    let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
    let t := BankWordAction.execute (prepOps R B) m
    t 2=BitVec.ofNat w (F n 0) ∧ t 4=BitVec.ofNat w (F i 0) ∧
    t 6=BitVec.ofNat w 2 ∧ t 8=0 ∧ t 10=m (F n (4*B)) ∧ t 12=m (bucket R B) ∧
    t 14=BitVec.ofNat w (2*sharedBankStride B*i) ∧
    ∀a, a∉({0,2,4,6,8,10,12,14,16,18} : Finset ℕ) → t a=m a := by
  let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
  have bound : F n (4*B)<2^w := fieldBound fit (by omega) (by dsimp [sharedBankStride];omega)
  have ex (j : ℕ) : j*(2*sharedBankStride B)+2*sharedBankBase R B=F j 0 := by dsimp [F,packedPageField];ring
  have eh : F n 0+8*B=F n (4*B) := by dsimp [F,packedPageField];ring
  have eo : i*(2*sharedBankStride B)=2*sharedBankStride B*i := Nat.mul_comm ..
  have big (j f : ℕ) : 32 ≤ F j f := by dsimp [F,packedPageField,sharedBankBase];omega
  have b1 : 32 ≤ last R B := big _ _
  have b2 : 32 ≤ row R B := big _ _
  have b3 : 32 ≤ bucket R B := big _ _
  have b4 := big n (4*B)
  have notTemp (j r : ℕ) (hj : 32 ≤ j) (hr : r<32) : j≠r := by omega
  dsimp only
  constructor
  · simp [prepOps,BankWordAction.execute,BankWordAction.applyMem,Function.update_of_ne (notTemp _ _ b1 (by decide : 16<32)),
      Function.update_of_ne (notTemp _ _ b1 (by decide : 0<32)),old,BitVec.ofNat_add_ofNat,BitVec.ofNat_mul_ofNat,ex];rfl
  constructor
  · simp [prepOps,BankWordAction.execute,BankWordAction.applyMem,Function.update_apply,show row R B≠0 by omega,show row R B≠16 by omega,
      show row R B≠18 by omega,dst,BitVec.ofNat_add_ofNat,BitVec.ofNat_mul_ofNat,ex];rfl
  constructor
  · simp [prepOps,BankWordAction.execute,BankWordAction.applyMem]
  constructor
  · simp [prepOps,BankWordAction.execute,BankWordAction.applyMem]
  constructor
  · simp [prepOps,BankWordAction.execute,BankWordAction.applyMem,Function.update_apply,show last R B≠0 by omega,show last R B≠16 by omega,
      old,BitVec.ofNat_add_ofNat,BitVec.ofNat_mul_ofNat,ex,eh,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,
      show F n (4*B)≠0 by omega,show F n (4*B)≠2 by omega,show F n (4*B)≠4 by omega,show F n (4*B)≠12 by omega,
      show F n (4*B)≠14 by omega,show F n (4*B)≠16 by omega,show F n (4*B)≠18 by omega];rfl
  constructor
  · simp [prepOps,BankWordAction.execute,BankWordAction.applyMem,Function.update_apply,show bucket R B≠0 by omega,show bucket R B≠2 by omega,
      show bucket R B≠4 by omega,show bucket R B≠10 by omega,show bucket R B≠12 by omega,show bucket R B≠14 by omega,
      show bucket R B≠16 by omega,show bucket R B≠18 by omega]
  constructor
  · simp [prepOps,BankWordAction.execute,BankWordAction.applyMem,Function.update_apply,show row R B≠0 by omega,show row R B≠16 by omega,
      show row R B≠18 by omega,dst,BitVec.ofNat_mul_ofNat,eo]
  intro a ha;simp at ha
  simp [prepOps,BankWordAction.execute,BankWordAction.applyMem,Function.update_of_ne,ha]
private theorem copy_len (m : ℕ) : (relocatePageBlock m).length=5*m+2 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [relocatePageBlock,ih];omega
private theorem in_iff (base stride j n f m : ℕ) (hm : m≤ stride) (h : f< stride) :
    inPage (packedPageField base stride j f) (packedPageField base stride n 0) m ↔ j=n ∧ f< m := by
  by_cases small : f< m
  · simp [at_row hm small,small]
  · have notIn : ¬inPage (packedPageField base stride j f) (packedPageField base stride n 0) m := by
      intro hx
      have wide : inPage (packedPageField base stride j f) (packedPageField base stride n 0) stride :=
        ⟨hx.1,hx.2.1,by have := hx.2.2;omega⟩
      obtain rfl := (at_row le_rfl h).mp wide
      unfold inPage packedPageField at hx
      omega
    simp [small,notIn]
theorem solution (hops : NativeWordActionsSpec) (move : RelocatePageSpec) : InstalledBankCompactionSpec := by
  intro R B e w n i P ω s;dsimp only;intro hb ip limit fit pc link ls rs nodd iodd
  let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
  let m := 4*B+1
  let src := F n 0
  let dst := F i 0
  let moved := (s.mem (F n (4*B))).toNat
  let retired := (s.mem (bucket R B)).toNat
  let h := (BankWordAction.code (prepOps R B)).length
  let mid := run P ω s h
  let t := (compact R B).size
  have shape := link_eq R B e
  have both := link
  rw [shape] at both
  have head := hops (prepOps R B) (valid_prep R B) P e w ω s pc (leftCode both)
  have lengthEq : t=h+(5*m+2) := by
    change (compact R B).size=_
    rw [←(compact R B).length e,shape,List.length_append,copy_len]
  have midpc : mid.pc=e+h := head.2 _ le_rfl
  have midmem : mid.mem=BankWordAction.execute (prepOps R B) s.mem := head.1
  have ready := prep_mem R B n i s.mem hb limit fit ls rs
  rw [←midmem] at ready
  obtain ⟨r2,r4,r6,r8,r10,r12,r14,frame⟩ := ready
  have large (j g : ℕ) : 32 ≤ F j g := by dsimp [F,sharedBankBase,packedPageField];omega
  have mfit : m ≤ sharedBankStride B := by dsimp [m,sharedBankStride];omega
  have compatible : src=dst ∨ src+2*m≤ dst ∨ dst+2*m≤ src := by
    by_cases same : i=n
    · exact Or.inl (by simp [src,dst,same])
    · exact Or.inr (Or.inr (row_disjoint mfit (by omega : i< n)))
  have bounds (j : ℕ) (hj : j< m) : src+2*j<2^w ∧ dst+2*j<2^w := by
    have B1 : F n j < 2^w := fieldBound fit (by omega) (by omega)
    have B2 : F i j < 2^w := fieldBound fit (by omega) (by omega)
    simpa [src,dst,F,packedPageField] using And.intro B1 B2
  have tail : PackedCodeAt P (e+h) (relocatePageBlock m) := rightCode both
  have seg := move P (e+h) m (fun j hj => tail j (by rw [copy_len];exact hj)) w ω mid src dst moved retired midpc r2 r4 r6 r8
    (congrArg BitVec.toNat r10) (congrArg BitVec.toNat r12) nodd iodd (by have := large n 0;dsimp [src];omega)
    (by have := large i 0;dsimp [dst];omega) (by simp [src,F,packedPageField]) (by simp [dst,F,packedPageField]) compatible bounds
  dsimp only at seg
  obtain ⟨_,_,_,raw,_⟩ := seg
  have clocks : ∀u≤ t,(run P ω s u).pc=e+u := by
    let ops := prepOps R B ++ copyOps m
    have represent : BankWordAction.code ops=(compact R B).emit e := by
      rw [shape,←copy_code m];simp [ops,BankWordAction.code,List.flatMap_append]
    have valid : ∀ x∈ops,x.valid := by
      intro x hx; exact (List.mem_append.mp hx).elim (valid_prep R B x) (valid_copy m x)
    have ans := (hops ops valid P e w ω s pc (represent.symm ▸ link)).2
    simpa only [represent,(compact R B).length] using ans
  refine ⟨?_,?_,?_,clocks⟩
  · intro a odd
    have outside (z : ℕ) : ¬inPage a z m := fun q => by have := q.1;omega
    have away : a∉({0,2,4,6,8,10,12,14,16,18} : Finset ℕ) := by simp;omega
    change (run P ω s t).mem a=_
    rw [lengthEq,forward,raw a (by omega) (by omega) (by omega)]
    simp only [relocatedRead,if_neg (outside _),r14,frame _ away];rfl
  · intro j f hf
    let a := F j f
    have even : a%2=0 := by simp [a,F,packedPageField,Nat.add_mod]
    have big := large j f
    have hr : a≠retired := by have ro : retired%2=1 := iodd;omega
    have hm : a≠moved := by have mo : moved%2=1 := nodd;omega
    have away (x : ℕ) (lo : 32≤ x) : x∉({0,2,4,6,8,10,12,14,16,18} : Finset ℕ) := by simp;omega
    change (run P ω s t).mem (F j f)=_
    rw [lengthEq,forward,raw _ (by omega) (by omega) (by omega),relocatedRead,if_neg hr,if_neg hm]
    have sl : inPage a src m ↔ j=n ∧ f< m := in_iff _ _ _ _ _ _ mfit hf
    have dl : inPage a dst m ↔ j=i ∧ f< m := in_iff _ _ _ _ _ _ mfit hf
    change (if inPage a src m then _ else if inPage a dst m then _ else _) = _
    simp only [sl,dl]
    by_cases lo : f≤4*B
    · have low : f< m := by dsimp [m];omega
      simp only [low,and_true,if_pos lo]
      by_cases last : j=n
      · simp [last]
      by_cases dest : j=i
      · subst j
        have addr : src+(F i f-dst)=F n f := by simp [src,dst,F,packedPageField]
        simp [last,a,addr,frame _ (away _ (large n f))];rfl
      · simp [last,dest,frame _ (away _ big),a];rfl
    · have high : ¬f< m := by dsimp [m];omega
      simp [high,lo,frame _ (away _ big),a];rfl
  · intro a lo even avoid
    have gone (u : ℕ) (up : 0< u) : ¬inPage a (F u 0) m := by
      rintro ⟨_,start,finish⟩
      let g := (a-F u 0)/2
      have ev : F u 0%2=0 := by simp [F,packedPageField,Nat.add_mod]
      have gf : g≤4*B := by dsimp [g,m] at *;omega
      have eq : a=F u g := by
        have d : F u g=F u 0+2*g := by simp [F,packedPageField]
        rw [d];dsimp [g];omega
      exact avoid u up g gf eq
    have ro : retired%2=1 := iodd
    have mo : moved%2=1 := nodd
    change (run P ω s t).mem a=_
    rw [lengthEq,forward,raw a (by omega) (by omega) (by omega),relocatedRead,if_neg (by omega : a≠retired),
      if_neg (by omega : a≠moved),if_neg (gone n (by omega)),if_neg (gone i ip)]
    exact frame a (by simp;omega)
