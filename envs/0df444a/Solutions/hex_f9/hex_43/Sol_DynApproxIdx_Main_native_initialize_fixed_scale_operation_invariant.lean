-- Prove2me | solution 1 for DynApproxIdx.Main.native_initialize_fixed_scale_operation_invariant
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T01:52:05.445133+00:00
-- url     : https://prove2.me/submissions/8a776f11-df25-4f92-9311-6a197e14a7c7

import Definitions.hex_fa.hex_93.Def_DynApproxIdx_Main_NativeBootFixedScaleInvariant
import Theorems.hex_32.hex_57.Thm_DynApproxIdx_Main_native_fixed_scale_initialization
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.FixedScaleController DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.FixedScaleDispatch (machine startPc endPc)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (Invariant editHistory)
set_option maxHeartbeats 2600000

private def supported {w} (c : Config w) := ∀ j,c.mem j≠0 → j∈c.written
private theorem step_cells {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (c : Config w) (old : supported c) :
    supported (step P ω c) ∧ (step P ω c).written.card ≤ c.written.card+1 := by
  have unchanged {z : Config w} (m : z.mem=c.mem) (w : z.written=c.written) : supported z ∧ z.written.card ≤ c.written.card+1 := by
    unfold supported at *;rw [m,w];exact ⟨old,by omega⟩
  have changed {z : Config w} (p : ℕ) (v : BitVec w) (m : z.mem=Function.update c.mem p v) (w : z.written=insert p c.written) :
      supported z ∧ z.written.card ≤ c.written.card+1 := by
    unfold supported;rw [m,w];refine ⟨?_,Finset.card_insert_le ..⟩
    intro j nonzero;by_cases eq : j=p
    · exact Finset.mem_insert.mpr (Or.inl eq)
    · rw [Function.update_of_ne eq] at nonzero;exact Finset.mem_insert_of_mem (old j nonzero)
  unfold step
  cases h : P[c.pc]? with
  | none=>exact unchanged rfl rfl
  | some ins=>
    cases ins
    all_goals first | exact unchanged rfl rfl | exact changed _ _ rfl rfl | skip
    all_goals (try dsimp only); split <;> first | exact unchanged rfl rfl | exact changed _ _ rfl rfl
private theorem from_empty_cells {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (input : List ℕ) (t : ℕ) :
    ∃ n : ℕ,usedCells (run P ω (initConfig w input) t)=(n:ℕ∞) ∧ n ≤ t := by
  classical
  have reached : supported (run P ω (initConfig w input) t) ∧ (run P ω (initConfig w input) t).written.card ≤ t := by
    induction t with
    | zero=>exact ⟨fun _ h=>False.elim (h rfl),by rfl⟩
    | succ t ih=>
      change supported ((step P ω)^[t+1] (initConfig w input)) ∧ ((step P ω)^[t+1] (initConfig w input)).written.card ≤ t+1
      rw [Function.iterate_succ_apply'];obtain ⟨a,b⟩:=step_cells P ω _ ih.1;exact ⟨a,b.trans (Nat.add_le_add_right ih.2 _)⟩
  let c:=run P ω (initConfig w input) t
  let S:=c.written.filter (fun j=>c.mem j≠0)
  have ext : {j | c.mem j≠0}=(↑S : Set ℕ) := by
    ext j;change c.mem j≠0 ↔ j∈S;simp only [S,Finset.mem_filter];exact ⟨fun h=>⟨reached.1 j h,h⟩,And.right⟩
  exact ⟨S.card,by change {j | c.mem j≠0}.encard=_;rw [ext,Set.encard_coe_eq_coe_finsetCard],(Finset.card_filter_le ..).trans reached.2⟩

private theorem rowsOff (s : ℕ) : Nat.clog 2 s ≤ s :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr (by have z : s < 2^s := Nat.lt_two_pow_self;omega)

private theorem lin_ticks (b p s : ℕ) (pos : 1 ≤ s) :
    initTicks b p s ≤ (4+42*(b+16)+p+32)*s := by
  have log:=rowsOff s
  have major:=Nat.mul_le_mul_left (b+16) log
  have extra : p+32 ≤ (p+32)*s := Nat.le_mul_of_pos_right _ pos
  unfold initTicks rounds;nlinarith only [log,major,extra]

private def exponent (b p : ℕ) := p+2+Nat.clog 2 (2*(72+12*(b+16))*(256+60*(b+16))+101)
private theorem width_room (b p s : ℕ) (size : 2 ≤ s) :
    let E:=exponent b p;let σ:=(s+3)^E
    2*rectangleBase (arenaSize b p s) (levels b s)+100 < cap σ ∧ Nat.clog 2 (σ+3) ≤ (E+1)*Nat.clog 2 (s+3) := by
  let x:=s+3;let A:=256+60*(b+16);let D:=72+12*(b+16);let C:=2*D*A+101
  let E:=p+2+Nat.clog 2 C
  have xp : 2 ≤ x := by dsimp [x];omega
  have log:=rowsOff s
  have B : 256+60*(b+16)*s ≤ A*x := by dsimp [A,x];nlinarith only [Nat.zero_le b,Nat.zero_le s]
  have H := Nat.mul_le_mul_left (b+16) log
  have hh : 72+2*levels b s ≤ D*x := by unfold levels rounds;dsimp [D,x];nlinarith only [H,Nat.zero_le b,Nat.zero_le s]
  have M : rectangleBase (arenaSize b p s) (levels b s) ≤ D*A*x^(p+2) := calc
    _ ≤ (D*x)*(A*x*x^p) := Nat.mul_le_mul hh (Nat.mul_le_mul_right _ B)
    _ = D*A*x^(p+2) := by rw [pow_add];ring
  have cbox : C ≤ x^Nat.clog 2 C := (Nat.le_pow_clog (by decide) C).trans (Nat.pow_le_pow_left xp _)
  have baseline : 1 ≤ x^(p+2) := Nat.one_le_pow _ _ (by omega)
  have σbig : 2*rectangleBase (arenaSize b p s) (levels b s)+100 < x^E := calc
    _ < C*x^(p+2) := by dsimp [C];nlinarith only [M,baseline]
    _ ≤ x^E := by change C*x^(p+2) ≤ x^((p+2)+Nat.clog 2 C);rw [pow_add x (p+2),Nat.mul_comm (x^(p+2))];exact Nat.mul_le_mul_right _ cbox
  have capBig : x^E ≤ cap (x^E) := (Nat.le_add_right (x^E) 3).trans (Nat.le_self_pow (by decide) (x^E+3))
  change 2*rectangleBase (arenaSize b p s) (levels b s)+100 < cap (x^E) ∧ Nat.clog 2 (x^E+3) ≤ (E+1)*Nat.clog 2 x
  refine ⟨σbig.trans_le capBig,(Nat.clog_le_iff_le_pow (by decide)).mpr ?_⟩
  have positive : 1 ≤ x^E := Nat.one_le_pow _ _ (by omega)
  have x5 : 5 ≤ x := by dsimp [x];omega
  calc x^E+3 ≤ x^(E+1) := by rw [pow_succ];nlinarith only [positive,x5]
       _ ≤ (2^Nat.clog 2 x)^(E+1) := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) x) _
       _ = 2^((E+1)*Nat.clog 2 x) := by rw [←pow_mul,Nat.mul_comm]

private theorem finished_time {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (c : Config w) (n : ℕ)
    (last : IsCompleted P (run P ω c n)) (first : ∀j,j < n → ¬IsCompleted P (run P ω c j)) :
    DynBrooks.time P ω c=n ∧ complete P ω c=some (run P ω c n) := by
  classical
  have found : ∃j,IsCompleted P (run P ω c j) := ⟨n,last⟩
  have equal : Nat.find found=n := (Nat.find_eq_iff found).mpr ⟨last,first⟩
  constructor
  · apply le_antisymm
    · exact (iInf_le_of_le n (iInf_le_of_le last le_rfl))
    · apply le_iInf;intro j;apply le_iInf;intro ended
      exact ENat.natCast_le_natCast.mpr (by by_contra h;exact first j (by omega) ended)
  · simp [complete,found,equal]


private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code, Block.size, *] <;> omega

private theorem atStart (b p : ℕ) (updates queries : ℕ→Program) :
    At (machine b p updates queries) 0 ((initProgram b p).emit.code 0) := by
  intro i hi
  unfold machine
  rw [Nat.zero_add,List.append_assoc,List.append_assoc,List.getElem?_append_left hi]

private theorem atRead (b p : ℕ) (u q : ℕ→Program) :
    (machine b p u q)[startPc b p]?=some (.read 0) := by
  let e:=startPc b p
  let a:=endPc e
  let h:=a+(u a).length
  let F:=(initProgram b p).emit.code 0
  let G:=FixedScaleDispatch.routine e a h
  let rest:=G++(u a++q h)
  have fsize : F.length=e := blen _ _
  have shape : machine b p u q=F++rest := by simp only [machine,F,rest,G,h,a,e,List.append_assoc]
  have at_ : At (machine b p u q) e G := by
    intro j small;rw [shape,←fsize,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    exact List.getElem?_append_left small
  exact (at_ 0 (by unfold G FixedScaleDispatch.routine;rw [List.length_append];simp)).trans (by rfl)

theorem solution : NativeBootFixedScaleInvariant.Spec := by
  intro b power
  let code:=initProgram b power
  let E:=exponent b power
  let d:=8*(code.degree+1)*(E+1)
  let A:=4+42*(b+16)+power+32
  let C:=(code.emit.size+2)*A
  refine ⟨d,C,by dsimp [C,A];positivity,?_⟩
  intro scale k w updates queries σ image η large kfit width imageEmpty P
  let source:=(scale+3)^E
  let c:=initConfig w [k,scale]
  let s:=FixedScaleController.observe c
  obtain ⟨cap,clog⟩:=width_room b power scale large
  have generous : 8*(code.degree+1)*Nat.clog 2 (source+3) ≤ w := calc
    _ ≤ 8*(code.degree+1)*((E+1)*Nat.clog 2 (scale+3)) := Nat.mul_le_mul_left _ clog
    _ = d*Nat.clog 2 (scale+3) := by dsimp [d];ring
    _ ≤ w := width
  have init := native_fixed_scale_initialization b power
  obtain ⟨k',out,work,cost,result⟩:=init.2.1 k scale (RangeTree.RAM.cap source) s [] rfl large kfit cap
  have matchIn : Matches s (view c) := ⟨fun _ _=>rfl,rfl,rfl⟩
  obtain ⟨n,nt,done,matchOut,range,coins⟩:=native_command_link code init.1 source w generous s out k' work P η 0 c rfl
    (atStart b power updates queries) matchIn
  let z:=run P η c n
  obtain ⟨drop,same,head,rows,frame⟩:=result
  have pc : z.pc=startPc b power := by simpa [startPc,code] using done
  have noInput : z.input=[] := matchOut.input.trans drop
  have ending : IsCompleted P z := ⟨⟨0,pc.symm ▸ atRead b power updates queries⟩,noInput⟩
  obtain ⟨clock,complete⟩:=finished_time P η c n ending (fun i hi=>(range i hi).2.2)
  have initImage : Initialized b power k scale s (FixedScaleController.observe z) := by
    refine ⟨noInput,matchOut.output.trans same,?_,?_,?_⟩
    · intro j;exact (matchOut.mem _ (Or.inr (by unfold header;omega))).trans (head j)
    · intro j h
      obtain ⟨l,r⟩:=rows j h
      exact ⟨fun i=>(matchOut.mem _ (Or.inr (by unfold rowAddress directory;omega))).trans (l i),
        fun i=>(matchOut.mem _ (Or.inr (by unfold rowAddress directory;omega))).trans (r i)⟩
    · intro j ext lb outH outD;exact (matchOut.mem j ext).trans (frame j ext lb outH outD)
  have linear : n ≤ C*scale := calc
    _ ≤ (code.emit.size+2)*initTicks b power scale := nt.trans (Nat.mul_le_mul_left _ cost)
    _ ≤ (code.emit.size+2)*(A*scale) := Nat.mul_le_mul_left _ (lin_ticks b power scale (by omega))
    _ = C*scale := by dsimp [C];ring
  have capPeak (j : ℕ) (hj : j≤n) : LeReal (usedCells (run P η c j)) ((C:ℝ)*scale) := by
    obtain ⟨cells,cellsEq,howMany⟩:=from_empty_cells P η [k,scale] j
    exact ⟨cells,cellsEq,by exact_mod_cast howMany.trans (hj.trans linear)⟩
  have coins0 : z.coinPos=0 := (coins n le_rfl).1
  have header0 := initImage.2.2.1
  refine ⟨n,z,linear,⟨complete,clock,capPeak⟩,pc,noInput,?_,?_⟩
  · have H0 := header0 (0 : Fin 13)
    have H2 := header0 (2 : Fin 13)
    have H3 := header0 (3 : Fin 13)
    exact ⟨H0,H3,H2⟩
  · rw [coins0]
    exact imageEmpty z initImage coins0
