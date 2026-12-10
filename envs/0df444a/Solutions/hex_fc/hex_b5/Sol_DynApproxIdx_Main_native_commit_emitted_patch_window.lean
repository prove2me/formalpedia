-- Prove2me | solution 1 for DynApproxIdx.Main.native_commit_emitted_patch_window
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:21:44.700351+00:00
-- url     : https://prove2.me/submissions/d428531a-e177-45eb-bc2e-8f681a02ce1b

import Definitions.hex_5e.hex_cf.Def_DynApproxIdx_Main_NativePatchWindowCommit
open DynBrooks DynApproxIdx.Main RangeTree.RAM NativePatchWindowLoad NativePatchWindowCommit
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 3200000

private theorem putEq (s : NatState) (r v i : ℕ) (neq : i≠r) : (s.put r v).mem i=s.mem i := by
  simp [NatState.put,Function.update_of_ne neq]

private theorem regStore {R addr r v : ℕ} (s : NatState) (as_:addr < R) (ah:128 ≤ addr) (reg_:r<64)
    (eq:s.mem r=v) (fit:v<R) : BEval R (.store (.lit addr) (reg r)) s 1 (s.put addr v) := by
  have run : BEval R (.store (.lit addr) (reg r)) s 1 _ := .store as_ (.inr ah) ⟨.inl reg_,eq.trans_lt fit⟩
  have eval : (reg r).eval s.mem=v := eq
  simpa only [Expr.eval,eq] using run

private theorem countStore {R start last n field : ℕ} (u : NatState) (fa:128 ≤ field) (fb:field < R) (rfit:6<R)
    (st:u.mem 61=start) (en:u.mem 59=last) (se:start+6*n=last) (fit:last<R) :
    BEval R (.store (.lit field) countOut) u 1 (u.put field n) := by
  have sm : countOut.small R u.mem :=
    ⟨⟨⟨.inl (by decide),en.trans_lt fit⟩,⟨.inl (by decide),st.trans_lt (by omega)⟩⟩,rfit⟩
  have read : countOut.eval u.mem=n := by
    change (u.mem 59-u.mem 61)/6=n
    rw [en,st,←se,Nat.add_sub_cancel_left]
    omega
  have run : BEval R (.store (.lit field) countOut) u 1 _ := .store fb (.inr fa) sm
  simpa only [read,Expr.eval] using run

theorem solution : NativePatchWindowCommit.Spec := by
  refine ⟨?_,?_⟩
  · intro R top root start last n which s cap tFit rFit lFit len r6 r50 r61 r59
    let f:=startField which
    let a:=s.put topField top
    let b:=a.put rootField root
    let c:=b.put f start
    let d:=c.put (f+1) n
    have fst : topField=136 := rfl
    have snd : rootField=137 := rfl
    have fLo : 151 ≤ f := by cases which <;> decide
    have fHi : f+1 ≤ 154 := by cases which <;> decide
    have ca (i : ℕ) (h:i≠topField) : a.mem i=s.mem i := putEq _ _ _ _ h
    have cb (i : ℕ) (h:i≠rootField) : b.mem i=a.mem i := putEq _ _ _ _ h
    have cc (i : ℕ) (h:i≠f) : c.mem i=b.mem i := putEq _ _ _ _ h
    have cd (i : ℕ) (h:i≠f+1) : d.mem i=c.mem i := putEq _ _ _ _ h
    have act0 : BEval R (.store (.lit topField) (reg 6)) s 1 a := regStore s (by omega) (by omega) (by decide) r6 tFit
    have act1 : BEval R (.store (.lit rootField) (reg 50)) a 1 b :=
      regStore a (by omega) (by omega) (by decide) ((ca _ (by omega)).trans r50) rFit
    have act2 : BEval R (.store (.lit f) (reg 61)) b 1 c :=
      regStore b (by omega) (by omega) (by decide) ((cb _ (by omega)).trans ((ca _ (by omega)).trans r61)) (by omega)
    have act3 : BEval R (.store (.lit (f+1)) countOut) c 1 d :=
      countStore c (by omega) (by omega) (by omega) ((cc _ (by omega)).trans ((cb _ (by omega)).trans ((ca _ (by omega)).trans r61)))
        ((cc _ (by omega)).trans ((cb _ (by omega)).trans ((ca _ (by omega)).trans r59))) len lFit
    refine ⟨d,.seq act0 (.seq act1 (.seq act2 act3)),?_,?_,?_,by change d.mem (f+1)=n; simp [d,NatState.put],rfl,rfl,?_⟩
    · rw [cd _ (by omega),cc _ (by omega),cb _ (by omega)];simp [a,NatState.put]
    · rw [cd _ (by omega),cc _ (by omega)];simp [b,NatState.put]
    · change d.mem f=start
      rw [cd _ (by omega)];simp [c,NatState.put]
    · exact fun i x y z k=>(cd i k).trans ((cc i z).trans ((cb i y).trans (ca i x)))
  · intro which
    cases which <;> dsimp [program,countOut,Cmd.room,Expr.need,startField] <;> decide
