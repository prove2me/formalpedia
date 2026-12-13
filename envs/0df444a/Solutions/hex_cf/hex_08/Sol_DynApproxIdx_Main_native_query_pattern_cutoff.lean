-- Prove2me | solution 1 for DynApproxIdx.Main.native_query_pattern_cutoff
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T15:54:39.593013+00:00
-- url     : https://prove2.me/submissions/b273ca8c-4f64-41d2-8498-6903985f0d48

import Definitions.hex_63.hex_06.Def_DynApproxIdx_Main_NativeQueryPatternCutoff

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeQueryPatternCutoff
open DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private structure V (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop where
  eval : e.eval s.mem=x
  small : e.small R s.mem

private theorem vr {R : ℕ} (s : NatState) (r v : ℕ) (hr : r<64) (eq : s.mem r=v) (bound : v<R) :
    V R s (reg r) v := ⟨eq,Or.inl hr,eq ▸ bound⟩
private theorem vlit {R : ℕ} (s : NatState) (v : ℕ) (bound : v<R) : V R s (.lit v) v := ⟨rfl,bound⟩
private theorem vadd {R : ℕ} {s : NatState} {a b : Expr} {x y : ℕ}
    (ha : V R s a x) (hb : V R s b y) : V R s (a+b) (x+y) :=
  ⟨by simp [Expr.eval,Op.nat,ha.eval,hb.eval],ha.small,hb.small⟩
private theorem vyes {R : ℕ} {s : NatState} {a b : Expr} {x y : ℕ} {p q : Cmd} {t : NatState}
    (ha : V R s a x) (hb : V R s b y) (lt : x<y) (run : BEval R p s 1 t) :
    BEval R (.ifLt a b p q) s 2 t := .yes ⟨ha.small,hb.small⟩ (ha.eval ▸ hb.eval ▸ lt) run
private theorem vno {R : ℕ} {s : NatState} {a b : Expr} {x y : ℕ} {p q : Cmd} {t : NatState}
    (ha : V R s a x) (hb : V R s b y) (le : y≤x) (run : BEval R q s 1 t) :
    BEval R (.ifLt a b p q) s 2 t := .no ⟨ha.small,hb.small⟩ (ha.eval ▸ hb.eval ▸ le) run

theorem solution : NativeQueryPatternCutoff.Spec := by
  constructor
  · intro R n k κ s input
    rcases input with ⟨⟨regBound,nBound,kBound⟩,⟨code,atN,atK⟩⟩
    have codeBound : κ.code<4 := by cases κ <;> simp [QKind.code]
    have v4 := vr (R:=R) s 4 (2+κ.code) (by decide) code (by omega)
    have v5 := vr (R:=R) s 5 n (by decide) atN nBound
    have v6 := vr (R:=R) s 6 k (by decide) atK kBound
    have four := vlit (R:=R) s 4 (by have := regBound; omega)
    cases κ <;> simp [QKind.code] at code
    · let d:=s.put 7 n
      have v4' : V R s (reg 4) 2 := by simpa [QKind.code] using v4
      have setD : BEval R (.set 7 (reg 5)) s 1 d := by
        change BEval R (.set 7 (reg 5)) s 1 (s.put 7 n)
        rw [←v5.eval]
        exact .set v5.small
      have run : BEval R program s 2 d := by
        exact vyes v4' four (by omega) setD
      refine ⟨d,run,?_,rfl,rfl,?_⟩
      · simp [d,NatState.put,ShortWindow.canEdit]
      · intro j hj; simp [d,NatState.put,Function.update_of_ne hj]
    · let d:=s.put 7 n
      have v4' : V R s (reg 4) 3 := by simpa [QKind.code] using v4
      have setD : BEval R (.set 7 (reg 5)) s 1 d := by
        change BEval R (.set 7 (reg 5)) s 1 (s.put 7 n)
        rw [←v5.eval]
        exact .set v5.small
      have run : BEval R program s 2 d := vyes v4' four (by omega) setD
      refine ⟨d,run,?_,rfl,rfl,?_⟩
      · simp [d,NatState.put,ShortWindow.canEdit]
      · intro j hj; simp [d,NatState.put,Function.update_of_ne hj]
    · let d:=s.put 7 (n+k)
      have v4' : V R s (reg 4) 4 := by simpa [QKind.code] using v4
      have sum := vadd v5 v6
      have setD : BEval R (.set 7 (reg 5+reg 6)) s 1 d := by
        change BEval R (.set 7 (reg 5+reg 6)) s 1 (s.put 7 (n+k))
        rw [←sum.eval]
        exact .set sum.small
      have run : BEval R program s 2 d := vno v4' four (by omega) setD
      refine ⟨d,run,?_,rfl,rfl,?_⟩
      · simp [d,NatState.put,ShortWindow.canEdit]
      · intro j hj; simp [d,NatState.put,Function.update_of_ne hj]
    · let d:=s.put 7 (n+k)
      have v4' : V R s (reg 4) 5 := by simpa [QKind.code] using v4
      have sum := vadd v5 v6
      have setD : BEval R (.set 7 (reg 5+reg 6)) s 1 d := by
        change BEval R (.set 7 (reg 5+reg 6)) s 1 (s.put 7 (n+k))
        rw [←sum.eval]
        exact .set sum.small
      have run : BEval R program s 2 d := vno v4' four (by omega) setD
      refine ⟨d,run,?_,rfl,rfl,?_⟩
      · simp [d,NatState.put,ShortWindow.canEdit]
      · intro j hj; simp [d,NatState.put,Function.update_of_ne hj]
  · dsimp [program,Cmd.room,Expr.need]
    decide
