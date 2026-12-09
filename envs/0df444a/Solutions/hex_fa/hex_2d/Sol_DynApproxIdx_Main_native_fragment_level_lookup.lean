-- Prove2me | solution 1 for DynApproxIdx.Main.native_fragment_level_lookup
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:16:38.400839+00:00
-- url     : https://prove2.me/submissions/168628bc-8324-4583-b821-b1fa8338c8eb

import Definitions.hex_4c.hex_13.Def_DynApproxIdx_Main_NativeFragmentLookup
import Theorems.hex_ac.hex_a1.Thm_DynApproxIdx_Main_indexed_fragment_level

open DynApproxIdx.Main DynBrooks

private def Frame {w : ℕ} (p : ℕ) (a b : Config w) : Prop :=
  b.input=a.input ∧ b.output=a.output ∧ b.coinPos=a.coinPos ∧
  ∀ i, i < p ∨ p+8 ≤ i → b.mem i=a.mem i

private theorem refFrame {w p : ℕ} (c : Config w) : Frame p c c :=
  ⟨rfl,rfl,rfl,fun _ _ => rfl⟩

private theorem transFrame {w p : ℕ} {a b d : Config w} (h : Frame p a b) (g : Frame p b d) : Frame p a d :=
  ⟨g.1.trans h.1,g.2.1.trans h.2.1,g.2.2.1.trans h.2.2.1,
    fun i hi => (g.2.2.2 i hi).trans (h.2.2.2 i hi)⟩

private structure Seg {w : ℕ} (p : ℕ) (R : Program) (ω : ℕ → BitVec w) (a : Config w) (n : ℕ) (b : Config w) : Prop where
  last : run R ω a n = b
  ready : ∀ t < n, ¬IsCompleted R (run R ω a t)
  frame : ∀ t ≤ n, Frame p a (run R ω a t)

private theorem lastFrame {w p n : ℕ} {R : Program} {ω : ℕ → BitVec w} {a b : Config w}
    (h : Seg p R ω a n b) : Frame p a b := by simpa only [h.last] using h.frame n (le_refl n)

private theorem addRun {w : ℕ} (R : Program) (ω : ℕ → BitVec w) (a : Config w) (t z : ℕ) :
    run R ω a (t+z) = run R ω (run R ω a t) z := by
  rw [Nat.add_comm t z,run,Function.iterate_add_apply]
  rfl

private theorem chain {w p n m : ℕ} {R : Program} {ω : ℕ → BitVec w} {a b c : Config w}
    (h : Seg p R ω a n b) (g : Seg p R ω b m c) : Seg p R ω a (n+m) c := by
  refine ⟨by rw [addRun,h.last,g.last],?_,?_⟩
  · intro t ht
    by_cases e : t < n
    · exact h.ready _ e
    · have eq : t = n+(t-n) := by omega
      rw [eq,addRun,h.last]
      exact g.ready _ (by omega)
  · intro t ht
    by_cases e : t ≤ n
    · exact h.frame _ e
    · have eq : t = n+(t-n) := by omega
      rw [eq,addRun,h.last]
      exact transFrame (lastFrame h) (g.frame _ (by omega))

private def permitted (p : ℕ) : Instr → Prop
  | .one r | .add r _ _ | .sub r _ _ | .load r _ => p ≤ r ∧ r < p+8
  | .bltz _ _ | .jmp _ => True
  | _ => False

private theorem atTick {w p : ℕ} {R : Program} {ω : ℕ → BitVec w} {a b : Config w} {inst : Instr}
    (fetch : R[a.pc]?=some inst) (ok : permitted p inst) (move : step R ω a=b) :
    Seg p R ω a 1 b := by
  refine ⟨move,?_,?_⟩
  · intro t ht
    have e : t=0 := by omega
    subst t; change ¬ IsCompleted R a
    cases inst <;> simp_all [permitted,IsCompleted]
  · intro t ht
    interval_cases t
    · exact refFrame _
    · change Frame p a (step R ω a)
      have put (i : ℕ) (x : BitVec w) (hi : p ≤ i ∧ i < p+8) : Frame p a (a.assign i x) := by
        refine ⟨rfl,rfl,rfl,?_⟩
        intro j hj
        have ne : j≠i := by omega
        simp [Config.assign,Function.update_of_ne ne]
      cases inst with
      | one _ | add _ _ _ | sub _ _ _ | load _ _ =>
        simp only [step,fetch]; exact put _ _ ok
      | bltz i l => simp only [step,fetch]; split <;> exact refFrame a
      | jmp _ => simp only [step,fetch]; exact refFrame a
      | _ => exact False.elim ok

private theorem difference_sign {w : ℕ} (a b : BitVec w) (h : a.msb = b.msb) :
    (a-b).msb = decide (a.toNat < b.toNat) := by
  cases w with
  | zero =>
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    simp [ha,hb]
  | succ n =>
    have ha := a.toNat_lt_twoPow_of_le (Nat.le_refl _)
    have hb := b.toNat_lt_twoPow_of_le (Nat.le_refl _)
    rw [BitVec.msb_eq_decide, BitVec.msb_eq_decide, decide_eq_decide] at h
    rw [BitVec.msb_eq_decide, decide_eq_decide]
    by_cases hlt : a.toNat < b.toNat
    · have hlt' : a < b := hlt
      rw [BitVec.toNat_sub_of_lt hlt']
      simp only [Nat.succ_sub_one, pow_succ] at *
      omega
    · have hge : b ≤ a := by change b.toNat ≤ a.toNat; omega
      rw [BitVec.toNat_sub_of_le hge]
      simp only [Nat.succ_sub_one, pow_succ] at *
      omega

private theorem natSign {w : ℕ} (a b : ℕ) (ha : a<2^(w-1)) (hb : b<2^(w-1)) :
    (BitVec.ofNat w a - BitVec.ofNat w b).msb = decide (a<b) := by
  have monot := Nat.pow_le_pow_right (by decide : 0<2) (show w-1≤w by omega)
  have ha' := lt_of_lt_of_le ha monot
  have hb' := lt_of_lt_of_le hb monot
  have aw : (BitVec.ofNat w a).toNat = a := Nat.mod_eq_of_lt ha'
  have bw : (BitVec.ofNat w b).toNat = b := Nat.mod_eq_of_lt hb'
  rw [difference_sign,aw,bw]
  simp only [BitVec.msb_eq_decide,aw,bw,decide_eq_decide]
  omega

private abbrev Fits {w : ℕ} (p : ℕ) (c : Config w) (l r stride base h count : ℕ) :=
  c.mem (p+0)=BitVec.ofNat w l ∧ c.mem (p+1)=BitVec.ofNat w r ∧
  c.mem (p+2)=BitVec.ofNat w stride ∧ c.mem (p+3)=BitVec.ofNat w base ∧
  c.mem (p+4)=BitVec.ofNat w h ∧ c.mem (p+5)=BitVec.ofNat w count ∧ c.mem (p+6)=1

private abbrev Box (p entry done : ℕ) (R : Program) :=
  ∀ i<17, R[entry+i]?=(fragmentLookupProgram p entry done)[i]?

private theorem value_at {w : ℕ} (i : ℕ) (hi : i<2^w) : (BitVec.ofNat w i).toNat=i := Nat.mod_eq_of_lt hi

private theorem storage_frame {w p stride base : ℕ} {a b : Config w} {rows : List FragmentOracleRow}
    (frame : Frame p a b) (safe : p+8≤base) (h : FragmentOracleStored a.mem stride base rows) :
    FragmentOracleStored b.mem stride base rows := by
  induction rows generalizing base with
  | nil => trivial
  | cons row rows ih =>
    refine ⟨fun i hi => ?_,ih (by omega) h.2⟩
    rw [frame.2.2.2 _ (Or.inr (by omega)),frame.2.2.2 _ (Or.inr (by omega))]
    exact h.1 i hi

private theorem setup_loop {w p e done : ℕ} {R : Program} (block : Box p e done R)
    (ω : ℕ → BitVec w) (c : Config w) (l r stride base h : ℕ) (pc : c.pc=e)
    (h0 : c.mem (p+0)=BitVec.ofNat w l) (h1 : c.mem (p+1)=BitVec.ofNat w r)
    (h2 : c.mem (p+2)=BitVec.ofNat w stride) (h3 : c.mem (p+3)=BitVec.ofNat w base)
    (h4 : c.mem (p+4)=BitVec.ofNat w h) :
    ∃ d, Seg p R ω c 2 d ∧ d.pc=e+2 ∧ Fits p d l r stride base h 0 := by
  let v := BitVec.ofNat w
  let c1 : Config w := {c.assign (p+6) (v 1) with pc:=(e+1)}
  have f1 : R[c.pc]?=some (.one (p+6)) := by rw [pc]; simpa [fragmentLookupProgram] using block 0 (by decide)
  have pulse1 : Seg p R ω c 1 c1 := by
    apply atTick f1 (by simp [permitted])
    simp only [step,f1]
    simp [c1,v,Config.assign,pc]
  have pc1 : c1.pc=(e+1) := rfl
  have seg1 : Seg p R ω c 1 c1 := pulse1
  have m1_6 : c1.mem (p+6)=v 1 := by simp [c1,Config.assign]
  let c2 : Config w := {c1.assign (p+5) (v 0) with pc:=(e+2)}
  have f2 : R[c1.pc]?=some (.sub (p+5) (p+6) (p+6)) := by rw [pc1]; simpa [fragmentLookupProgram] using block 1 (by decide)
  have eq2 : c1.mem (p+6)-c1.mem (p+6)=v 0 := by
    rw [m1_6]
    simp [v]
  have pulse2 : Seg p R ω c1 1 c2 := by
    apply atTick f2 (by simp [permitted])
    simp only [step,f2,eq2]
    simp [c2,Config.assign,pc1,Nat.add_assoc]
  have pc2 : c2.pc=(e+2) := rfl
  have seg2 : Seg p R ω c 2 c2 := chain seg1 pulse2
  have m2_5 : c2.mem (p+5)=v 0 := by simp [c2,Config.assign]
  have m2_0 : c2.mem (p+0)=v l := by simpa [c2,c1,Config.assign] using h0
  have m2_1 : c2.mem (p+1)=v r := by simpa [c2,c1,Config.assign] using h1
  have m2_2 : c2.mem (p+2)=v stride := by simpa [c2,c1,Config.assign] using h2
  have m2_3 : c2.mem (p+3)=v base := by simpa [c2,c1,Config.assign] using h3
  have m2_4 : c2.mem (p+4)=v h := by simpa [c2,c1,Config.assign] using h4
  have m2_6 : c2.mem (p+6)=v 1 := by simpa [c2,Config.assign] using m1_6
  exact ⟨c2,seg2,pc2,⟨m2_0,m2_1,m2_2,m2_3,m2_4,m2_5,m2_6⟩⟩

private theorem exhausted {w p e done : ℕ} {R : Program} (block : Box p e done R)
    (ω : ℕ → BitVec w) (c : Config w) (l r stride base a : ℕ) (pc : c.pc=e+2)
    (fitted : Fits p c l r stride base 0 a) (one : 1<2^(w-1)) :
    ∃ d, Seg p R ω c 2 d ∧ d.pc=done ∧ d.mem (p+5)=BitVec.ofNat w a := by
  let v := BitVec.ofNat w
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := fitted
  have sign : (v 0-v 1).msb=true := by simpa [v] using natSign (w:=w) 0 1 (by omega) one
  let c1 : Config w := {c.assign (p+7) ((v 0-v 1)) with pc:=(e+3)}
  have f1 : R[c.pc]?=some (.sub (p+7) (p+4) (p+6)) := by rw [pc]; simpa [fragmentLookupProgram] using block 2 (by decide)
  have eq1 : c.mem (p+4)-c.mem (p+6)=(v 0-v 1) := by
    rw [h4,h6]
    simp [v]
  have pulse1 : Seg p R ω c 1 c1 := by
    apply atTick f1 (by simp [permitted])
    simp only [step,f1,eq1]
    simp [c1,Config.assign,pc,Nat.add_assoc]
  have pc1 : c1.pc=(e+3) := rfl
  have seg1 : Seg p R ω c 1 c1 := pulse1
  have m1_7 : c1.mem (p+7)=(v 0-v 1) := by simp [c1,Config.assign]
  let c2 : Config w := {c1 with pc:=done}
  have f2 : R[c1.pc]?=some (.bltz (p+7) done) := by rw [pc1]; simpa [fragmentLookupProgram] using block 3 (by decide)
  have pulse2 : Seg p R ω c1 1 c2 := by
    apply atTick f2 (by simp [permitted])
    simp only [step,f2,m1_7,sign]
    simp [c2]
  have pc2 : c2.pc=done := rfl
  have seg2 : Seg p R ω c 2 c2 := chain seg1 pulse2
  have m2_5 : c2.mem (p+5)=v a := by simpa [c2,c1,Config.assign] using h5
  exact ⟨c2,seg2,pc2,m2_5⟩

private theorem one_level {w p e done : ℕ} {R : Program} (block : Box p e done R)
    (ω : ℕ → BitVec w) (c : Config w) (l r stride base n a x y : ℕ)
    (pc : c.pc=e+2) (fitted : Fits p c l r stride base (n+1) a)
    (safe : p+8≤base) (hL : c.mem (base+l)=BitVec.ofNat w x) (hR : c.mem (base+stride+r)=BitVec.ofNat w y)
    (adL : base+l<2^w) (adR : base+stride+r<2^w) (bx : x<2^(w-1)) (byy : y<2^(w-1))
    (bh : n+1<2^(w-1)) (one : 1<2^(w-1)) :
    if x<y then ∃ d, Seg p R ω c 14 d ∧ d.pc=e+2 ∧ Fits p d x y stride (base+stride+stride) n (a+1)
    else ∃ d, Seg p R ω c 10 d ∧ d.pc=done ∧ d.mem (p+5)=BitVec.ofNat w a := by
  let v := BitVec.ofNat w
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := fitted
  have hg : (v (n+1)-v 1).msb=false := by simpa using natSign (w:=w) (n+1) 1 bh one
  have test := natSign (w:=w) x y bx byy
  let c1 : Config w := {c.assign (p+7) ((v (n+1)-v 1)) with pc:=(e+3)}
  have f1 : R[c.pc]?=some (.sub (p+7) (p+4) (p+6)) := by rw [pc]; simpa [fragmentLookupProgram] using block 2 (by decide)
  have eq1 : c.mem (p+4)-c.mem (p+6)=(v (n+1)-v 1) := by
    rw [h4,h6]
    simp [v]
  have pulse1 : Seg p R ω c 1 c1 := by
    apply atTick f1 (by simp [permitted])
    simp only [step,f1,eq1]
    simp [c1,Config.assign,pc,Nat.add_assoc]
  have pc1 : c1.pc=(e+3) := rfl
  have seg1 : Seg p R ω c 1 c1 := pulse1
  have m1_7 : c1.mem (p+7)=(v (n+1)-v 1) := by simp [c1,Config.assign]
  let c2 : Config w := {c1 with pc:=(e+4)}
  have f2 : R[c1.pc]?=some (.bltz (p+7) done) := by rw [pc1]; simpa [fragmentLookupProgram] using block 3 (by decide)
  have pulse2 : Seg p R ω c1 1 c2 := by
    apply atTick f2 (by simp [permitted])
    simp only [step,f2,m1_7,hg]
    simp [c2,pc1,Nat.add_assoc]
  have pc2 : c2.pc=(e+4) := rfl
  have seg2 : Seg p R ω c 2 c2 := chain seg1 pulse2
  have m2_3 : c2.mem (p+3)=v base := by simpa [c2,c1,Config.assign] using h3
  have m2_0 : c2.mem (p+0)=v l := by simpa [c2,c1,Config.assign] using h0
  let c3 : Config w := {c2.assign (p+7) (v (base+l)) with pc:=(e+5)}
  have f3 : R[c2.pc]?=some (.add (p+7) (p+3) (p+0)) := by rw [pc2]; simpa [fragmentLookupProgram] using block 4 (by decide)
  have eq3 : c2.mem (p+3)+c2.mem (p+0)=v (base+l) := by
    rw [m2_3,m2_0]
    exact BitVec.ofNat_add_ofNat _ _
  have pulse3 : Seg p R ω c2 1 c3 := by
    apply atTick f3 (by simp [permitted])
    simp only [step,f3,eq3]
    simp [c3,Config.assign,pc2,Nat.add_assoc]
  have pc3 : c3.pc=(e+5) := rfl
  have seg3 : Seg p R ω c 3 c3 := chain seg2 pulse3
  have m3_7 : c3.mem (p+7)=v (base+l) := by simp [c3,Config.assign]
  let c4 : Config w := {c3.assign (p+0) (v x) with pc:=(e+6)}
  have f4 : R[c3.pc]?=some (.load (p+0) (p+7)) := by rw [pc3]; simpa [fragmentLookupProgram] using block 5 (by decide)
  have eq4 : c3.mem (c3.mem (p+7)).toNat=v x := by
    rw [m3_7]
    rw [value_at _ adL]; exact ((lastFrame seg3).2.2.2 _ (Or.inr (by omega))).trans hL
  have pulse4 : Seg p R ω c3 1 c4 := by
    apply atTick f4 (by simp [permitted])
    simp only [step,f4,eq4]
    simp [c4,Config.assign,pc3,Nat.add_assoc]
  have pc4 : c4.pc=(e+6) := rfl
  have seg4 : Seg p R ω c 4 c4 := chain seg3 pulse4
  have m4_0 : c4.mem (p+0)=v x := by simp [c4,Config.assign]
  have m4_3 : c4.mem (p+3)=v base := by simpa [c4,c3,c2,c1,Config.assign] using h3
  have m4_2 : c4.mem (p+2)=v stride := by simpa [c4,c3,c2,c1,Config.assign] using h2
  let c5 : Config w := {c4.assign (p+7) (v (base+stride)) with pc:=(e+7)}
  have f5 : R[c4.pc]?=some (.add (p+7) (p+3) (p+2)) := by rw [pc4]; simpa [fragmentLookupProgram] using block 6 (by decide)
  have eq5 : c4.mem (p+3)+c4.mem (p+2)=v (base+stride) := by
    rw [m4_3,m4_2]
    exact BitVec.ofNat_add_ofNat _ _
  have pulse5 : Seg p R ω c4 1 c5 := by
    apply atTick f5 (by simp [permitted])
    simp only [step,f5,eq5]
    simp [c5,Config.assign,pc4,Nat.add_assoc]
  have pc5 : c5.pc=(e+7) := rfl
  have seg5 : Seg p R ω c 5 c5 := chain seg4 pulse5
  have m5_7 : c5.mem (p+7)=v (base+stride) := by simp [c5,Config.assign]
  have m5_1 : c5.mem (p+1)=v r := by simpa [c5,c4,c3,c2,c1,Config.assign] using h1
  let c6 : Config w := {c5.assign (p+7) (v (base+stride+r)) with pc:=(e+8)}
  have f6 : R[c5.pc]?=some (.add (p+7) (p+7) (p+1)) := by rw [pc5]; simpa [fragmentLookupProgram] using block 7 (by decide)
  have eq6 : c5.mem (p+7)+c5.mem (p+1)=v (base+stride+r) := by
    rw [m5_7,m5_1]
    exact BitVec.ofNat_add_ofNat _ _
  have pulse6 : Seg p R ω c5 1 c6 := by
    apply atTick f6 (by simp [permitted])
    simp only [step,f6,eq6]
    simp [c6,Config.assign,pc5,Nat.add_assoc]
  have pc6 : c6.pc=(e+8) := rfl
  have seg6 : Seg p R ω c 6 c6 := chain seg5 pulse6
  have m6_7 : c6.mem (p+7)=v (base+stride+r) := by simp [c6,Config.assign]
  let c7 : Config w := {c6.assign (p+1) (v y) with pc:=(e+9)}
  have f7 : R[c6.pc]?=some (.load (p+1) (p+7)) := by rw [pc6]; simpa [fragmentLookupProgram] using block 8 (by decide)
  have eq7 : c6.mem (c6.mem (p+7)).toNat=v y := by
    rw [m6_7]
    rw [value_at _ adR]; exact ((lastFrame seg6).2.2.2 _ (Or.inr (by omega))).trans hR
  have pulse7 : Seg p R ω c6 1 c7 := by
    apply atTick f7 (by simp [permitted])
    simp only [step,f7,eq7]
    simp [c7,Config.assign,pc6,Nat.add_assoc]
  have pc7 : c7.pc=(e+9) := rfl
  have seg7 : Seg p R ω c 7 c7 := chain seg6 pulse7
  have m7_1 : c7.mem (p+1)=v y := by simp [c7,Config.assign]
  have m7_0 : c7.mem (p+0)=v x := by simpa [c7,c6,c5,Config.assign] using m4_0
  let c8 : Config w := {c7.assign (p+7) ((v x-v y)) with pc:=(e+10)}
  have f8 : R[c7.pc]?=some (.sub (p+7) (p+0) (p+1)) := by rw [pc7]; simpa [fragmentLookupProgram] using block 9 (by decide)
  have eq8 : c7.mem (p+0)-c7.mem (p+1)=(v x-v y) := by
    rw [m7_0,m7_1]
  have pulse8 : Seg p R ω c7 1 c8 := by
    apply atTick f8 (by simp [permitted])
    simp only [step,f8,eq8]
    simp [c8,Config.assign,pc7,Nat.add_assoc]
  have pc8 : c8.pc=(e+10) := rfl
  have seg8 : Seg p R ω c 8 c8 := chain seg7 pulse8
  have m8_7 : c8.mem (p+7)=(v x-v y) := by simp [c8,Config.assign]
  by_cases hit : x<y
  · rw [if_pos hit]
    have signed : (v x-v y).msb=true := by simpa [hit] using test
    let c9 : Config w := {c8 with pc:=(e+12)}
    have f9 : R[c8.pc]?=some (.bltz (p+7) (e+12)) := by rw [pc8]; simpa [fragmentLookupProgram] using block 10 (by decide)
    have pulse9 : Seg p R ω c8 1 c9 := by
      apply atTick f9 (by simp [permitted])
      simp only [step,f9,m8_7,signed]
      simp [c9]
    have pc9 : c9.pc=(e+12) := rfl
    have seg9 : Seg p R ω c 9 c9 := chain seg8 pulse9
    have m9_5 : c9.mem (p+5)=v a := by simpa [c9,c8,c7,c6,c5,c4,c3,c2,c1,Config.assign] using h5
    have m9_6 : c9.mem (p+6)=v 1 := by simpa [c9,c8,c7,c6,c5,c4,c3,c2,c1,Config.assign] using h6
    let c10 : Config w := {c9.assign (p+5) (v (a+1)) with pc:=(e+13)}
    have f10 : R[c9.pc]?=some (.add (p+5) (p+5) (p+6)) := by rw [pc9]; simpa [fragmentLookupProgram] using block 12 (by decide)
    have eq10 : c9.mem (p+5)+c9.mem (p+6)=v (a+1) := by
      rw [m9_5,m9_6]
      exact BitVec.ofNat_add_ofNat _ _
    have pulse10 : Seg p R ω c9 1 c10 := by
      apply atTick f10 (by simp [permitted])
      simp only [step,f10,eq10]
      simp [c10,Config.assign,pc9,Nat.add_assoc]
    have pc10 : c10.pc=(e+13) := rfl
    have seg10 : Seg p R ω c 10 c10 := chain seg9 pulse10
    have m10_5 : c10.mem (p+5)=v (a+1) := by simp [c10,Config.assign]
    have m10_4 : c10.mem (p+4)=v (n+1) := by simpa [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,Config.assign] using h4
    have m10_6 : c10.mem (p+6)=v 1 := by simpa [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,Config.assign] using h6
    let c11 : Config w := {c10.assign (p+4) (v n) with pc:=(e+14)}
    have f11 : R[c10.pc]?=some (.sub (p+4) (p+4) (p+6)) := by rw [pc10]; simpa [fragmentLookupProgram] using block 13 (by decide)
    have eq11 : c10.mem (p+4)-c10.mem (p+6)=v n := by
      rw [m10_4,m10_6]
      simp [v,BitVec.ofNat_add]
    have pulse11 : Seg p R ω c10 1 c11 := by
      apply atTick f11 (by simp [permitted])
      simp only [step,f11,eq11]
      simp [c11,Config.assign,pc10,Nat.add_assoc]
    have pc11 : c11.pc=(e+14) := rfl
    have seg11 : Seg p R ω c 11 c11 := chain seg10 pulse11
    have m11_4 : c11.mem (p+4)=v n := by simp [c11,Config.assign]
    have m11_3 : c11.mem (p+3)=v base := by simpa [c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,Config.assign] using h3
    have m11_2 : c11.mem (p+2)=v stride := by simpa [c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,Config.assign] using h2
    let c12 : Config w := {c11.assign (p+3) (v (base+stride)) with pc:=(e+15)}
    have f12 : R[c11.pc]?=some (.add (p+3) (p+3) (p+2)) := by rw [pc11]; simpa [fragmentLookupProgram] using block 14 (by decide)
    have eq12 : c11.mem (p+3)+c11.mem (p+2)=v (base+stride) := by
      rw [m11_3,m11_2]
      exact BitVec.ofNat_add_ofNat _ _
    have pulse12 : Seg p R ω c11 1 c12 := by
      apply atTick f12 (by simp [permitted])
      simp only [step,f12,eq12]
      simp [c12,Config.assign,pc11,Nat.add_assoc]
    have pc12 : c12.pc=(e+15) := rfl
    have seg12 : Seg p R ω c 12 c12 := chain seg11 pulse12
    have m12_3 : c12.mem (p+3)=v (base+stride) := by simp [c12,Config.assign]
    have m12_2 : c12.mem (p+2)=v stride := by simpa [c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,Config.assign] using h2
    let c13 : Config w := {c12.assign (p+3) (v (base+stride+stride)) with pc:=(e+16)}
    have f13 : R[c12.pc]?=some (.add (p+3) (p+3) (p+2)) := by rw [pc12]; simpa [fragmentLookupProgram] using block 15 (by decide)
    have eq13 : c12.mem (p+3)+c12.mem (p+2)=v (base+stride+stride) := by
      rw [m12_3,m12_2]
      exact BitVec.ofNat_add_ofNat _ _
    have pulse13 : Seg p R ω c12 1 c13 := by
      apply atTick f13 (by simp [permitted])
      simp only [step,f13,eq13]
      simp [c13,Config.assign,pc12,Nat.add_assoc]
    have pc13 : c13.pc=(e+16) := rfl
    have seg13 : Seg p R ω c 13 c13 := chain seg12 pulse13
    have m13_3 : c13.mem (p+3)=v (base+stride+stride) := by simp [c13,Config.assign]
    let c14 : Config w := {c13 with pc:=(e+2)}
    have f14 : R[c13.pc]?=some (.jmp (e+2)) := by rw [pc13]; simpa [fragmentLookupProgram] using block 16 (by decide)
    have pulse14 : Seg p R ω c13 1 c14 := by
      apply atTick f14 (by simp [permitted])
      simp only [step,f14]
      simp [c14]
    have pc14 : c14.pc=(e+2) := rfl
    have seg14 : Seg p R ω c 14 c14 := chain seg13 pulse14
    have m14_0 : c14.mem (p+0)=v x := by simpa [c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,Config.assign] using m4_0
    have m14_1 : c14.mem (p+1)=v y := by simpa [c14,c13,c12,c11,c10,c9,c8,Config.assign] using m7_1
    have m14_2 : c14.mem (p+2)=v stride := by simpa [c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,Config.assign] using h2
    have m14_3 : c14.mem (p+3)=v (base+stride+stride) := by simpa [c14,Config.assign] using m13_3
    have m14_4 : c14.mem (p+4)=v n := by simpa [c14,c13,c12,Config.assign] using m11_4
    have m14_5 : c14.mem (p+5)=v (a+1) := by simpa [c14,c13,c12,c11,Config.assign] using m10_5
    have m14_6 : c14.mem (p+6)=v 1 := by simpa [c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,Config.assign] using h6
    exact ⟨c14,seg14,pc14,⟨m14_0,m14_1,m14_2,m14_3,m14_4,m14_5,m14_6⟩⟩
  · rw [if_neg hit]
    have signed : (v x-v y).msb=false := by simpa [hit] using test
    let c9 : Config w := {c8 with pc:=(e+11)}
    have f9 : R[c8.pc]?=some (.bltz (p+7) (e+12)) := by rw [pc8]; simpa [fragmentLookupProgram] using block 10 (by decide)
    have pulse9 : Seg p R ω c8 1 c9 := by
      apply atTick f9 (by simp [permitted])
      simp only [step,f9,m8_7,signed]
      simp [c9,pc8,Nat.add_assoc]
    have pc9 : c9.pc=(e+11) := rfl
    have seg9 : Seg p R ω c 9 c9 := chain seg8 pulse9
    let c10 : Config w := {c9 with pc:=done}
    have f10 : R[c9.pc]?=some (.jmp done) := by rw [pc9]; simpa [fragmentLookupProgram] using block 11 (by decide)
    have pulse10 : Seg p R ω c9 1 c10 := by
      apply atTick f10 (by simp [permitted])
      simp only [step,f10]
      simp [c10]
    have pc10 : c10.pc=done := rfl
    have seg10 : Seg p R ω c 10 c10 := chain seg9 pulse10
    have m10_5 : c10.mem (p+5)=v a := by simpa [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,Config.assign] using h5
    exact ⟨c10,seg10,pc10,m10_5⟩

private def TableSmall (stride : ℕ) (rows : List FragmentOracleRow) :=
  ∀ row∈rows, ∀ i < stride,
    (row.lower[i]?).getD 0 < stride ∧ (row.upper[i]?).getD 0 < stride

private theorem iterate_rows {w p e done : ℕ} {R : Program} (block : Box p e done R)
    (ω : ℕ → BitVec w) (stride : ℕ) (one : 1<2^(w-1)) (bstride : stride<2^(w-1))
    (rows : List FragmentOracleRow) (l r base a : ℕ) (c : Config w)
    (pc : c.pc=e+2) (fit : Fits p c l r stride base rows.length a) (lo : l<stride) (hi : r<stride)
    (safe : p+8≤base) (addr : base+(stride+stride)*rows.length<2^w)
    (depth : rows.length<2^(w-1)) (small : TableSmall stride rows)
    (store : FragmentOracleStored c.mem stride base rows) :
    ∃ t≤14*rows.length+2, ∃ d, Seg p R ω c t d ∧ d.pc=done ∧
      d.mem (p+5)=BitVec.ofNat w (a+indexedFragmentLevel rows l r) := by
  induction rows generalizing l r base a c with
  | nil =>
    obtain ⟨d,sg,last,eq⟩ := exhausted block ω c l r stride base a pc fit one
    exact ⟨2,by simp,d,sg,last,by simpa [indexedFragmentLevel] using eq⟩
  | cons row rows ih =>
    let x := (row.lower[l]?).getD 0
    let y := (row.upper[r]?).getD 0
    have bx : x<stride := (small row (by simp) l lo).1
    have byy : y<stride := (small row (by simp) r hi).2
    simp only [List.length_cons,Nat.mul_succ] at addr depth ⊢
    have st := one_level block ω c l r stride base rows.length a x y pc fit safe
      ((store.1 l lo).1) ((store.1 r hi).2) (by omega) (by omega) (bx.trans bstride) (byy.trans bstride) depth one
    change (if x < y then _ else _) at st
    change ∃ t≤_, ∃ d, Seg p R ω c t d ∧ d.pc=done ∧
      d.mem (p+5)=BitVec.ofNat w (a+(if x<y then 1+indexedFragmentLevel rows x y else 0))
    by_cases hit : x<y
    · rw [if_pos hit] at st ⊢
      obtain ⟨d,sg,last,next⟩ := st
      have sm : TableSmall stride rows := fun row' hr => small row' (List.mem_cons_of_mem _ hr)
      have mem := storage_frame (lastFrame sg) (base:=base+stride+stride) (by omega) store.2
      obtain ⟨t,ht,out,seg,done',answer⟩ := ih x y (base+stride+stride) (a+1) d last next bx byy (by omega)
        (by omega) (by omega) sm mem
      exact ⟨14+t,by omega,out,chain sg seg,done',by simpa [Nat.add_assoc] using answer⟩
    · rw [if_neg hit] at st ⊢
      obtain ⟨d,sg,last,answer⟩ := st
      exact ⟨10,by omega,d,sg,last,by simpa using answer⟩

private abbrev W := List ParseSymbol
private theorem rows_cons (x : ParseSymbol) (s : W) :
    ∃ n r, parseRuns (x::s)=(x,n+1)::r := by
  cases h : parseRuns s with
  | nil => exact ⟨0,[],by simp [parseRuns,h]⟩
  | cons p r =>
    obtain ⟨y,n⟩ := p
    by_cases eq : x=y
    · exact ⟨n,r,by simp [parseRuns,h,eq]⟩
    · exact ⟨0,(y,n)::r,by simp [parseRuns,h,eq]⟩

private theorem elem_rows (x : ParseSymbol) (s : W) {y n r}
    (eq : parseRuns s = (y,n)::r) :
    parseRuns (x::s) = if x=y then (x,n+1)::r else (x,1)::(y,n)::r := by
  rw [parseRuns,eq]

private theorem rows_length (x : ParseSymbol) (s : W) :
    (parseRuns (x::s)).length = (parseRuns s).length + (if s.head?=some x then 0 else 1) := by
  cases s with
  | nil => simp [parseRuns]
  | cons y ys =>
    obtain ⟨n,r,eq⟩ := rows_cons y ys
    rw [elem_rows x _ eq,eq]
    by_cases h : x=y <;> simp [h,Ne.symm]

private theorem run_len (s : W) : (runLevel s).length ≤ s.length := by
  simp only [runLevel,List.length_map]
  induction s with
  | nil => simp [parseRuns]
  | cons x xs ih =>
    rw [rows_length]
    split <;> simp <;> omega

private theorem half_len (L : Finset ParseSymbol) (s : W) :
    (halfLevel L s).length ≤ s.length := by
  induction s using halfLevel.induct L with
  | case1 => rfl
  | case2 _ => rfl
  | case3 x y xs hit ih =>
    rw [halfLevel,if_pos hit]
    simp only [List.length_cons]
    omega
  | case4 x y xs miss ih =>
    rw [halfLevel,if_neg miss]
    simp only [List.length_cons] at *
    omega


private theorem pass_shrinks (op : FragmentPass) (s : W) : (op.apply s).length ≤ s.length := by
  cases op with
  | runs => exact run_len _
  | half L => exact half_len _ _

private theorem small_index (stride : ℕ) (s : W) (ops : List FragmentPass) (h : s.length < stride) :
    TableSmall stride (makeFragmentOracleIndex s ops) := by
  induction ops generalizing s with
  | nil => intro row hr; simp [makeFragmentOracleIndex] at hr
  | cons op ops ih =>
    intro row hr i hi
    simp only [makeFragmentOracleIndex,List.mem_cons] at hr
    rcases hr with rfl | hr
    · by_cases bi : i<s.length+1
      · have cap (j : ℕ) : (op.apply (s.take j)).length < stride :=
          lt_of_le_of_lt (pass_shrinks op _) (lt_of_le_of_lt (by simp only [List.length_take]; exact Nat.min_le_right _ _) h)
        simp [makeFragmentOracleRow,bi,lookupLeftCut,lookupRightCut,cap]
      · have pos : 0<stride := by omega
        simp [makeFragmentOracleRow,bi,pos]
    · exact ih (op.apply s) ((pass_shrinks op s).trans_lt h) row hr i hi

private theorem index_length (s : W) (ops : List FragmentPass) : (makeFragmentOracleIndex s ops).length=ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih => simp [makeFragmentOracleIndex,ih]

private theorem answer_bound (rows : List FragmentOracleRow) (l r : ℕ) : indexedFragmentLevel rows l r≤rows.length := by
  induction rows generalizing l r with
  | nil => rfl
  | cons row rows ih =>
    simp only [indexedFragmentLevel,List.length_cons]
    split
    · exact by have h := ih ((row.lower[l]?).getD 0) ((row.upper[r]?).getD 0); omega
    · omega

theorem solution (R : Program) (reg entry done : ℕ)
    (block : ∀ i<17, R[entry+i]?=(fragmentLookupProgram reg entry done)[i]?)
    (w : ℕ) (ω : ℕ → BitVec w) (c : Config w) (s : List ParseSymbol) (ops : List FragmentPass)
    (l r stride base : ℕ) (lr : l≤r) (rs : r ≤ s.length) (stride_ok : s.length < stride)
    (one : 1<2^(w-1)) (word_stride : stride<2^(w-1)) (word_depth : ops.length<2^(w-1))
    (safe : reg+8≤base) (address : base+(stride+stride)*ops.length<2^w)
    (table : FragmentOracleStored c.mem stride base (makeFragmentOracleIndex s ops))
    (pc : c.pc=entry) (h0 : c.mem (reg+0)=BitVec.ofNat w l) (h1 : c.mem (reg+1)=BitVec.ofNat w r)
    (h2 : c.mem (reg+2)=BitVec.ofNat w stride) (h3 : c.mem (reg+3)=BitVec.ofNat w base)
    (h4 : c.mem (reg+4)=BitVec.ofNat w ops.length) :
    ∃ T≤14*ops.length+4, let d := run R ω c T
      d.pc=done ∧ (d.mem (reg+5)).toNat=fragmentLevel (layerSlice s l r) ops ∧
      (∀ t<T, ¬IsCompleted R (run R ω c t)) ∧ ∀ t≤T, let v := run R ω c t
        v.input=c.input ∧ v.output=c.output ∧ v.coinPos=c.coinPos ∧
        ∀ i, i < reg ∨ reg+8 ≤ i → v.mem i=c.mem i := by
  let rows := makeFragmentOracleIndex s ops
  have len : rows.length=ops.length := index_length _ _
  have exactLevel : indexedFragmentLevel rows l r=fragmentLevel (layerSlice s l r) ops :=
    (indexed_fragment_level s ops).1 l r lr rs
  obtain ⟨mid,setup,head,fit⟩ := setup_loop block ω c l r stride base ops.length pc h0 h1 h2 h3 h4
  rw [←len] at fit
  have stored := storage_frame (lastFrame setup) safe table
  obtain ⟨t,bound,out,seg,last,reply⟩ := iterate_rows block ω stride one word_stride rows l r base 0 mid head fit
    (lr.trans_lt (rs.trans_lt stride_ok)) (rs.trans_lt stride_ok) safe (by rwa [len]) (by rwa [len])
    (small_index stride s ops stride_ok) stored
  let all := chain setup seg
  have wide : 2^(w-1)≤2^w := Nat.pow_le_pow_right (by decide) (by omega)
  have value : indexedFragmentLevel rows l r<2^w := by have v := answer_bound rows l r; omega
  refine ⟨2+t,by omega,?_⟩
  change (run R ω c (2+t)).pc=done ∧ _
  refine ⟨by rw [all.last,last],?_,all.ready,all.frame⟩
  rw [all.last,reply,Nat.zero_add,value_at _ value,exactLevel]
