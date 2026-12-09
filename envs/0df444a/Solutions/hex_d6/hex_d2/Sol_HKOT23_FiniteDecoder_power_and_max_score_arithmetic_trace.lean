-- Prove2me | solution 1 for HKOT23.FiniteDecoder.power_and_max_score_arithmetic_trace
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T01:17:40.173774+00:00
-- url     : https://prove2.me/submissions/5bb779fe-fa52-4c68-b19a-1725fa55a3fe

import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Definitions.hex_00.hex_94.Def_Section5Verified_Section5IntegerMatrixBounds
import Mathlib
import Definitions.hex_68.hex_65.Def_Section5Verified_HermiteArithmetic

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.all false

open Section5Verified.HermiteArithmetic

namespace HKOT23.FiniteDecoder

def gaussianMultiplyAdd (r a b c d x y : ℕ) : List Instruction :=
  [⟨.mul a c,r⟩, ⟨.mul b d,r+1⟩, ⟨.neg (r+1),r+2⟩,
   ⟨.add r (r+2),r+3⟩, ⟨.mul a d,r+4⟩, ⟨.mul b c,r+5⟩,
   ⟨.add (r+4) (r+5),r+6⟩, ⟨.add x (r+3),r+7⟩, ⟨.add y (r+6),r+8⟩]

theorem gaussianMultiplyAdd_certificate (r a b c d x y : ℕ)
    (ha : a < r) (hb : b < r) (hc : c < r) (hd : d < r) (hx : x < r) (hy : y < r)
    (u : ℕ → ℤ) (M N A w : ℕ)
    (ham : (u a).natAbs ≤ M) (hbm : (u b).natAbs ≤ M)
    (hcn : (u c).natAbs ≤ N) (hdn : (u d).natAbs ≤ N)
    (hxa : (u x).natAbs ≤ A) (hya : (u y).natAbs ≤ A)
    (hfit : A+2*(M*N) < 2^w) :
    let code := gaussianMultiplyAdd r a b c d x y
    code.length = 9 ∧ safe w u code ∧
    (∀ i < r, run u code i = u i) ∧
    run u code (r+7) = u x + (u a*u c-u b*u d) ∧
    run u code (r+8) = u y + (u a*u d+u b*u c) := by
  intro code
  have A0 : (u a).natAbs*(u c).natAbs ≤ M*N := Nat.mul_le_mul ham hcn
  have A1 : (u b).natAbs*(u d).natAbs ≤ M*N := Nat.mul_le_mul hbm hdn
  have A2 : (u a).natAbs*(u d).natAbs ≤ M*N := Nat.mul_le_mul ham hdn
  have A3 : (u b).natAbs*(u c).natAbs ≤ M*N := Nat.mul_le_mul hbm hcn
  have hreal : (u a*u c + -(u b*u d)).natAbs ≤ 2*(M*N) := by
    refine (Int.natAbs_add_le ..).trans ?_
    rw [Int.natAbs_neg,Int.natAbs_mul, Int.natAbs_mul]
    omega
  have himag : (u a*u d + u b*u c).natAbs ≤ 2*(M*N) := by
    refine (Int.natAbs_add_le ..).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_mul]
    omega
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp only [code,gaussianMultiplyAdd,safe,Instruction.step,Operation.fits,Operation.eval]
    simp (config := {maxSteps := 200000}) (disch := omega) only [Function.update_self,Function.update_of_ne,Int.natAbs_neg,
      Int.natAbs_mul,and_true]
    exact ⟨by omega,by omega,trivial,by omega,by omega,by omega,by omega,by omega,by omega⟩
  · intro i hi
    simp (disch := omega) only [code,gaussianMultiplyAdd,run,List.foldl_cons,List.foldl_nil,
      Instruction.step,Function.update_of_ne]
  · simp (disch := omega) only [code,gaussianMultiplyAdd,run,List.foldl_cons,List.foldl_nil,
      Instruction.step,Operation.eval,Function.update_self,Function.update_of_ne,sub_eq_add_neg]
  · simp (disch := omega) only [code,gaussianMultiplyAdd,run,List.foldl_cons,List.foldl_nil,
      Instruction.step,Operation.eval,Function.update_self,Function.update_of_ne]

end HKOT23.FiniteDecoder

namespace HKOT23.FiniteDecoder

structure GaussianTerm where
  reLeft : ℕ
  imLeft : ℕ
  reRight : ℕ
  imRight : ℕ

def GaussianTerm.value (u : ℕ → ℤ) (t : GaussianTerm) : ℤ × ℤ :=
  (u t.reLeft*u t.reRight - u t.imLeft*u t.imRight,
   u t.reLeft*u t.imRight + u t.imLeft*u t.reRight)

def GaussianTerm.sourceBounds (u : ℕ → ℤ) (r M N : ℕ) (t : GaussianTerm) : Prop :=
  t.reLeft < r ∧ t.imLeft < r ∧ t.reRight < r ∧ t.imRight < r ∧
  (u t.reLeft).natAbs ≤ M ∧ (u t.imLeft).natAbs ≤ M ∧
  (u t.reRight).natAbs ≤ N ∧ (u t.imRight).natAbs ≤ N

def gaussianDotCode (r x y : ℕ) : List GaussianTerm → List Instruction
  | [] => []
  | t::ts => gaussianMultiplyAdd r t.reLeft t.imLeft t.reRight t.imRight x y ++
      gaussianDotCode (r+9) (r+7) (r+8) ts

def gaussianDotOutputs (r x y : ℕ) : List GaussianTerm → ℕ × ℕ
  | [] => (x,y)
  | _::ts => gaussianDotOutputs (r+9) (r+7) (r+8) ts

def gaussianDotValue (u : ℕ → ℤ) : List GaussianTerm → ℤ × ℤ
  | [] => (0,0)
  | t::ts => ((t.value u).1+(gaussianDotValue u ts).1,
       (t.value u).2+(gaussianDotValue u ts).2)

private theorem dot_value_congr {u v : ℕ → ℤ} (ts : List GaussianTerm)
    (h : ∀ t ∈ ts, t.value u = t.value v) :
    gaussianDotValue u ts = gaussianDotValue v ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [gaussianDotValue,gaussianDotValue,h t (by simp),
      ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]

private theorem local_run_append (u : ℕ → ℤ) (a b : List Instruction) :
    run u (a++b) = run (run u a) b := by simp [run,List.foldl_append]

private theorem local_safe_append (w : ℕ) (u : ℕ → ℤ) (a b : List Instruction) :
    safe w u (a++b) ↔ safe w u a ∧ safe w (run u a) b := by
  induction a generalizing u with
  | nil => simp [safe,run]
  | cons i is ih =>
    change i.op.fits w u ∧ safe w (i.step u) (is++b) ↔
      (i.op.fits w u ∧ safe w (i.step u) is) ∧ safe w (run (i.step u) is) b
    rw [ih,and_assoc]

theorem gaussianDot_certificate (r x y : ℕ) (hx : x < r) (hy : y < r)
    (ts : List GaussianTerm) (u : ℕ → ℤ) (M N A w : ℕ)
    (ht : ∀ t ∈ ts, t.sourceBounds u r M N)
    (hxa : (u x).natAbs ≤ A) (hya : (u y).natAbs ≤ A)
    (hfit : A+(ts.length*2)*(M*N) < 2^w) :
    let code := gaussianDotCode r x y ts
    let out := gaussianDotOutputs r x y ts
    code.length = 9*ts.length ∧ safe w u code ∧
    (∀ i < r, run u code i = u i) ∧ out.1 < r+9*ts.length ∧ out.2 < r+9*ts.length ∧
    run u code out.1 = u x + (gaussianDotValue u ts).1 ∧
    run u code out.2 = u y + (gaussianDotValue u ts).2 := by
  induction ts generalizing r x y u A with
  | nil => exact ⟨rfl,trivial,fun _ _ => rfl,by simpa [gaussianDotOutputs] using hx,by simpa [gaussianDotOutputs] using hy,by simp [gaussianDotCode, gaussianDotValue,gaussianDotOutputs,run],by simp [gaussianDotCode, gaussianDotValue,gaussianDotOutputs,run]⟩
  | cons t ts ih =>
    let step := gaussianMultiplyAdd r t.reLeft t.imLeft t.reRight t.imRight x y
    let v := run u step
    obtain ⟨h₁,h₂,h₃,h₄,hm₁,hm₂,hn₁,hn₂⟩ := ht t (by simp)
    have HF : A+2*(M*N)+(ts.length*2)*(M*N) < 2^w := by
      rwa [show A+2*(M*N)+(ts.length*2)*(M*N) = A+((t::ts).length*2)*(M*N) by simp; ring]
    obtain ⟨hslen,hss,hskeep,hre,him⟩ := gaussianMultiplyAdd_certificate r _ _ _ _ x y
      h₁ h₂ h₃ h₄ hx hy u M N A w hm₁ hm₂ hn₁ hn₂ hxa hya (by omega)
    change v (r+7) = _ at hre
    change v (r+8) = _ at him
    have Hkeep (i : ℕ) (hi : i < r) : v i = u i := hskeep i hi
    have htail (p : GaussianTerm) (hp : p ∈ ts) : p.sourceBounds v (r+9) M N := by
      obtain ⟨H₁,H₂,H₃,H₄,H₅,H₆,H₇,H₈⟩ := ht p (List.mem_cons_of_mem _ hp)
      exact ⟨by omega,by omega,by omega,by omega,by simpa [Hkeep _ H₁] using H₅,
        by simpa [Hkeep _ H₂] using H₆,by simpa [Hkeep _ H₃] using H₇,
        by simpa [Hkeep _ H₄] using H₈⟩
    have hvr : (v (r+7)).natAbs ≤ A+2*(M*N) := by
      rw [hre]
      apply (Int.natAbs_add_le ..).trans
      apply Nat.add_le_add hxa
      rw [sub_eq_add_neg]
      apply (Int.natAbs_add_le ..).trans
      rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_mul,two_mul]
      exact Nat.add_le_add (Nat.mul_le_mul hm₁ hn₁) (Nat.mul_le_mul hm₂ hn₂)
    have hvi : (v (r+8)).natAbs ≤ A+2*(M*N) := by
      rw [him]
      apply (Int.natAbs_add_le ..).trans
      apply Nat.add_le_add hya
      apply (Int.natAbs_add_le ..).trans
      rw [Int.natAbs_mul,Int.natAbs_mul,two_mul]
      exact Nat.add_le_add (Nat.mul_le_mul hm₁ hn₂) (Nat.mul_le_mul hm₂ hn₁)
    obtain ⟨hlen,hs,hkeep,ho₁,ho₂,hr,hi⟩ :=
      ih (r+9) (r+7) (r+8) (by omega) (by omega) v (A+2*(M*N)) htail hvr hvi HF
    have vals : gaussianDotValue v ts = gaussianDotValue u ts := by
      apply dot_value_congr
      intro p hp
      obtain ⟨H₁,H₂,H₃,H₄,_,_,_,_⟩ := ht p (List.mem_cons_of_mem _ hp)
      simp only [GaussianTerm.value,Hkeep _ H₁,Hkeep _ H₂,Hkeep _ H₃,Hkeep _ H₄]
    dsimp only [gaussianDotCode,gaussianDotOutputs,gaussianDotValue]
    change (step ++ _).length = _ ∧ _ 
    rw [List.length_append,show step.length = 9 from hslen, hlen,local_safe_append,local_run_append]
    refine ⟨by simp; omega, ⟨hss,hs⟩, ?_, by simp; omega,by simp; omega, ?_, ?_⟩
    · intro i hi
      exact (hkeep i (by omega)).trans (Hkeep i hi)
    · rw [hr,hre,vals]
      simp [GaussianTerm.value,add_assoc]
    · rw [hi,him,vals]
      simp [GaussianTerm.value,add_assoc]

end HKOT23.FiniteDecoder

namespace HKOT23.FiniteDecoder

structure GaussianWires (d : ℕ) where
  re : Fin d → Fin d → ℕ
  im : Fin d → Fin d → ℕ

def GaussianWires.read {d : ℕ} (u : ℕ → ℤ) (A : GaussianWires d) : Section5IntegerMatrix d :=
  ⟨fun i j => u (A.re i j),fun i j => u (A.im i j)⟩

def GaussianWires.prior {d : ℕ} (r : ℕ) (A : GaussianWires d) : Prop :=
  ∀ i j, A.re i j < r ∧ A.im i j < r

def GaussianWires.bounded {d : ℕ} (u : ℕ → ℤ) (M : ℕ) (A : GaussianWires d) : Prop :=
  ∀ i j, (u (A.re i j)).natAbs ≤ M ∧ (u (A.im i j)).natAbs ≤ M

private def dotTerms {d : ℕ} (A B : GaussianWires d) (i j : Fin d) : List GaussianTerm :=
  List.ofFn fun k => ⟨A.re i k,A.im i k,B.re k j,B.im k j⟩

private theorem dotTerms_re_im {d : ℕ} (A B : GaussianWires d) (u : ℕ → ℤ) (i j : Fin d) :
    gaussianDotValue u (dotTerms A B i j) =
      (((A.read u).mul (B.read u)).re i j,((A.read u).mul (B.read u)).im i j) := by
  have H (l : List GaussianTerm) : gaussianDotValue u l =
      ((l.map fun t => (t.value u).1).sum,(l.map fun t => (t.value u).2).sum) := by
    induction l with
    | nil => rfl
    | cons t ts ih => simp [gaussianDotValue,ih]
  rw [H]
  simp only [dotTerms,List.map_ofFn,List.sum_ofFn,GaussianTerm.value,Section5IntegerMatrix.mul,
    GaussianWires.read, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Function.comp_def,Finset.sum_sub_distrib,Finset.sum_add_distrib,Prod.mk.injEq]
  constructor <;> rfl

private theorem same_integer_matrix {d : ℕ} (X Y : Section5IntegerMatrix d)
    (hre : X.re = Y.re) (him : X.im = Y.im) : X = Y := by
  cases X
  cases Y
  cases hre
  cases him
  rfl

/-- Every requested matrix entry is appended on fresh addresses. Earlier results
    remain available for the next matrix product. -/
theorem gaussianMatrix_schedule {d : ℕ} (A B : GaussianWires d) (cells : List (Fin d × Fin d))
    (r zero M N w : ℕ) (hz : zero < r) (ha : A.prior r) (hb : B.prior r)
    (hfit : (2*d)*(M*N) < 2^w) :
    ∃ (code : List Instruction) (out : Fin d × Fin d → ℕ × ℕ),
      code.length = (9*d)*cells.length ∧
        ∀ u : ℕ → ℤ, u zero = 0 → A.bounded u M → B.bounded u N →
          safe w u code ∧ (∀ i < r, run u code i = u i) ∧
          ∀ p ∈ cells, (out p).1 < r+code.length ∧ (out p).2 < r+code.length ∧
            run u code (out p).1 = ((A.read u).mul (B.read u)).re p.1 p.2 ∧
            run u code (out p).2 = ((A.read u).mul (B.read u)).im p.1 p.2 := by
  classical
  induction cells generalizing r with
  | nil => exact ⟨[],fun _ => (0,0),by simp,fun _ _ _ _ => ⟨trivial,fun _ _ => rfl,by simp⟩⟩
  | cons p ps ih =>
    let S := dotTerms A B p.1 p.2
    have hS : S.length = d := by simp [S,dotTerms]
    let step := gaussianDotCode r zero zero S
    let dest := gaussianDotOutputs r zero zero S
    obtain ⟨tail,out,hlen,htail⟩ := ih (r+9*d) (by omega)
      (fun i j => ⟨(ha i j).1.trans_le (Nat.le_add_right ..),(ha i j).2.trans_le (Nat.le_add_right ..)⟩)
      (fun i j => ⟨(hb i j).1.trans_le (Nat.le_add_right ..),(hb i j).2.trans_le (Nat.le_add_right ..)⟩)
    let out' (cell : Fin d × Fin d) := if cell = p then dest else out cell
    have hstep : step.length = 9*d := by
      have H := gaussianDot_certificate r zero zero hz hz S (fun _ => 0) 0 0 0 w
        (by
          intro t ht
          obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ht
          exact ⟨(ha _ _).1,(ha _ _).2,(hb _ _).1,(hb _ _).2,by simp,by simp,by simp,by simp⟩)
        (by simp) (by simp) (by simp)
      exact H.1.trans (by rw [hS])
    have hlen' : (step++tail).length = 9*d*(p::ps).length := by
      rw [List.length_append,hstep,hlen,List.length_cons,Nat.mul_succ,Nat.add_comm]
    refine ⟨step++tail,out',hlen',?_⟩
    intro u hzero hA hB
    let v := run u step
    have hterms (t : GaussianTerm) (ht : t ∈ S) : t.sourceBounds u r M N := by
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ht
      exact ⟨(ha _ _).1,(ha _ _).2,(hb _ _).1,(hb _ _).2,
        (hA _ _).1,(hA _ _).2,(hB _ _).1,(hB _ _).2⟩
    obtain ⟨_,hs,hkeep,hd₁,hd₂,hr,hi⟩ := gaussianDot_certificate r zero zero hz hz S u M N 0 w
        hterms (by simp [hzero]) (by simp [hzero]) (by simpa [hS,Nat.mul_comm] using hfit)
    change ∀ i < r, v i = u i at hkeep
    have HvA : A.read v = A.read u := by
      have Hr : (A.read v).re = (A.read u).re := by ext i j; exact hkeep _ (ha i j).1
      have Hi : (A.read v).im = (A.read u).im := by ext i j; exact hkeep _ (ha i j).2
      exact same_integer_matrix _ _ Hr Hi
    have HvB : B.read v = B.read u := by
      have Hr : (B.read v).re = (B.read u).re := by ext i j; exact hkeep _ (hb i j).1
      have Hi : (B.read v).im = (B.read u).im := by ext i j; exact hkeep _ (hb i j).2
      exact same_integer_matrix _ _ Hr Hi
    have hvA : A.bounded v M := by
      intro i j
      simpa only [hkeep _ (ha i j).1, hkeep _ (ha i j).2] using hA i j
    have hvB : B.bounded v N := by
      intro i j
      simpa only [hkeep _ (hb i j).1, hkeep _ (hb i j).2] using hB i j
    obtain ⟨hSafe,hPrior,hCell⟩ := htail v ((hkeep _ hz).trans hzero) hvA hvB
    rw [local_safe_append,local_run_append]
    refine ⟨⟨hs,hSafe⟩,fun i hi' => (hPrior i (by omega)).trans (hkeep i hi'),?_⟩
    intro q hq
    have hlength : r+9*d ≤ r+(step++tail).length := by rw [List.length_append,hstep]; omega
    by_cases hqp : q = p
    · subst q
      simp only [out',if_pos rfl]
      have hd₁' : dest.1 < r+9*d := by simpa [dest,hS] using hd₁
      have hd₂' : dest.2 < r+9*d := by simpa [dest,hS] using hd₂
      refine ⟨hd₁'.trans_le hlength,hd₂'.trans_le hlength,?_ ,?_⟩
      · rw [hPrior _ hd₁']
        simpa [S, step, hzero, dotTerms_re_im] using hr
      · rw [hPrior _ hd₂']
        simpa [S, step, hzero, dotTerms_re_im] using hi
    · have hq' := (List.mem_cons.mp hq).resolve_left hqp
      obtain ⟨hq₁,hq₂,hqr,hqi⟩ := hCell q hq'
      simp only [out',if_neg hqp]
      rw [List.length_append,hstep,← Nat.add_assoc]
      exact ⟨hq₁,hq₂,by simpa [HvA,HvB] using hqr,by simpa [HvA,HvB] using hqi⟩

end HKOT23.FiniteDecoder

namespace HKOT23.FiniteDecoder

private theorem product_bound {d : ℕ} (X Y : Section5IntegerMatrix d) (M N : ℕ)
    (hx : ∀ i j, (X.re i j).natAbs ≤ M ∧ (X.im i j).natAbs ≤ M)
    (hy : ∀ i j, (Y.re i j).natAbs ≤ N ∧ (Y.im i j).natAbs ≤ N) (i j : Fin d) :
    ((X.mul Y).re i j).natAbs ≤ (2*d)*(M*N) ∧
    ((X.mul Y).im i j).natAbs ≤ (2*d)*(M*N) := by
  have bound (z : Fin d → ℤ) (hz : ∀ k, (z k).natAbs ≤ 2*(M*N)) :
      (∑ k,z k).natAbs ≤ (2*d)*(M*N) := by
    have H : |∑ k,z k| ≤ ((2*d)*(M*N) : ℕ) := calc
      _ ≤ ∑ k, |z k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin d, ((2*(M*N) : ℕ):ℤ) := Finset.sum_le_sum fun k _ => by
        simpa [Int.natCast_natAbs] using (show (((z k).natAbs:ℕ):ℤ) ≤ ((2*(M*N):ℕ):ℤ) by exact_mod_cast hz k)
      _ = _ := by simp; ring
    exact_mod_cast (show (((∑ k,z k).natAbs:ℕ):ℤ) ≤ (((2*d)*(M*N):ℕ):ℤ) by simpa [Int.natCast_natAbs] using H)
  constructor
  · have H : (X.mul Y).re i j = ∑ k, (X.re i k*Y.re k j-X.im i k*Y.im k j) := by
      simp only [Section5IntegerMatrix.mul,Matrix.sub_apply,Matrix.mul_apply,Finset.sum_sub_distrib]
    rw [H]
    apply bound
    intro k
    rw [sub_eq_add_neg]
    refine (Int.natAbs_add_le ..).trans ?_
    rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_mul,two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (hx i k).1 (hy k j).1) (Nat.mul_le_mul (hx i k).2 (hy k j).2)
  · have H : (X.mul Y).im i j = ∑ k, (X.re i k*Y.im k j+X.im i k*Y.re k j) := by
      simp only [Section5IntegerMatrix.mul,Matrix.add_apply,Matrix.mul_apply,Finset.sum_add_distrib]
    rw [H]
    apply bound
    intro k
    refine (Int.natAbs_add_le ..).trans ?_
    rw [Int.natAbs_mul,Int.natAbs_mul,two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (hx i k).1 (hy k j).2) (Nat.mul_le_mul (hx i k).2 (hy k j).1)

private theorem local_foldl_congr {α β : Type*} (l : List α) (init : β) (f g : β → α → β)
    (h : ∀ b a, a ∈ l → f b a = g b a) :
    l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons,h _ a (by simp)]
    exact ih _ (fun b x hx => h b x (List.mem_cons_of_mem _ hx))

theorem gaussianFold_schedule {d : ℕ} (A : GaussianWires d) (factors : List (GaussianWires d))
    (r zero N w : ℕ) (hz : zero < r) (ha : A.prior r)
    (hf : ∀ B ∈ factors, B.prior r) (hN : 1 ≤ (2*d)*N)
    (M : ℕ) (hfit : M*((2*d)*N)^factors.length < 2^w) :
    ∃ (code : List Instruction) (out : GaussianWires d),
      code.length = (9*d^3)*factors.length ∧ out.prior (r+code.length) ∧
      ∀ u : ℕ → ℤ, u zero = 0 → A.bounded u M → (∀ B ∈ factors, B.bounded u N) →
        safe w u code ∧ (∀ i < r, run u code i = u i) ∧
        out.read (run u code) = factors.foldl (fun X Y => X.mul (Y.read u)) (A.read u) := by
  classical
  induction factors generalizing r A M with
  | nil =>
    exact ⟨[],A,rfl,by simpa using ha,fun _ _ _ _ => ⟨trivial,fun _ _ => rfl,rfl⟩⟩
  | cons B Bs ih =>
    let cells := (Finset.univ : Finset (Fin d × Fin d)).toList
    let size := 9*d^3
    let next := r+size
    let M' := M*((2*d)*N)
    have hfit' : M'*((2*d)*N)^Bs.length < 2^w := by
      have H : M'*((2*d)*N)^Bs.length = M*((2*d)*N)^(B::Bs).length := by
        rw [List.length_cons,pow_succ]; dsimp [M']; ring
      rw [H]
      exact hfit
    have Hstep : (2*d)*(M*N) < 2^w := by
      have H : (2*d)*(M*N) = M' := by dsimp [M']; ring
      rw [H]
      exact (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)).trans_lt hfit'
    obtain ⟨step, ws, hstepLen, hStep⟩ := gaussianMatrix_schedule A B cells r zero M N w hz ha
      (hf B (by simp)) Hstep
    have hsize : step.length = size := by rw [hstepLen]; simp [cells,size,Fintype.card_prod]; ring
    let C : GaussianWires d := ⟨fun i j => (ws (i,j)).1,fun i j => (ws (i,j)).2⟩
    have hc : C.prior next := by
      intro i j
      obtain ⟨_,_,hq⟩ := hStep (fun _ => 0) rfl (fun _ _ => by simp [Nat.zero_le])
        (fun _ _ => by simp [Nat.zero_le])
      obtain ⟨h₁,h₂,_,_⟩ := hq (i,j) (by simp [cells])
      exact ⟨by simpa [C,next,hsize] using h₁,by simpa [C,next,hsize] using h₂⟩
    obtain ⟨tail,out,hlen,hprior,hTail⟩ := ih C next (by dsimp [next]; omega) hc
      (fun B hB i j => ⟨(hf B (List.mem_cons_of_mem _ hB) i j).1.trans_le (Nat.le_add_right ..),
        (hf B (List.mem_cons_of_mem _ hB) i j).2.trans_le (Nat.le_add_right ..)⟩) M' hfit'
    refine ⟨step++tail,out,by rw [List.length_append,hsize,hlen,List.length_cons,Nat.mul_succ,Nat.add_comm],
      by simpa [next,hsize,Nat.add_assoc] using hprior,?_⟩
    intro u hzero hA hB
    let v := run u step
    obtain ⟨hS,hkeep,hentries⟩ := hStep u hzero hA (hB _ (by simp))
    have hC : C.read v = (A.read u).mul (B.read u) := by
      apply same_integer_matrix
      · ext i j
        exact (hentries (i,j) (by simp [cells])).2.2.1
      · ext i j
        exact (hentries (i,j) (by simp [cells])).2.2.2
    have hCB : C.bounded v M' := by
      intro i j
      have H := product_bound (A.read u) (B.read u) M N hA (hB B (by simp)) i j
      have Hr : (2*d)*(M*N) = M' := by dsimp [M']; ring
      rw [Hr,← hC] at H
      exact H
    have hBv (T : GaussianWires d) (hT : T ∈ Bs) : T.read v = T.read u := by
      have H := hf T (List.mem_cons_of_mem _ hT)
      apply same_integer_matrix
      · ext i j
        exact hkeep _ (H i j).1
      · ext i j
        exact hkeep _ (H i j).2
    have hbv (T : GaussianWires d) (hT : T ∈ Bs) : T.bounded v N := by
      intro i j
      have H := hB T (List.mem_cons_of_mem _ hT) i j
      have E := hBv T hT
      exact ⟨(congrArg (fun M => (M.re i j).natAbs) E).trans_le H.1,
        (congrArg (fun M => (M.im i j).natAbs) E).trans_le H.2⟩
    obtain ⟨HS,HP,HE⟩ := hTail v ((hkeep _ hz).trans hzero) hCB hbv
    rw [local_safe_append,local_run_append]
    refine ⟨⟨hS,HS⟩,fun i hi => (HP _ (by dsimp [next]; omega)).trans (hkeep _ hi),?_⟩
    rw [HE,hC,List.foldl_cons]
    apply local_foldl_congr
    intro X T hT
    rw [hBv T hT]

end HKOT23.FiniteDecoder

open Section5Verified.HermiteArithmetic

private theorem agg_run_append (u : ℕ → ℤ) (a b : List Instruction) :
    run u (a++b) = run (run u a) b := by simp [run,List.foldl_append]

private theorem agg_safe_append (w : ℕ) (u : ℕ → ℤ) (a b : List Instruction) :
    safe w u (a++b) ↔ safe w u a ∧ safe w (run u a) b := by
  induction a generalizing u with
  | nil => simp [safe,run]
  | cons i is ih =>
    change i.op.fits w u ∧ safe w (i.step u) (is++b) ↔
      (i.op.fits w u ∧ safe w (i.step u) is) ∧ safe w (run (i.step u) is) b
    rw [ih,and_assoc]

private theorem sum_schedule (xs : List ℕ) (r init w M A : ℕ)
    (hx : ∀ i ∈ xs, i < r) (hi : init < r) (hfit : A+xs.length*M < 2^w) :
    ∃ (code : List Instruction) (out : ℕ), code.length = xs.length ∧ out < r+xs.length ∧
      ∀ u : ℕ → ℤ, (u init).natAbs ≤ A → (∀ i ∈ xs, (u i).natAbs ≤ M) →
        safe w u code ∧ (∀ i<r, run u code i = u i) ∧
        run u code out = u init+(xs.map u).sum ∧ (run u code out).natAbs ≤ A+xs.length*M := by
  induction xs generalizing r init A with
  | nil =>
    refine ⟨[],init,rfl,by simpa using hi,fun u hu _ => ?_⟩
    exact ⟨trivial,fun _ _ => rfl,by simp [run],by simpa [run] using hu⟩
  | cons i xs ih =>
    have hir := hx i (by simp)
    let step : Instruction := ⟨.add init i,r⟩
    obtain ⟨tail,out,hlen,hout,hsem⟩ := ih (r+1) r (A+M)
      (fun j hj => (hx j (List.mem_cons_of_mem _ hj)).trans_le (Nat.le_succ r))
      (by omega) (by simp [List.length_cons,Nat.succ_mul] at hfit; omega)
    refine ⟨step::tail,out,by simp [hlen],by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hout,?_⟩
    intro u hu hb
    let v := step.step u
    have H (j : ℕ) (hj : j < r) : v j = u j := Function.update_of_ne (Nat.ne_of_lt hj) ..
    have hc : v r = u init+u i := Function.update_self ..
    have hM := hb i (by simp)
    have hval : (v r).natAbs ≤ A+M := by
      rw [hc]
      exact (Int.natAbs_add_le ..).trans (Nat.add_le_add hu hM)
    obtain ⟨hv,hkeep,hr,hB⟩ := hsem v hval (fun j hj => by
      rw [H _ (hx _ (List.mem_cons_of_mem _ hj))]
      exact hb _ (List.mem_cons_of_mem _ hj))
    refine ⟨⟨?_,hv⟩,fun j hj => (hkeep _ (by omega)).trans (H _ hj), ?_,?_⟩
    · change (u init).natAbs+(u i).natAbs < 2^w
      simp only [List.length_cons,Nat.succ_mul] at hfit
      omega
    · change run v tail out = _
      rw [hr,hc,List.map_cons,List.sum_cons,add_assoc]
      have E : xs.map v = xs.map u := List.map_congr_left
        (fun j hj => H _ (hx _ (List.mem_cons_of_mem _ hj)))
      rw [E]
    · change (run v tail out).natAbs ≤ _ 
      simpa [List.length_cons,Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hB

private theorem run_append' (u : ℕ → ℤ) (a b : List Instruction) :
    run u (a++b) = run (run u a) b := by simp [run,List.foldl_append]

private theorem safe_append' (w : ℕ) (u : ℕ → ℤ) (a b : List Instruction) :
    safe w u (a++b) ↔ safe w u a ∧ safe w (run u a) b := by
  induction a generalizing u with
  | nil => simp [safe,run]
  | cons i is ih =>
    change i.op.fits w u ∧ safe w (i.step u) (is++b) ↔
      (i.op.fits w u ∧ safe w (i.step u) is) ∧ safe w (run (i.step u) is) b
    rw [ih,and_assoc]

private theorem compose_traces {α β : Type*} (tasks : List α) (r w : ℕ) (cost : α → ℕ)
    (Valid : (ℕ → ℤ) → Prop) (value : α → (ℕ → ℤ) → β → ℤ)
    (hValid : ∀ (u v : ℕ → ℤ), (∀ i < r, v i = u i) → Valid u → Valid v)
    (hvalue : ∀ a (u v : ℕ → ℤ), (∀ i < r, v i = u i) → value a v = value a u)
    (hTask : ∀ a ∈ tasks, ∀ start, r ≤ start →
      ∃ (code : List Instruction) (out : β → ℕ),
        code.length ≤ cost a ∧ (∀ b, out b < start+code.length) ∧
        ∀ u, Valid u → safe w u code ∧ (∀ i < start, run u code i = u i) ∧
          ∀ b, run u code (out b) = value a u b) :
    ∃ (code : List Instruction) (out : α → β → ℕ),
      code.length ≤ (tasks.map cost).sum ∧
      (∀ a ∈ tasks, ∀ b, out a b < r+code.length) ∧
      ∀ u, Valid u → safe w u code ∧ (∀ i < r, run u code i = u i) ∧
        ∀ a ∈ tasks, ∀ b, run u code (out a b) = value a u b := by
  classical
  have H (start : ℕ) (hstart : r ≤ start) :
      ∃ (code : List Instruction) (out : α → β → ℕ),
        code.length ≤ (tasks.map cost).sum ∧
        (∀ a ∈ tasks, ∀ b, out a b < start+code.length) ∧
        ∀ u, Valid u → safe w u code ∧ (∀ i < start, run u code i = u i) ∧
          ∀ a ∈ tasks, ∀ b, run u code (out a b) = value a u b := by
    induction tasks generalizing start with
    | nil =>
      exact ⟨[],fun _ _ => 0,by simp,by simp,fun _ _ => ⟨trivial,fun _ _ => rfl,by simp⟩⟩
    | cons a ts ih =>
      have hin : a ∈ a::ts := by simp
      obtain ⟨head,headOut,headCost,headAddr,headSpec⟩ := hTask a hin start hstart
      let mid := start+head.length
      obtain ⟨tail,tailOut,tailCost,tailAddr,tailSpec⟩ := ih
        (fun a ha => hTask a (List.mem_cons_of_mem _ ha)) mid (by dsimp [mid]; omega)
      let out (c : α) (b : β) := if c = a then headOut b else tailOut c b
      have hlen : (head++tail).length = head.length+tail.length := List.length_append ..
      refine ⟨head++tail,out,?_,?_,?_⟩
      · rw [hlen]
        exact Nat.add_le_add headCost tailCost
      · intro c hc b
        by_cases H : c = a
        · rw [show out c b = headOut b by simp [out,H],hlen,← Nat.add_assoc]
          exact (headAddr b).trans_le (Nat.le_add_right ..)
        · rw [show out c b = tailOut c b by simp [out,H],hlen,← Nat.add_assoc]
          exact tailAddr c ((List.mem_cons.mp hc).resolve_left H) b
      · intro u hu
        let v := run u head
        obtain ⟨hh,hkeep,hread⟩ := headSpec u hu
        have hscope (i : ℕ) (hi : i < r) : v i = u i := hkeep i (hi.trans_le hstart)
        obtain ⟨ht,htkeep,htread⟩ := tailSpec v (hValid u v hscope hu)
        rw [safe_append',run_append']
        refine ⟨⟨hh,ht⟩,fun i hi => (htkeep i (by dsimp [mid]; omega)).trans (hkeep i hi),?_⟩
        intro c hc b
        by_cases H : c = a
        · subst c
          rw [show out a b = headOut b by simp [out],htkeep _ (headAddr b)]
          exact hread b
        · rw [show out c b = tailOut c b by simp [out,H],
            htread c ((List.mem_cons.mp hc).resolve_left H) b,hvalue c u v hscope]
  exact H r le_rfl

private theorem compile_score (xs : List ℕ) (r zero M w : ℕ) (hz : zero < r)
    (hx : ∀ i ∈ xs, i < r) (hfit : xs.length*(M*M) < 2^w) :
    ∃ (code : List Instruction) (out : ℕ), code.length ≤ 2*xs.length ∧ out < r+code.length ∧
      ∀ u : ℕ → ℤ, u zero = 0 → (∀ i ∈ xs, (u i).natAbs ≤ M) →
        safe w u code ∧ (∀ i < r, run u code i = u i) ∧
        run u code out = (xs.map (fun i => (u i)^2)).sum ∧
        (run u code out).natAbs ≤ xs.length*(M*M) := by
  classical
  by_cases hempty : xs = []
  · subst xs
    exact ⟨[],zero,Nat.zero_le _,by simpa using hz,fun u H _ =>
      ⟨trivial,fun _ _ => rfl,by simpa [run] using H,by simp [run,H]⟩⟩
  let val (i : ℕ) (u : ℕ → ℤ) (_ : Unit) := (u (min i (r-1)))^2
  obtain ⟨squares,src,hslen,hsrc,hs⟩ := compose_traces (β := Unit) xs r w (fun _ => 1)
    (fun u => ∀ i ∈ xs, (u i).natAbs ≤ M) val
    (by intro u v H hh i hi; rw [H _ (hx _ hi)]; exact hh _ hi)
    (by
      intro i u v H
      funext j
      have h : min i (r-1) < r := (min_le_right ..).trans_lt (by omega)
      simp [val,H _ h])
    (by
      intro i hi top htop
      let code : List Instruction := [⟨.mul i i,top⟩]
      have h' : M*M < 2^w := by
        have hh : 1 ≤ xs.length := List.length_pos_iff.mpr hempty
        exact (Nat.le_mul_of_pos_left _ hh).trans_lt hfit
      refine ⟨code,fun _ => top,by simp [code],by simp [code],?_⟩
      intro u H
      have B := Nat.mul_le_mul (H _ hi) (H _ hi)
      refine ⟨⟨B.trans_lt h',trivial⟩,fun i hi => Function.update_of_ne (Nat.ne_of_lt hi) ..,?_⟩
      intro _
      change Function.update u top (u i*u i) top = _
      rw [Function.update_self]
      simp [val,pow_two,min_eq_left (show i ≤ r-1 by have := hx i hi; omega)])
  let start := r+squares.length
  let accum := xs.map fun i => src i ()
  have ha (j : ℕ) (hj : j ∈ accum) : j < start := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact hsrc i hi ()
  obtain ⟨sum,result,hsize,hresult,hsem⟩ := sum_schedule accum start zero w (M*M) 0 ha
    (hz.trans_le (Nat.le_add_right ..)) (by simpa [accum] using hfit)
  have hlo : (squares++sum).length ≤ 2*xs.length := by
    rw [List.length_append,hsize]
    have H : (xs.map (fun _ => (1:ℕ))).sum = xs.length := by
      induction xs <;> simp [*,Nat.add_comm]
    have hlen : squares.length ≤ xs.length := hslen.trans_eq H
    simpa [accum,two_mul] using Nat.add_le_add_right hlen xs.length
  refine ⟨squares++sum,result,hlo,?_,?_⟩
  · simpa [List.length_append,start,hsize,Nat.add_assoc] using hresult
  intro u hzero hb
  obtain ⟨hsc,hkeep,hread⟩ := hs u hb
  let v := run u squares
  have E (i : ℕ) (hi : i ∈ xs) : v (src i ()) = (u i)^2 := by simpa [val,min_eq_left (show i ≤ r-1 by have := hx i hi; omega)] using hread i hi ()
  have VB : ∀ i ∈ accum, (v i).natAbs ≤ M*M := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    rw [E _ hj,pow_two,Int.natAbs_mul]
    exact Nat.mul_le_mul (hb _ hj) (hb _ hj)
  have H0 : v zero = 0 := (hkeep _ hz).trans hzero
  obtain ⟨hss,hpres,H,BB⟩ := hsem v (by simp [H0]) VB
  have Hmap : accum.map v = xs.map (fun i => (u i)^2) := by
    rw [List.map_map]
    exact List.map_congr_left (fun i hi => E i hi)
  rw [agg_safe_append,agg_run_append]
  exact ⟨⟨hsc,hss⟩,fun i hi => (hpres _ (hi.trans_le (Nat.le_add_right ..))).trans (hkeep _ hi),
    by simpa [H0,Hmap] using H,by simpa [accum] using BB⟩

private theorem cmp_run_append (u : ℕ → ℤ) (a b : List Instruction) :
    run u (a++b) = run (run u a) b := by simp [run,List.foldl_append]

private theorem cmp_safe_append (w : ℕ) (u : ℕ → ℤ) (a b : List Instruction) :
    safe w u (a++b) ↔ safe w u a ∧ safe w (run u a) b := by
  induction a generalizing u with
  | nil => simp [safe,run]
  | cons i is ih =>
    change i.op.fits w u ∧ safe w (i.step u) (is++b) ↔
      (i.op.fits w u ∧ safe w (i.step u) is) ∧ safe w (run (i.step u) is) b
    rw [ih,and_assoc]

private theorem selection_family {p : ℕ} (a : ℕ) (x y : Fin p → ℕ) (r w : ℕ)
    (ha : a < r) (hx : ∀ i, x i < r) (hy : ∀ i, y i < r) :
    ∃ (code : List Instruction) (out : Fin p → ℕ), code.length = p ∧ (∀ i, out i < r+p) ∧
      ∀ u, safe w u code ∧ (∀ j < r, run u code j = u j) ∧
        ∀ i, run u code (out i) = if u a < 0 then u (x i) else u (y i) := by
  induction p generalizing r with
  | zero =>
    exact ⟨[],Fin.elim0,rfl,fun i => Fin.elim0 i,fun _ => ⟨trivial,fun _ _ => rfl,fun i => Fin.elim0 i⟩⟩
  | succ p ih =>
    let head : Instruction := ⟨.select a (x 0) (y 0),r⟩
    obtain ⟨tail,out,hlen,hout,h⟩ := ih (fun i => x i.succ) (fun i => y i.succ) (r+1)
      (by omega) (fun i => (hx i.succ).trans_le (Nat.le_succ r))
      (fun i => (hy i.succ).trans_le (Nat.le_succ r))
    let dst : Fin (p+1) → ℕ := Fin.cons r out
    refine ⟨head::tail,dst,by simp [hlen],?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [dst]
      · simpa [dst,Nat.add_assoc,Nat.add_comm 1] using hout j
    intro u
    let v := head.step u
    have H (i : ℕ) (hi : i < r) : v i = u i :=
      Function.update_of_ne (Nat.ne_of_lt hi) ..
    obtain ⟨hs,hkeep,hread⟩ := h v
    refine ⟨⟨trivial,hs⟩,fun i hi => (hkeep i (hi.trans_le (Nat.le_succ r))).trans (H i hi),?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change run v tail r = _
      rw [hkeep _ (Nat.lt_succ_self _)]
      exact Function.update_self ..
    · change run v tail (out j) = _
      rw [hread,H _ ha,H _ (hx _), H _ (hy _)]

private theorem choose_winner (p : ℕ) (start : ℕ × (Fin p → ℕ))
    (columns : List (ℕ × (Fin p → ℕ))) (r M w : ℕ)
    (hstart : start.1 < r ∧ ∀ i, start.2 i < r)
    (hcol : ∀ col ∈ columns, col.1 < r ∧ ∀ i, col.2 i < r)
    (hfit : 2*M < 2^w) :
    ∃ (code : List Instruction) (out : Fin p → ℕ),
      code.length = (p+3)*columns.length ∧ (∀ i, out i < r+code.length) ∧
      ∀ u : ℕ → ℤ, (u start.1).natAbs ≤ M → (∀ c ∈ columns, (u c.1).natAbs ≤ M) →
        safe w u code ∧ (∀ i < r, run u code i = u i) ∧
        ∃ best ∈ start::columns, (∀ c ∈ start::columns, u c.1 ≤ u best.1) ∧
          ∀ i, run u code (out i) = u (best.2 i) := by
  classical
  induction columns generalizing r start with
  | nil =>
    refine ⟨[],start.2,rfl,by simpa using hstart.2,fun u _ _ => ⟨trivial,fun _ _ => rfl,
      start,by simp,by simp,fun _ => rfl⟩⟩
  | cons cand cs ih =>
    have hc := hcol cand (by simp)
    let cmp : List Instruction := [⟨.neg cand.1,r⟩,⟨.add start.1 r,r+1⟩]
    let xv : Fin (p+1) → ℕ := Fin.cons cand.1 cand.2
    let yv : Fin (p+1) → ℕ := Fin.cons start.1 start.2
    have hX (i) : xv i < r+2 := by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hc.1.trans_le (Nat.le_add_right ..)
      · exact (hc.2 _).trans_le (Nat.le_add_right ..)
    have hY (i) : yv i < r+2 := by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hstart.1.trans_le (Nat.le_add_right ..)
      · exact (hstart.2 _).trans_le (Nat.le_add_right ..)
    obtain ⟨select,tag,hsel,htg,hselect⟩ :=
      selection_family (r+1) xv yv (r+2) w (by omega) hX hY
    let prior := r+(p+3)
    let chosen := (tag 0, fun i : Fin p => tag i.succ)
    have next : chosen.1 < prior ∧ ∀ i, chosen.2 i < prior :=
      ⟨by have := htg 0; dsimp [chosen,prior]; omega,
        fun i => by have := htg i.succ; dsimp [chosen,prior]; omega⟩
    obtain ⟨tail,out,hlen,hout,htail⟩ := ih chosen prior next
      (fun c hm => by
        obtain ⟨h₁,h₂⟩ := hcol c (List.mem_cons_of_mem _ hm)
        exact ⟨h₁.trans_le (Nat.le_add_right ..),fun j => (h₂ j).trans_le (Nat.le_add_right ..)⟩)
    have code_len : (cmp++select++tail).length = (p+3)*(cand::cs).length := by
      simp only [List.length_append,hsel,hlen,List.length_cons,Nat.mul_succ]
      change 2+(p+1)+(p+3)*cs.length = _
      omega
    refine ⟨cmp++select++tail,out,code_len,?_,?_⟩
    · intro i
      have E := hout i
      rw [code_len, List.length_cons,Nat.mul_succ,← hlen]
      dsimp [prior] at E
      omega
    · intro u hs hu
      let v := run u cmp
      have hv (i : ℕ) (hi : i < r) : v i = u i := by
        simp (disch := omega) [v,cmp,run,Instruction.step,Operation.eval,Function.update_of_ne]
      have htest : v (r+1) = u start.1 - u cand.1 := by
        simp (disch := omega) [v,cmp,run,Instruction.step,Operation.eval,Function.update_of_ne,sub_eq_add_neg,hstart.1]
      have hcM := hu cand (by simp)
      have hsc : safe w u cmp := by
        simp (disch := omega) [cmp,safe,Instruction.step,Operation.fits,Operation.eval,
          Function.update_of_ne,Int.natAbs_neg,hstart.1]
        omega
      obtain ⟨hss,hpres,hread⟩ := hselect v
      let t := run v select
      have ht (i : ℕ) (hi : i < r) : t i = u i :=
        (hpres i (hi.trans_le (Nat.le_add_right ..))).trans (hv i hi)
      let bestOld := if u start.1 < u cand.1 then cand else start
      have hbestOld : t chosen.1 = u bestOld.1 ∧ ∀ i, t (chosen.2 i) = u (bestOld.2 i) := by
        have subst_value (i : Fin (p+1)) :
            t (tag i) = if u start.1 < u cand.1 then u (xv i) else u (yv i) := by
          have Hx : xv i < r := Fin.cases hc.1 hc.2 i
          have Hy : yv i < r := Fin.cases hstart.1 hstart.2 i
          have E := hread i
          change t (tag i) = _ at E
          simpa only [htest,hv _ Hx,hv _ Hy,sub_neg] using E
        refine ⟨?_,?_⟩
        · rw [show chosen.1 = tag 0 from rfl,subst_value 0]
          split <;> simp [bestOld,xv,yv, *]
        · intro i
          rw [show chosen.2 i = tag i.succ from rfl,subst_value i.succ]
          split <;> simp [bestOld,xv,yv, *]
      have hbest : (u bestOld.1).natAbs ≤ M := by dsimp [bestOld]; split <;> assumption
      have dom : u start.1 ≤ u bestOld.1 ∧ u cand.1 ≤ u bestOld.1 := by
        dsimp only [bestOld]; split <;> constructor <;> omega
      have mono : bestOld = start ∨ bestOld = cand := by dsimp [bestOld]; split <;> simp
      obtain ⟨hts,htk,best,hm,hmax,hout'⟩ := htail t (by rwa [hbestOld.1])
        (fun c hm => by rw [ht _ (hcol c (List.mem_cons_of_mem _ hm)).1]; exact hu c (List.mem_cons_of_mem _ hm))
      simp only [cmp_run_append,cmp_safe_append]
      refine ⟨⟨⟨hsc,hss⟩,hts⟩,fun j hj => (htk _ (by dsimp [prior]; omega)).trans (ht _ hj),?_⟩
      rcases List.mem_cons.mp hm with hm | hm
      · subst best
        refine ⟨bestOld,by rcases mono with H|H <;> simp [H],?_,fun i => (hout' i).trans (hbestOld.2 i)⟩
        intro c hc'
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact dom.1
        rcases List.mem_cons.mp hc' with rfl | hm'
        · exact dom.2
        have H := hmax c (List.mem_cons_of_mem _ hm')
        rwa [ht _ (hcol c (List.mem_cons_of_mem _ hm')).1,hbestOld.1] at H
      · refine ⟨best, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm),?_,?_⟩
        · intro c hc'
          have Hb : t best.1 = u best.1 := ht _ (hcol best (List.mem_cons_of_mem _ hm)).1
          have H := hmax chosen (by simp)
          rw [hbestOld.1,Hb] at H
          rcases List.mem_cons.mp hc' with rfl | hc'
          · exact dom.1.trans H
          rcases List.mem_cons.mp hc' with rfl | hm'
          · exact dom.2.trans H
          have J := hmax c (List.mem_cons_of_mem _ hm')
          rwa [ht _ (hcol c (List.mem_cons_of_mem _ hm')).1,Hb] at J
        · intro i
          exact (hout' i).trans (ht _ ((hcol best (List.mem_cons_of_mem _ hm)).2 i))

private theorem maximum_column_trace {d : ℕ} (hd : 0 < d) (ar ai : Fin d → Fin d → ℕ)
    (r zero M w : ℕ) (hz : zero < r) (ha : ∀ i j, ar i j < r ∧ ai i j < r)
    (hfit : 2*((2*d)*(M*M)) < 2^w) :
    ∃ (code : List Instruction) (ore oim : Fin d → ℕ),
      code.length ≤ d*(4*d) + (2*d+3)*d ∧
        (∀ i, ore i < r+code.length ∧ oim i < r+code.length) ∧
        ∀ u : ℕ → ℤ, u zero = 0 →
          (∀ i j, (u (ar i j)).natAbs ≤ M ∧ (u (ai i j)).natAbs ≤ M) →
          let A : Section5IntegerMatrix d := ⟨fun i j => u (ar i j),fun i j => u (ai i j)⟩
          safe w u code ∧ (∀ i<r, run u code i = u i) ∧
          ∃ j : Fin d, (∀ k, A.columnScore k ≤ A.columnScore j) ∧
            ∀ i, run u code (ore i) = A.re i j ∧ run u code (oim i) = A.im i j := by
  classical
  let tasks := (Finset.univ : Finset (Fin d)).toList
  let addr (j : Fin d) : Fin (d+d) → ℕ := Fin.addCases (fun i => ar i j) (fun i => ai i j)
  let src (j : Fin d) := List.ofFn (addr j)
  have haddr (j : Fin d) (i : Fin (d+d)) : addr j i < r := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [addr] using (ha i j).1
    · change addr j (Fin.natAdd d i) < r
      simpa only [addr, Fin.addCases_right] using (ha i j).2
  let V (u : ℕ → ℤ) := u zero = 0 ∧ ∀ i j, (u (ar i j)).natAbs ≤ M ∧ (u (ai i j)).natAbs ≤ M
  let Score (j : Fin d) (u : ℕ → ℤ) (_ : Unit) :=
    ((src j).map (fun i => (u i)^2)).sum
  obtain ⟨pre,score,hlen,hscore,hpre⟩ :=
    compose_traces tasks r w (fun _ => 4*d) V Score
      (by intro u v H hh; simpa [V,H _ hz,H _ (ha _ _).1,H _ (ha _ _).2] using hh)
      (by
        intro j u v H
        funext q
        have E : (src j).map (fun i => (v i)^2) = (src j).map (fun i => (u i)^2) := by
          apply List.map_congr_left
          intro i hi
          obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hi
          rw [H _ (haddr j k)]
        unfold Score
        rw [E])
      (by
        intro j _ start hstart
        have hSrc (i : ℕ) (hi : i ∈ src j) : i < start := by
          obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hi
          exact (haddr _ _).trans_le hstart
        have H : (src j).length*(M*M) < 2^w := by
          have h : (src j).length = 2*d := by simp [src,two_mul]
          rw [h]; omega
        obtain ⟨code,out,hh,ho,hr⟩ := compile_score (src j) start zero M w (hz.trans_le hstart) hSrc H
        have HL : 2*(src j).length = 4*d := by simp [src,two_mul]; omega
        refine ⟨code,fun _ => out,hh.trans_eq HL,fun _ => ho,?_⟩
        intro u hu
        have hval (i : ℕ) (hi : i ∈ src j) : (u i).natAbs ≤ M := by
          obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hi
          refine Fin.addCases (fun a => ?_) (fun a => ?_) k
          · simpa [addr] using (hu.2 a j).1
          · change (u (addr j (Fin.natAdd d a))).natAbs ≤ M
            simpa only [addr, Fin.addCases_right] using (hu.2 a j).2
        obtain ⟨hs,hp,he,_⟩ := hr u hu.1 hval
        exact ⟨hs,hp,fun _ => he⟩)
  let next := r+pre.length
  let j0 : Fin d := ⟨0,hd⟩
  let reps (j : Fin d) := (score j (),addr j)
  let l := tasks.map reps
  have Hrep (j : Fin d) : (reps j).1 < next ∧ ∀ i, (reps j).2 i < next :=
    ⟨hscore j (by simp [tasks]) (),fun i => (haddr j i).trans_le (Nat.le_add_right ..)⟩
  have Hlist (r : ℕ × (Fin (d+d) → ℕ)) (hr : r ∈ l) : r.1 < next ∧ ∀ i, r.2 i < next := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
    exact Hrep j
  obtain ⟨pick,out,hsize,hout,hsel⟩ := choose_winner (d+d) (reps j0) l next ((2*d)*(M*M)) w
    (Hrep j0) Hlist hfit
  have hpLen : pre.length ≤ d*(4*d) := by simpa [tasks] using hlen
  have hsLen : pick.length = (2*d+3)*d := by simp [hsize,l,tasks,two_mul]
  refine ⟨pre++pick,fun i => out (i.castAdd d),fun i => out (Fin.natAdd d i),?_,?_,?_⟩
  · rw [List.length_append,hsLen]; omega
  · intro i
    simpa [next,List.length_append,Nat.add_assoc,hsize] using
      And.intro (hout (i.castAdd d)) (hout (Fin.natAdd d i))
  intro u hz0 hB A
  let v := run u pre
  obtain ⟨hS,hkeep,hRead⟩ := hpre u ⟨hz0,hB⟩
  have hv (i : ℕ) (hi : i < r) : v i = u i := hkeep i hi
  have equate (j : Fin d) : v (score j ()) = A.columnScore j := by
    have H := hRead j (by simp [tasks]) ()
    change v (score j ()) = _ at H
    rw [H]
    simp only [Score, src, List.map_ofFn,List.sum_ofFn,Function.comp_def,Fin.sum_univ_add,
      addr,Fin.addCases_left,Fin.addCases_right,Section5IntegerMatrix.columnScore,Finset.sum_add_distrib,A]
  have hscoreB (j : Fin d) : (v (score j ())).natAbs ≤ (2*d)*(M*M) := by
    have H := hRead j (by simp [tasks]) ()
    change v (score j ()) = ((src j).map fun i => (u i)^2).sum at H
    rw [H]
    have Hnon : 0 ≤ ((src j).map (fun i => (u i)^2)).sum := by
      simp only [src,List.map_ofFn,List.sum_ofFn]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs,abs_of_nonneg Hnon]
    simp only [src,List.map_ofFn,List.sum_ofFn]
    calc
      _ ≤ ∑ _ : Fin (d+d), ((M*M:ℕ):ℤ) := by
        apply Finset.sum_le_sum
        intro i _
        have hb : (u (addr j i)).natAbs ≤ M := by
          refine Fin.addCases (fun a => ?_) (fun a => ?_) i
          · simpa [addr] using (hB a j).1
          · change (u (addr j (Fin.natAdd d a))).natAbs ≤ M
            simpa only [addr, Fin.addCases_right] using (hB a j).2
        have E : ((u (addr j i))^2).natAbs ≤ M*M := by
          rw [pow_two,Int.natAbs_mul]
          exact Nat.mul_le_mul hb hb
        have He : (u (addr j i))^2 = ((((u (addr j i))^2).natAbs : ℕ):ℤ) := by
          rw [Int.natCast_natAbs,abs_of_nonneg (sq_nonneg _)]
        change (u (addr j i))^2 ≤ _
        rw [He]
        exact_mod_cast E
      _ = _ := by push_cast; simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast; ring
  obtain ⟨hPick,hkeepP,best,hmem,hmax,houtP⟩ := hsel v (hscoreB j0)
    (fun p hp => by obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp; exact hscoreB j)
  have hBest : ∃ j : Fin d, best = reps j := by
    rcases List.mem_cons.mp hmem with he | he
    · exact ⟨j0,he⟩
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
      exact ⟨j,rfl⟩
  obtain ⟨j,rfl⟩ := hBest
  rw [agg_safe_append, agg_run_append]
  refine ⟨⟨hS,hPick⟩,fun i hi => (hkeepP _ (hi.trans_le (Nat.le_add_right ..))).trans (hv _ hi),j,?_,?_⟩
  · intro k
    have H : reps k ∈ reps j0::l := List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k,by simp [tasks],rfl⟩)
    simpa only [reps,equate] using hmax _ H
  · intro i
    exact ⟨by simpa only [reps,addr,Fin.addCases_left,hv _ (ha _ _).1,A] using houtP (i.castAdd d),
      by simpa only [reps,addr,Fin.addCases_right,hv _ (ha _ _).2,A] using houtP (Fin.natAdd d i)⟩

open HKOT23.FiniteDecoder

private theorem replicate_power {d : ℕ} (T : Section5IntegerMatrix d) (v : ℕ) :
    (List.replicate v T).foldl Section5IntegerMatrix.mul (.one d) = T.power v := by
  induction v with
  | zero => rfl
  | succ v ih =>
    rw [List.replicate_succ', List.foldl_append]
    exact congrArg (fun S => S.mul T) ih

private theorem repeat_read_power {d : ℕ} (I A : GaussianWires d) (u : ℕ → ℤ)
    (hI : I.read u = .one d) (v : ℕ) :
    (List.replicate v A).foldl (fun X Y => X.mul (Y.read u)) (I.read u) = (A.read u).power v := by
  rw [hI,← replicate_power]
  induction v with
  | zero => rfl
  | succ v ih =>
    simp only [List.replicate_succ',
      List.foldl_append,List.foldl_cons,List.foldl_nil,ih]

private theorem bounded_power {d : ℕ} (T : Section5IntegerMatrix d) (B v : ℕ)
    (hT : ∀ i j, (T.re i j).natAbs ≤ B ∧ (T.im i j).natAbs ≤ B) :
    ∀ i j, ((T.power v).re i j).natAbs ≤ (2*d*B)^v ∧
      ((T.power v).im i j).natAbs ≤ (2*d*B)^v := by
  induction v with
  | zero =>
    intro i j
    by_cases h : i = j <;> simp [Section5IntegerMatrix.power,Section5IntegerMatrix.one,Matrix.one_apply,h]
  | succ v ih =>
    intro i j
    have H := product_bound (T.power v) T ((2*d*B)^v) B ih hT i j
    rwa [show 2*d*((2*d*B)^v*B) = (2*d*B)^(v+1) by rw [pow_succ]; ring] at H

/-- Computes the power and selects one of its exact maximum-score columns. -/
theorem solution {d : ℕ} (hd : 0 < d) (ar ai ir ii : Fin d → Fin d → ℕ)
    (r zero B w v : ℕ) (hz : zero < r)
    (ha : ∀ i j, ar i j < r ∧ ai i j < r) (hi : ∀ i j, ir i j < r ∧ ii i j < r)
    (hB : 0 < B) :
    let M := (2*d*B)^v
    M < 2^w → 2*((2*d)*(M*M)) < 2^w →
    ∃ (code : List Instruction) (ore oim : Fin d → ℕ),
      code.length ≤ 9*d^3*v + d*(4*d) + (2*d+3)*d ∧
      (∀ i, ore i < r+code.length ∧ oim i < r+code.length) ∧
      ∀ u : ℕ → ℤ, u zero = 0 →
        (∀ i j, u (ir i j) = (Section5IntegerMatrix.one d).re i j ∧
          u (ii i j) = (Section5IntegerMatrix.one d).im i j) →
        (∀ i j, (u (ar i j)).natAbs ≤ B ∧ (u (ai i j)).natAbs ≤ B) →
        let T : Section5IntegerMatrix d := ⟨fun i j => u (ar i j),fun i j => u (ai i j)⟩
        let Y := T.power v
        safe w u code ∧ (∀ i<r, run u code i = u i) ∧
        ∃ j : Fin d, (∀ k, Y.columnScore k ≤ Y.columnScore j) ∧
          ∀ i, run u code (ore i) = Y.re i j ∧ run u code (oim i) = Y.im i j := by
  intro M hM hScore
  let A : GaussianWires d := ⟨ar,ai⟩
  let I : GaussianWires d := ⟨ir,ii⟩
  have Hpos : 1 ≤ 2*d*B := Nat.succ_le_of_lt (by positivity)
  obtain ⟨pc,Yw,hpc,hyw,hp⟩ := gaussianFold_schedule I (List.replicate v A) r zero B w
    hz hi (fun A' H => by obtain rfl := List.eq_of_mem_replicate H; exact ha)
    Hpos 1 (by simpa using hM)
  have hc : pc.length = 9*d^3*v := by simpa using hpc
  let r' := r+pc.length
  obtain ⟨mc,ore,oim,hm,ho,hmax⟩ := maximum_column_trace hd Yw.re Yw.im r' zero M w
    (hz.trans_le (Nat.le_add_right ..)) hyw hScore
  refine ⟨pc++mc,ore,oim,?_,?_,?_⟩
  · rw [List.length_append,hc]; omega
  · intro j
    simpa [r',List.length_append,Nat.add_assoc] using ho j
  intro u hzero hid hu T Y
  have HId : I.read u = .one d := by
    exact same_integer_matrix _ _ (by ext i j; exact (hid i j).1) (by ext i j; exact (hid i j).2)
  have HI : I.bounded u 1 := by
    intro i j
    change ((I.read u).re i j).natAbs ≤ 1 ∧ ((I.read u).im i j).natAbs ≤ 1
    rw [HId]
    by_cases h : i = j <;> simp [Section5IntegerMatrix.one,Matrix.one_apply,h]
  obtain ⟨hs,hp',he⟩ := hp u hzero HI
    (fun A' h => by obtain rfl := List.eq_of_mem_replicate h; exact hu)
  rw [repeat_read_power I A u HId v] at he
  have hY : Yw.read (run u pc) = Y := he
  have hYb : Yw.bounded (run u pc) M := by
    intro i j
    change ((Yw.read (run u pc)).re i j).natAbs ≤ M ∧ ((Yw.read (run u pc)).im i j).natAbs ≤ M
    rw [hY]
    exact bounded_power T B v hu i j
  obtain ⟨hs',hg,j,hscore,hvals⟩ := hmax (run u pc) ((hp' _ hz).trans hzero) hYb
  change (∀ k, (Yw.read (run u pc)).columnScore k ≤ (Yw.read (run u pc)).columnScore j) at hscore
  change (∀ i, run (run u pc) mc (ore i) = (Yw.read (run u pc)).re i j ∧
    run (run u pc) mc (oim i) = (Yw.read (run u pc)).im i j) at hvals
  rw [hY] at hscore hvals
  rw [agg_run_append,agg_safe_append]
  exact ⟨⟨hs,hs'⟩,fun i hi => (hg i (hi.trans_le (Nat.le_add_right ..))).trans (hp' i hi),j,hscore,hvals⟩
