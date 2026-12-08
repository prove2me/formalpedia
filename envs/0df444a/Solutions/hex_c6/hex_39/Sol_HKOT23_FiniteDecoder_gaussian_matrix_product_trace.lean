-- Prove2me | solution 1 for HKOT23.FiniteDecoder.gaussian_matrix_product_trace
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-08T19:28:11.290368+00:00
-- url     : https://prove2.me/submissions/b1735327-eb26-4102-9d56-70c4f7df2229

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

open HKOT23.FiniteDecoder

theorem solution {d : ℕ} (ar ai : Fin d → Fin d → ℕ)
    (factors : List ((Fin d → Fin d → ℕ) × (Fin d → Fin d → ℕ)))
    (r zero N w : ℕ) (hz : zero < r)
    (hA : ∀ i j, ar i j < r ∧ ai i j < r)
    (hF : ∀ B ∈ factors, ∀ i j, B.1 i j < r ∧ B.2 i j < r)
    (hN : 1 ≤ (2*d)*N) (M : ℕ) (hfit : M*((2*d)*N)^factors.length < 2^w) :
    ∃ (code : List Instruction) (ore oim : Fin d → Fin d → ℕ),
      code.length = (9*d^3)*factors.length ∧
      (∀ i j, ore i j < r+code.length ∧ oim i j < r+code.length) ∧
      ∀ u : ℕ → ℤ, u zero = 0 →
        (∀ i j, (u (ar i j)).natAbs ≤ M ∧ (u (ai i j)).natAbs ≤ M) →
        (∀ B ∈ factors, ∀ i j, (u (B.1 i j)).natAbs ≤ N ∧ (u (B.2 i j)).natAbs ≤ N) →
        let A : Section5IntegerMatrix d := ⟨fun i j => u (ar i j),fun i j => u (ai i j)⟩
        let O : Section5IntegerMatrix d := ⟨fun i j => run u code (ore i j),fun i j => run u code (oim i j)⟩
        safe w u code ∧ (∀ i < r, run u code i = u i) ∧
        O = factors.foldl (fun X Y => X.mul ⟨fun i j => u (Y.1 i j),fun i j => u (Y.2 i j)⟩) A := by
  let A : GaussianWires d := ⟨ar,ai⟩
  let convert (T : (Fin d → Fin d → ℕ) × (Fin d → Fin d → ℕ)) : GaussianWires d := ⟨T.1,T.2⟩
  let F := factors.map convert
  have ff (B : GaussianWires d) (hB : B ∈ F) : B.prior r := by
    obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hB
    exact hF T hT
  obtain ⟨code,out,hlen,hout,h⟩ := gaussianFold_schedule A F r zero N w hz hA ff hN M
    (by simpa [F] using hfit)
  refine ⟨code,out.re,out.im,by simpa [F] using hlen,hout,?_⟩
  intro u hzero ha hb
  obtain ⟨hs,hp,he⟩ := h u hzero ha
    (fun B hB => by obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hB; exact hb T hT)
  refine ⟨hs,hp,?_⟩
  simpa [F,List.foldl_map,convert,GaussianWires.read,A] using he
