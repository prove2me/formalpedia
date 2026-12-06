-- Prove2me | solution 1 for ssc_d1_explicit_quotient
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:19.440586+00:00
-- url     : https://prove2.me/submissions/a6b60ce4-32bf-4116-a861-49abbc7c0b4e

import Definitions.hex_08.hex_f2.Def_SscExplicitRows
namespace ExplicitQuotientProof
open Ssc.D1.RingCode

private theorem evalPower {X R : Type} [CommRing R] (ops : Ssc.D1.RingCode X) (read : X → R)
    (ok : ops.Correct read) (one x : X) (ho : read one=1) (n : ℕ) :
    read (power ops one x n)=(read x)^n := by
  induction n with
  | zero => simpa [power] using ho
  | succ n ih => simp only [power,ok.2.2.2,ih,pow_succ]

private theorem residual {X R : Type} [CommRing R] (ops : Ssc.D1.RingCode X) (read : X → R)
    (ok : ops.Correct read) (one x : X) (oneVal : read one=1) (s : ℕ) :
    1-read x*read (refineInverse ops one x s one)=(1-read x)^(2^s) := by
  induction s with
  | zero => simp [refineInverse,oneVal]
  | succ s ih =>
    let b := refineInverse ops one x s one
    change 1-read x*read (ops.mul b (ops.sub (ops.add one one) (ops.mul x b)))=_
    rw [ok.2.2.2,ok.2.2.1,ok.2.1,ok.2.2.2,oneVal,pow_succ (2:ℕ),pow_mul]
    calc
      _ = (1-read x*read b)^2 := by ring
      _ = _ := congrArg (fun a : R => a^2) ih

end ExplicitQuotientProof

theorem solution {X R : Type} [CommRing R] (ops : Ssc.D1.RingCode X) (read : X → R) (ok : ops.Correct read)
    (integer : ℤ → X) (cast : ∀ j : ℤ, read (integer j)=(j:R)) (p a i v : ℕ)
    (va : v ≤ a) (vi : v ≤ i) (prec : (2:R)^p=0) (d : ℤ) (odd : Odd d) (z diagonal : X) (b : ℕ) :
    (2:R)^(b+1)*read (ops.crossingQuotient integer p a i v d z diagonal b)=
      Ssc.D1.tileCoefficient a i v d (read z) (read diagonal) b := by
  let one := integer 1
  let α := ops.power one (integer 2) (a-v)
  let β := ops.power one (integer 2) (i-v)
  let D := ops.add (integer d) (ops.mul (integer 2) (ops.mul α z))
  let U := ops.refineInverse one D p one
  have ho : read one=1 := (cast 1).trans (by simp)
  have two : read (integer 2)=2 := (cast 2).trans (by simp)
  have hα : read α=(2:R)^(a-v) := (ExplicitQuotientProof.evalPower ops read ok one _ ho _).trans (congrArg (fun x : R => x^(a-v)) two)
  have hβ : read β=(2:R)^(i-v) := (ExplicitQuotientProof.evalPower ops read ok one _ ho _).trans (congrArg (fun x : R => x^(i-v)) two)
  have aExp : (2:R)^(a+1-v)=2*2^(a-v) := by rw [show a+1-v=(a-v)+1 by omega,pow_succ']
  have iExp : (2:R)^(i+1-v)=2*2^(i-v) := by rw [show i+1-v=(i-v)+1 by omega,pow_succ']
  have den : read D=(d:R)+2^(a+1-v)*read z := by
    dsimp only [D]
    rw [ok.2.1,ok.2.2.2,ok.2.2.2,cast,two,hα,aExp,mul_assoc]
  have even : ∃ q : R, 1-read D=2*q := by
    obtain ⟨k,hk⟩ := odd
    refine ⟨-((k:R)+2^(a-v)*read z),?_⟩
    rw [den,hk,aExp]
    push_cast
    ring
  obtain ⟨q,hq⟩ := even
  have error := ExplicitQuotientProof.residual ops read ok one D ho p
  rw [hq,mul_pow,pow_eq_zero_of_le (Nat.lt_two_pow_self (n:=p)).le prec,zero_mul] at error
  have product : read D*read U=1 := (sub_eq_zero.mp error).symm
  have unit : IsUnit (read D) := isUnit_iff_exists_inv.mpr ⟨read U,product⟩
  have inv : read U=Ring.inverse (read D) := by
    calc
      _ = read U*(read D*Ring.inverse (read D)) := by rw [Ring.mul_inverse_cancel _ unit,mul_one]
      _ = _ := by rw [←mul_assoc,mul_comm (read U),product,one_mul]
  change 2^(b+1)*read (ops.mul (ops.mul (ops.mul (ops.mul α z) diagonal) U) (ops.power one (ops.mul β U) b))=_
  rw [ok.2.2.2,ok.2.2.2,ok.2.2.2,ok.2.2.2,ExplicitQuotientProof.evalPower ops read ok one (ops.mul β U) ho b,
    ok.2.2.2,hα,hβ,inv,den]
  unfold Ssc.D1.tileCoefficient
  rw [aExp,iExp,pow_succ (2:R)]
  simp only [mul_pow]
  ring
