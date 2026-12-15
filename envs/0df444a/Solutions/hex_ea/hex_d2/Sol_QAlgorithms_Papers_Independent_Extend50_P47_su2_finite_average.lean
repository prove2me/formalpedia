-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P47.su2_finite_average
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:06:31.859758+00:00
-- url     : https://prove2.me/submissions/8e2b48e2-6a8c-40d2-b8f4-832a72ef4b04

import Definitions.hex_d8.hex_84.Def_QAlgorithms_Papers_Independent_Extend50_P47
import Mathlib.MeasureTheory.Measure.Haar.Unique
noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P47 Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
namespace Singlet
local notation "U2" => Matrix.unitaryGroup Bool ℂ
local notation "SU2" => Matrix.specialUnitaryGroup Bool ℂ
local notation "M" => Matrix Bool Bool ℂ
local notation "D" => Matrix (Bool×Bool) (Bool×Bool) ℂ
attribute [local instance] su2MeasurableSpace su2BorelSpace u2MeasurableSpace u2BorelSpace
def s (p : Bool×Bool) : ℂ := if p.1=p.2 then 0 else if p.1 then -1 else 1
def P : D := fun i j => s i*s j/2
theorem pure : pureDensity booleanSinglet=P := by
  have sq : (Real.sqrt 2 : ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h : (((Real.sqrt 2 : ℂ)⁻¹)^2)=1/2 := by rw [inv_pow,sq]; ring
  ext ⟨a,b⟩ ⟨c,d⟩; cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [pureDensity,booleanSinglet,P,s,← sq,← pow_two] <;> ring_nf <;> simp [sq,h]
def K (a : M) : D := a.kronecker a
end Singlet
end
noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Extend50.P47
open scoped Matrix.Norms.L2Operator
namespace FiniteSinglet
private def row {A : Type*} (a b c d : A) (p : Bool×Bool) : A :=
  bif p.1 then (bif p.2 then d else c) else (bif p.2 then b else a)
private theorem scaled (a : Matrix Bool Bool ℂ) :
    bilateral a=(2:ℂ)⁻¹ • Singlet.K (1+Complex.I • a) := by
  let t : ℂ := (Real.sqrt 2 : ℂ)/2
  have h : t*t=(2:ℂ)⁻¹ := by
    have h : (Real.sqrt 2 : ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    dsimp [t]; linear_combination h/4
  have eq : pauliAxisRotation a (-Real.pi/2)=t • (1+Complex.I • a) := by
    unfold pauliAxisRotation
    rw [show -Real.pi/2/2=-(Real.pi/4) by ring,Real.cos_neg,Real.sin_neg,Real.sin_pi_div_four,Real.cos_pi_div_four]
    push_cast; simp [t,smul_add,smul_smul,mul_comm]
  unfold bilateral; rw [eq]
  ext i j
  change (t*_) * (t*_)= (2:ℂ)⁻¹*(_*_)
  rw [← h]; ring

private def mx : Matrix (Bool×Bool) (Bool×Bool) ℂ :=
  row (row (1/2) (Complex.I/2) (Complex.I/2) (-1/2)) (row (Complex.I/2) (1/2) (-1/2) (Complex.I/2)) (row (Complex.I/2) (-1/2) (1/2) (Complex.I/2)) (row (-1/2) (Complex.I/2) (Complex.I/2) (1/2))
private def my : Matrix (Bool×Bool) (Bool×Bool) ℂ :=
  row (row (1/2) (1/2) (1/2) (1/2)) (row (-1/2) (1/2) (-1/2) (1/2)) (row (-1/2) (-1/2) (1/2) (1/2)) (row (1/2) (-1/2) (-1/2) (1/2))
private def mz : Matrix (Bool×Bool) (Bool×Bool) ℂ :=
  row (row (Complex.I) (0) (0) (0)) (row (0) (1) (0) (0)) (row (0) (0) (1) (0)) (row (0) (0) (0) (-Complex.I))
private def mxx : Matrix (Bool×Bool) (Bool×Bool) ℂ :=
  row (row (0) (0) (0) (-1)) (row (0) (0) (-1) (0)) (row (0) (-1) (0) (0)) (row (-1) (0) (0) (0))
private def myy : Matrix (Bool×Bool) (Bool×Bool) ℂ :=
  row (row (0) (0) (0) (1)) (row (0) (0) (-1) (0)) (row (0) (-1) (0) (0)) (row (1) (0) (0) (0))
private def mzz : Matrix (Bool×Bool) (Bool×Bool) ℂ :=
  row (row (-1) (0) (0) (0)) (row (0) (1) (0) (0)) (row (0) (0) (1) (0)) (row (0) (0) (0) (-1))
private def mxy : Matrix (Bool×Bool) (Bool×Bool) ℂ :=
  row (row (-Complex.I/2) (1/2) (1/2) (Complex.I/2)) (row (Complex.I/2) (1/2) (-1/2) (Complex.I/2)) (row (Complex.I/2) (-1/2) (1/2) (Complex.I/2)) (row (-Complex.I/2) (-1/2) (-1/2) (Complex.I/2))
private def myz : Matrix (Bool×Bool) (Bool×Bool) ℂ :=
  row (row (Complex.I/2) (1/2) (1/2) (-Complex.I/2)) (row (-Complex.I/2) (1/2) (-1/2) (-Complex.I/2)) (row (-Complex.I/2) (-1/2) (1/2) (-Complex.I/2)) (row (Complex.I/2) (-1/2) (-1/2) (-Complex.I/2))
private def mzx : Matrix (Bool×Bool) (Bool×Bool) ℂ :=
  row (row (Complex.I/2) (-1/2) (-1/2) (-Complex.I/2)) (row (Complex.I/2) (1/2) (-1/2) (Complex.I/2)) (row (Complex.I/2) (-1/2) (1/2) (Complex.I/2)) (row (Complex.I/2) (1/2) (1/2) (-Complex.I/2))
private def myx : Matrix (Bool×Bool) (Bool×Bool) ℂ :=
  row (row (Complex.I/2) (Complex.I/2) (Complex.I/2) (Complex.I/2)) (row (-1/2) (1/2) (-1/2) (1/2)) (row (-1/2) (-1/2) (1/2) (1/2)) (row (-Complex.I/2) (Complex.I/2) (Complex.I/2) (-Complex.I/2))
private def mxyxy : Matrix (Bool×Bool) (Bool×Bool) ℂ :=
  row (row (Complex.I/2) (-Complex.I/2) (-Complex.I/2) (Complex.I/2)) (row (1/2) (1/2) (-1/2) (-1/2)) (row (1/2) (-1/2) (1/2) (-1/2)) (row (-Complex.I/2) (-Complex.I/2) (-Complex.I/2) (-Complex.I/2))
private def myzyz : Matrix (Bool×Bool) (Bool×Bool) ℂ :=
  row (row (-Complex.I/2) (Complex.I/2) (Complex.I/2) (-Complex.I/2)) (row (1/2) (1/2) (-1/2) (-1/2)) (row (1/2) (-1/2) (1/2) (-1/2)) (row (Complex.I/2) (Complex.I/2) (Complex.I/2) (Complex.I/2))
private def mzxzx : Matrix (Bool×Bool) (Bool×Bool) ℂ :=
  row (row (-Complex.I/2) (-Complex.I/2) (-Complex.I/2) (-Complex.I/2)) (row (-1/2) (1/2) (-1/2) (1/2)) (row (-1/2) (-1/2) (1/2) (1/2)) (row (Complex.I/2) (-Complex.I/2) (-Complex.I/2) (Complex.I/2))
private def myxyx : Matrix (Bool×Bool) (Bool×Bool) ℂ :=
  row (row (-Complex.I/2) (-1/2) (-1/2) (Complex.I/2)) (row (-Complex.I/2) (1/2) (-1/2) (-Complex.I/2)) (row (-Complex.I/2) (-1/2) (1/2) (-Complex.I/2)) (row (-Complex.I/2) (1/2) (1/2) (Complex.I/2))
private theorem ex : bilateral pauliX=mx := by
  rw [scaled]
  ext ⟨a,b⟩ ⟨c,d⟩; cases a <;> cases b <;> cases c <;> cases d <;> norm_num [Singlet.K,Matrix.kronecker,pauliX,Matrix.one_apply,Matrix.diagonal_apply,mx,row] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring
private theorem ey : bilateral pauliY=my := by
  rw [scaled]
  ext ⟨a,b⟩ ⟨c,d⟩; cases a <;> cases b <;> cases c <;> cases d <;> norm_num [Singlet.K,Matrix.kronecker,pauliY,Matrix.one_apply,Matrix.diagonal_apply,my,row] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring
private theorem ez : bilateral pauliZ=mz := by
  rw [scaled]
  ext ⟨a,b⟩ ⟨c,d⟩; cases a <;> cases b <;> cases c <;> cases d <;> norm_num [Singlet.K,Matrix.kronecker,pauliZ,Matrix.one_apply,Matrix.diagonal_apply,mz,row] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring
private theorem exx : mx*mx=mxx := by
  ext ⟨a,b⟩ ⟨c,d⟩; rw [Matrix.mul_apply]; simp only [Fintype.sum_prod_type,Fintype.sum_bool]; cases a <;> cases b <;> cases c <;> cases d <;> norm_num [mx,mx,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,mxx,row] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring
private theorem eyy : my*my=myy := by
  ext ⟨a,b⟩ ⟨c,d⟩; rw [Matrix.mul_apply]; simp only [Fintype.sum_prod_type,Fintype.sum_bool]; cases a <;> cases b <;> cases c <;> cases d <;> norm_num [my,my,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,myy,row] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring
private theorem ezz : mz*mz=mzz := by
  ext ⟨a,b⟩ ⟨c,d⟩; rw [Matrix.mul_apply]; simp only [Fintype.sum_prod_type,Fintype.sum_bool]; cases a <;> cases b <;> cases c <;> cases d <;> norm_num [mz,mz,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,mzz,row] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring
private theorem exy : mx*my=mxy := by
  ext ⟨a,b⟩ ⟨c,d⟩; rw [Matrix.mul_apply]; simp only [Fintype.sum_prod_type,Fintype.sum_bool]; cases a <;> cases b <;> cases c <;> cases d <;> norm_num [mx,my,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,mxy,row] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring
private theorem eyz : my*mz=myz := by
  ext ⟨a,b⟩ ⟨c,d⟩; rw [Matrix.mul_apply]; simp only [Fintype.sum_prod_type,Fintype.sum_bool]; cases a <;> cases b <;> cases c <;> cases d <;> norm_num [my,mz,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,myz,row] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring
private theorem ezx : mz*mx=mzx := by
  ext ⟨a,b⟩ ⟨c,d⟩; rw [Matrix.mul_apply]; simp only [Fintype.sum_prod_type,Fintype.sum_bool]; cases a <;> cases b <;> cases c <;> cases d <;> norm_num [mz,mx,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,mzx,row] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring
private theorem eyx : my*mx=myx := by
  ext ⟨a,b⟩ ⟨c,d⟩; rw [Matrix.mul_apply]; simp only [Fintype.sum_prod_type,Fintype.sum_bool]; cases a <;> cases b <;> cases c <;> cases d <;> norm_num [my,mx,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,myx,row] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring
private theorem exyxy : mxy*mxy=mxyxy := by
  ext ⟨a,b⟩ ⟨c,d⟩; rw [Matrix.mul_apply]; simp only [Fintype.sum_prod_type,Fintype.sum_bool]; cases a <;> cases b <;> cases c <;> cases d <;> norm_num [mxy,mxy,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,mxyxy,row] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring
private theorem eyzyz : myz*myz=myzyz := by
  ext ⟨a,b⟩ ⟨c,d⟩; rw [Matrix.mul_apply]; simp only [Fintype.sum_prod_type,Fintype.sum_bool]; cases a <;> cases b <;> cases c <;> cases d <;> norm_num [myz,myz,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,myzyz,row] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring
private theorem ezxzx : mzx*mzx=mzxzx := by
  ext ⟨a,b⟩ ⟨c,d⟩; rw [Matrix.mul_apply]; simp only [Fintype.sum_prod_type,Fintype.sum_bool]; cases a <;> cases b <;> cases c <;> cases d <;> norm_num [mzx,mzx,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,mzxzx,row] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring
private theorem eyxyx : myx*myx=myxyx := by
  ext ⟨a,b⟩ ⟨c,d⟩; rw [Matrix.mul_apply]; simp only [Fintype.sum_prod_type,Fintype.sum_bool]; cases a <;> cases b <;> cases c <;> cases d <;> norm_num [myx,myx,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,myxyx,row] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring
theorem exact_average : (12:ℂ)⁻¹ • twelveRotations.sum = pureDensity booleanSinglet := by
  rw [Singlet.pure]; unfold twelveRotations
  simp only [ex,ey,ez,List.sum_cons,List.sum_nil,add_zero]
  simp only [show mx*my*mx*my=mxy*mxy by rw [← exy,Matrix.mul_assoc (mx*my)],show my*mz*my*mz=myz*myz by rw [← eyz,Matrix.mul_assoc (my*mz)],show mz*mx*mz*mx=mzx*mzx by rw [← ezx,Matrix.mul_assoc (mz*mx)],show my*mx*my*mx=myx*myx by rw [← eyx,Matrix.mul_assoc (my*mx)]]
  rw [exx,eyy,ezz,exy,eyz,ezx,eyx,exyxy,eyzyz,ezxzx,eyxyx]
  ext ⟨a,b⟩ ⟨c,d⟩; simp only [Matrix.smul_apply,Matrix.add_apply]; cases a <;> cases b <;> cases c <;> cases d <;> norm_num [Singlet.P,Singlet.s,row,Matrix.one_apply,mxx,myy,mzz,mxy,myz,mzx,myx,mxyxy,myzyz,mzxzx,myxyx] <;> ring
end FiniteSinglet
end

noncomputable section

namespace QAlgorithms.Papers.Independent.Extend50.P47

open scoped ComplexConjugate ComplexOrder Matrix Matrix.Norms.L2Operator Manifold ContDiff

open MeasureTheory

open QAlgorithms.Papers.Independent.Information100.P60 (Mat)

open QAlgorithms.Papers.Independent.Information100.P56 (normalizedChoi)

variable {G S R P T A B C D R2 S2 : Type*}

variable [Fintype G] [Group G] [DecidableEq G]

variable [Fintype S] [DecidableEq S] [Nonempty S]

variable [Fintype R] [DecidableEq R] [Nonempty R]

variable [Fintype P] [DecidableEq P] [Nonempty P]

variable [Fintype T] [DecidableEq T] [Nonempty T]

variable [Fintype A] [DecidableEq A] [Nonempty A]

variable [Fintype B] [DecidableEq B] [Nonempty B]

variable [Fintype C] [DecidableEq C] [Nonempty C]

variable [Fintype D] [DecidableEq D] [Nonempty D]

variable [Fintype R2] [DecidableEq R2] [Nonempty R2]

variable [Fintype S2] [DecidableEq S2] [Nonempty S2]

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P47.su2MeasurableSpace

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P47.su2BorelSpace

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P47.u2MeasurableSpace

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P47.u2BorelSpace

/-- PDF pp.23–24, (162)–(166): twelve explicit bilateral rotations average to
the same singlet projector; no direct-product group assertion is used. -/
theorem _root_.solution :
    (12 : ℂ)⁻¹ • twelveRotations.sum = pureDensity booleanSinglet := FiniteSinglet.exact_average

end QAlgorithms.Papers.Independent.Extend50.P47

end
