-- Prove2me | solution 1 for RSGPaper.QuarticClauseAdjustment.adjusts_clause
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T11:20:14.257465+00:00
-- url     : https://prove2.me/submissions/1dd9cf16-9cd3-4100-bb98-d65716f6cea4

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface
import Theorems.hex_4c.hex_62.Thm_RSGPaper_QuarticNormalizationSecond_label_constants
import Mathlib
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticFirstPolar

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan

variable {m : ℕ}

theorem dot_swap (u v : Cube m) : dot u v = dot v u := by
  simp only [dot]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem dot_left_add (u v z : Cube m) : dot (u+v) z = dot u z+dot v z := by
  rw [dot_swap (u+v),dot_right_add,dot_swap z u,dot_swap z v]

private theorem distribute_quadratic {A : Type} [AddCommGroup A] [Module Bit A] (x y : A) (s t : Bit) :
    (s+t) • (x+y) + s•x + t•y = s•y + t•x := by
  rw [add_smul,smul_add,smul_add]
  calc
    _ = s•y+t•x+(s•x+s•x)+(t•y+t•y) := by abel
    _ = _ := by rw [QuarticCayley.double,QuarticCayley.double,add_zero,add_zero]

theorem polar_eq (a b : Position m) : quadratic (a+b) + quadratic a + quadratic b = polar a b := by
  rcases a with ⟨u,v,s⟩
  rcases b with ⟨x,y,t⟩
  change ((s+t)•(v+y)+s•v+t•y, (s+t)•(u+x)+s•u+t•x,
    dot (u+x) (v+y)+dot u v+dot x y) = (s•y+t•v,s•x+t•u,dot u y+dot x v)
  rw [distribute_quadratic,distribute_quadratic,dot_left_add,dot_right_add,dot_right_add]
  have repeats : ∀ z : Bit, z+z=0 := by decide
  have last : dot u v + dot u y + (dot x v + dot x y) + dot u v + dot x y =
      dot u y + dot x v := by
    calc
      _ = dot u y+dot x v+(dot u v+dot u v)+(dot x y+dot x y) := by abel
      _ = _ := by rw [repeats,repeats,add_zero,add_zero]
  rw [last]

theorem clause_offset (M : Cube m →ₗ[Bit] Cube m) (u : Cube m) :
    profile M (u,0,1) = polar (u,0,1) (u+M u,0,0) := by
  change (1•(0 : Cube m)+M 0,1•u+M u,dot u 0+0) =
    (1•(0 : Cube m)+0•0,1•(u+M u)+0•u,dot u 0+dot (u+M u) 0)
  simp [dot]

end RSGPaper.QuarticFirstPolar

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticGuardRows

open BooleanMonomials
open QuarticDirectionSpan
open QuarticFirstPolar

variable {m : ℕ}

def firstPolarMap (a : Position m) : Position m →ₗ[Bit] Position m where
  toFun := polar a
  map_add' b c := by
    change
      (a.2.2 • (b.2.1+c.2.1) + (b.2.2+c.2.2) • a.2.1,
        a.2.2 • (b.1+c.1) + (b.2.2+c.2.2) • a.1,
        CubicGauge.dot a.1 (b.2.1+c.2.1) + CubicGauge.dot (b.1+c.1) a.2.1) = _
    rw [dot_right_add,dot_left_add]
    simp only [smul_add,add_smul,polar,Prod.mk_add_mk,Prod.mk.injEq]
    exact ⟨by abel, by abel, by abel⟩
  map_smul' z b := by
    have cases : ∀ z : Bit, z = 0 ∨ z = 1 := by decide
    rcases cases z with rfl | rfl <;> simp [polar,CubicGauge.dot]

end RSGPaper.QuarticGuardRows

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticJointGuards

open BooleanMonomials
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticGuardRows

variable {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]

theorem delta_zero (a : A) (f : A → B) (origin : f 0 = 0) : delta a f 0 = f a := by
  simp [delta,origin]

variable {m : ℕ}

end RSGPaper.QuarticJointGuards

end

section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace RSGPaper.QuarticAffineDifference

open BooleanMonomials
open QuarticJointGuards

variable {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]

theorem adding (f g : A → B) (a x : A) :
    QuarticJointGuards.delta a (f+g) x = QuarticJointGuards.delta a f x + QuarticJointGuards.delta a g x := by
  simp only [QuarticJointGuards.delta,Pi.add_apply]
  abel

end RSGPaper.QuarticAffineDifference

end

section

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace RSGPaper.QuarticNormalizeProfile

open RSGRecognition
open BooleanMonomials
open QuarticDirectionSpan
open QuarticFirstPolar

def polarization {A B : Type} [Add A] [Add B] (f : A → B) (a b : A) : B :=
  f (a+b)+f a+f b

variable {k : ℕ}

def crossMap (M : Cube k →ₗ[Bit] Cube k) : Position k →ₗ[Bit] Position k where
  toFun p := (M p.2.1, M p.1, 0)
  map_add' p q := by
    change (M (p.2.1+q.2.1), M (p.1+q.1), (0 : Bit)) =
      (M p.2.1+M q.2.1,M p.1+M q.1,(0 : Bit)+0)
    rw [map_add,map_add,add_zero]
  map_smul' a p := by
    change (M (a•p.2.1),M (a•p.1),(0 : Bit)) = (a•M p.2.1,a•M p.1,a•(0 : Bit))
    rw [map_smul,map_smul,smul_zero]

theorem profile_polar (M : Cube k →ₗ[Bit] Cube k) (a b : Position k) :
    polarization (profile M) a b = polar a b := by
  change quadratic (a+b)+crossMap M (a+b)+(quadratic a+crossMap M a)+
    (quadratic b+crossMap M b) = _
  rw [map_add]
  calc
    _ = (quadratic (a+b)+quadratic a+quadratic b) +
        (crossMap M a+crossMap M a)+(crossMap M b+crossMap M b) := by abel
    _ = _ := by rw [QuarticCayley.double,QuarticCayley.double,add_zero,add_zero,polar_eq]

end RSGPaper.QuarticNormalizeProfile

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticField

variable {F : Type} [Field F]

theorem cubicPolar_is_polar [CharP F 2] (a b : F) :
    (a + b) ^ 3 + a ^ 3 + b ^ 3 = cubicPolar a b := by
  unfold cubicPolar
  have sum : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
    calc
      _ = a ^ 2 + b ^ 2 + (a * b + a * b) := by ring
      _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]
  rw [pow_succ, sum, add_mul]
  calc
    _ = a * b * (a + b) + (a ^ 3 + a ^ 3) + (b ^ 3 + b ^ 3) := by ring
    _ = _ := by simp only [CharTwo.add_self_eq_zero, add_zero]

section Trace

variable [Finite F] [Algebra (ZMod 2) F]

local notation "trace" => Algebra.trace (ZMod 2) F

end Trace

end RSGPaper.QuarticField

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticSecondPolar

open QuarticField

variable {F : Type} [Field F] [CharP F 2] [Algebra (ZMod 2) F]

local notation "K" => ZMod 2

theorem squarefree_polar (linear : F →ₗ[K] F) (a b : F) :
    squarefreePart linear (a+b) + squarefreePart linear a + squarefreePart linear b =
      fieldPolar a b := by
  change ((a+b)^3+linear (a+b)) + (a^3+linear a) + (b^3+linear b) = cubicPolar a b
  rw [map_add,← cubicPolar_is_polar]
  calc
    _ = (a+b)^3+a^3+b^3+(linear a+linear a)+(linear b+linear b) := by abel
    _ = _ := by rw [CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,add_zero,add_zero]

theorem second_polar_correct (linear : F →ₗ[K] F) (a b : Position F) :
    secondProfile linear (a+b)+secondProfile linear a+secondProfile linear b = secondPolar a b := by
  rcases a with ⟨x,f,n⟩
  rcases b with ⟨y,g,m⟩
  apply Prod.ext
  · apply DFunLike.ext
    intro z
    change (f+g) (fieldPolar (x+y) z)+f (fieldPolar x z)+g (fieldPolar y z) =
      f (fieldPolar y z)+g (fieldPolar x z)
    simp only [map_add,LinearMap.add_apply]
    calc
      _ = f (fieldPolar y z)+g (fieldPolar x z)+
        (f (fieldPolar x z)+f (fieldPolar x z))+(g (fieldPolar y z)+g (fieldPolar y z)) := by abel
      _ = _ := by simp only [CharTwo.add_self_eq_zero,add_zero]
  · apply Prod.ext
    · change (squarefreePart linear (x+y)+(n+m))+(squarefreePart linear x+n)+
        (squarefreePart linear y+m) = fieldPolar x y
      calc
        _ = squarefreePart linear (x+y)+squarefreePart linear x+squarefreePart linear y+(n+n)+(m+m) := by abel
        _ = _ := by rw [CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,add_zero,add_zero,squarefree_polar]
    · change (0 : F)+0+0 = 0
      simp

end RSGPaper.QuarticSecondPolar

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticDifferenceDegree

open BooleanMonomials

variable {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]

def Kills : ℕ → (A → Bit) → Prop
  | 0,f => f = 0
  | n+1,f => ∀ a, Kills n (QuarticJointGuards.delta a f)

def shift (a : A) (f : A → Bit) : A → Bit := fun x => f (x+a)

theorem delta_zero (a : A) : QuarticJointGuards.delta a (0 : A → Bit) = 0 := by
  funext x
  change (0 : Bit)+0=0
  simp

theorem kills_zero (n : ℕ) : Kills n (0 : A → Bit) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    intro a
    rw [delta_zero]
    exact ih

theorem kills_later (n : ℕ) (f : A → Bit) (h : Kills n f) : Kills (n+1) f := by
  induction n generalizing f with
  | zero =>
    change f = 0 at h
    rw [h]
    exact kills_zero _
  | succ n ih =>
    intro a
    exact ih _ (h a)

theorem kills_mono (n m : ℕ) (h : n ≤ m) (f : A → Bit) (hf : Kills n f) : Kills m f := by
  induction m, h using Nat.le_induction with
  | base => exact hf
  | succ m _ ih => exact kills_later m f ih

theorem delta_add (a : A) (f g : A → Bit) : QuarticJointGuards.delta a (f+g) = QuarticJointGuards.delta a f+QuarticJointGuards.delta a g := by
  funext x
  change f (x+a)+g (x+a)+(f x+g x) = f (x+a)+f x+(g (x+a)+g x)
  abel

theorem kills_add (n : ℕ) (f g : A → Bit) (hf : Kills n f) (hg : Kills n g) : Kills n (f+g) := by
  induction n generalizing f g with
  | zero =>
    change f = 0 at hf
    change g = 0 at hg
    change f+g=0
    simp [hf,hg]
  | succ n ih =>
    intro a
    rw [delta_add]
    exact ih _ _ (hf a) (hg a)

theorem delta_shift (a b : A) (f : A → Bit) : QuarticJointGuards.delta b (shift a f) = shift a (QuarticJointGuards.delta b f) := by
  funext x
  simp only [QuarticJointGuards.delta,shift,add_assoc,add_comm a b]

theorem kills_shift (n : ℕ) (a : A) (f : A → Bit) (hf : Kills n f) : Kills n (shift a f) := by
  induction n generalizing f with
  | zero =>
    change f=0 at hf
    subst f
    rfl
  | succ n ih =>
    intro b
    rw [delta_shift]
    exact ih _ (hf b)

theorem delta_product (a : A) (f g : A → Bit) :
    QuarticJointGuards.delta a (f*g) = QuarticJointGuards.delta a f * shift a g + f * QuarticJointGuards.delta a g := by
  funext x
  change f (x+a)*g (x+a)+f x*g x =
    (f (x+a)+f x)*g (x+a)+f x*(g (x+a)+g x)
  calc
    _ = f (x+a)*g (x+a)+f x*g x+(f x*g (x+a)+f x*g (x+a)) := by
      rw [QuarticCayley.double,add_zero]
    _ = _ := by ring

theorem kills_product (m n : ℕ) (f g : A → Bit) (hf : Kills (m+1) f) (hg : Kills (n+1) g) :
    Kills (m+n+1) (f*g) := by
  have bound (total : ℕ) : ∀ m n : ℕ, m+n = total → ∀ f g : A → Bit,
      Kills (m+1) f → Kills (n+1) g → Kills (m+n+1) (f*g) := by
    induction total using Nat.strong_induction_on with
    | h total smaller =>
      intro p q sum u v hu hv a
      rw [delta_product]
      apply kills_add
      · cases p with
        | zero =>
          have vanish : QuarticJointGuards.delta a u = 0 := hu a
          rw [vanish,zero_mul]
          exact kills_zero _
        | succ p =>
          have lower := smaller (p+q) (by omega) p q rfl (QuarticJointGuards.delta a u)
            (shift a v) (hu a) (kills_shift _ a v hv)
          simpa only [Nat.succ_add] using lower
      · cases q with
        | zero =>
          have vanish : QuarticJointGuards.delta a v = 0 := hv a
          rw [vanish,mul_zero]
          exact kills_zero _
        | succ q => exact smaller (p+q) (by omega) p q rfl u (QuarticJointGuards.delta a v) hu (hv a)
  exact bound (m+n) m n rfl f g hf hg

theorem kills_constant (c : Bit) : Kills 1 (fun _ : A => c) := by
  intro a
  funext x
  exact QuarticCayley.double c

theorem kills_linear (f : A →ₗ[Bit] Bit) : Kills 2 f := by
  intro a
  have constant : QuarticJointGuards.delta a f = fun _ => f a := by
    funext x
    simp only [QuarticJointGuards.delta,map_add]
    rw [add_right_comm,QuarticCayley.double,zero_add]
  rw [constant]
  exact kills_constant _

theorem kills_smul (n : ℕ) (c : Bit) (f : A → Bit) (h : Kills n f) : Kills n (c•f) := by
  have bit : ∀ b : Bit, b=0 ∨ b=1 := by decide
  rcases bit c with rfl | rfl
  · rw [zero_smul]
    exact kills_zero _
  · rwa [one_smul]

theorem kills_sum {I : Type} (n : ℕ) (s : Finset I) (f : I → A → Bit)
    (h : ∀ i ∈ s, Kills n (f i)) : Kills n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (kills_zero n : Kills n (0 : A → Bit))
  | @insert i s outside ih =>
    rw [Finset.sum_insert outside]
    exact kills_add n _ _ (h i (Finset.mem_insert_self _ _)) (ih fun j mem => h j (Finset.mem_insert_of_mem mem))

theorem kills_product_linear {I : Type} (s : Finset I) (forms : I → A →ₗ[Bit] Bit) :
    Kills (s.card+1) (∏ i ∈ s, (forms i : A → Bit)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,zero_add,Finset.prod_empty]
    change Kills 1 (fun _ : A => (1 : Bit))
    exact kills_constant 1
  | @insert i s outside ih =>
    rw [Finset.prod_insert outside,Finset.card_insert_of_notMem outside]
    simpa only [Nat.one_add] using kills_product 1 s.card _ _ (kills_linear (forms i)) ih

variable {k : ℕ}

theorem kills_monomial (s : Finset (Fin k)) : Kills (s.card+1) (monomial s) := by
  have expand : monomial s = ∏ i ∈ s, (LinearMap.proj i : Cube k →ₗ[Bit] Bit).toFun := by
    funext x
    simp [monomial,Finset.prod_apply,LinearMap.proj_apply]
  rw [expand]
  exact kills_product_linear s (fun i => LinearMap.proj i)

theorem kills_eval (c : Coefficients k) (degree : ℕ) (bound : ∀ s, degree < s.card → c s = 0) :
    Kills (degree+1) (eval c) := by
  have expand : eval c = ∑ s : Finset (Fin k), c s • monomial s := by
    funext x
    simp [eval,Finset.sum_apply,smul_eq_mul]
  rw [expand]
  apply kills_sum
  intro s _
  by_cases good : s.card ≤ degree
  · exact kills_smul _ _ _ (kills_mono _ _ (Nat.add_le_add_right good 1) _ (kills_monomial s))
  · rw [bound s (Nat.lt_of_not_ge good),zero_smul]
    exact kills_zero _

theorem kills_gradient (c : Coefficients k) (degree : ℕ) (bound : ∀ s, degree+1 < s.card → c s = 0)
    (i : Fin k) : Kills (degree+1) (fun x => CubicGauge.gradient c x i) := by
  change Kills (degree+1) (eval (derivative i c))
  apply kills_eval
  intro s large
  unfold derivative
  split
  · rfl
  · rename_i outside
    apply bound
    rw [Finset.card_insert_of_notMem outside]
    omega

end RSGPaper.QuarticDifferenceDegree

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

noncomputable section

namespace RSGPaper.QuarticNativeCorrection

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticFirstCorrection

variable {m : ℕ}

theorem canonical_difference (M : Cube m →ₗ[Bit] Cube m) (a x : Position m) :
    profile M (x+a)+profile M x = profile M a+polar a x := by
  have polarRead := QuarticNormalizeProfile.profile_polar M a x
  change profile M (a+x)+profile M a+profile M x = polar a x at polarRead
  calc
    _ = profile M (x+a)+profile M x+(profile M a+profile M a) := by
      rw [QuarticCayley.double,add_zero]
    _ = profile M a+(profile M (a+x)+profile M a+profile M x) := by
      rw [add_comm x a]
      abel
    _ = _ := by rw [polarRead]

end RSGPaper.QuarticNativeCorrection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticSecondProfile

open QuarticField
open QuarticSecondPolar
open QuarticNativeCorrection
open QuarticFirstPolar

variable {F : Type} [Field F] [CharP F 2] [Algebra (ZMod 2) F]

local notation "K" => ZMod 2

theorem difference (linear : F →ₗ[K] F) (a x : Position F) :
    secondProfile linear (x+a)+secondProfile linear x = secondProfile linear a+secondPolar a x := by
  have pol := second_polar_correct linear a x
  calc
    _ = secondProfile linear (x+a)+secondProfile linear x+(secondProfile linear a+secondProfile linear a) := by
      rw [QuarticCayley.double,add_zero]
    _ = secondProfile linear a+(secondProfile linear (a+x)+secondProfile linear a+secondProfile linear x) := by
      rw [add_comm x a]
      abel
    _ = _ := by rw [pol]

variable {m : ℕ}

theorem native_difference (P : QuarticDirectionSpan.Position m →ₗ[K] Position F)
    (embed : Gradient F →ₗ[K] QuarticDirectionSpan.Position m) (linear : F →ₗ[K] F)
    (a x : QuarticDirectionSpan.Position m) :
    native P embed linear (x+a)+native P embed linear x = native P embed linear a+embed (secondPolar (P a) (P x)) := by
  unfold native
  rw [map_add P,← map_add embed,difference,map_add embed]

end RSGPaper.QuarticSecondProfile

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticLiteralDirection

open BooleanMonomials
open QuarticChannelLayout
open QuarticFieldCoordinates
open QuarticNativeSecond
open QuarticSliceCoefficients

theorem first_offset {side : ℕ} (x : Data side) : firstProfile side (a x) = QuarticFirstPolar.polar (a x) (b x) :=
  QuarticFirstPolar.clause_offset (mask side) (firstInput x)

theorem firstFields {side : ℕ} (x : Data side) :
    positionFields (dataWidth side) (firstInput x) =
      (dataField x,0,
        QuarticSecondPolar.squarefreePart
          (removeLinearCube (fieldWidth (dataWidth side)) (by unfold fieldWidth; omega)) (dataField x) +
        QuarticSecondPolar.fieldPolar (dataField x) (dataField (QuarticClauseBit.excludeGroup (group side) 0 x))) :=
  LinearEquiv.apply_symm_apply _ _

theorem firstBlock {side : ℕ} (x : Data side) :
    (blocks (dataWidth side) (firstInput x)).1 = (splitCube (dataWidth side) (dataWidth side+3)).symm (x,0) := by
  apply (coordinates (fieldWidth (dataWidth side)) (by unfold fieldWidth; omega)).injective
  exact congrArg Prod.fst (firstFields x)

theorem blocks_first_read (data : ℕ) (u : Cube (nativeWidth data)) (i : Fin (fieldWidth data)) :
    (blocks data u).1 i = u (i.castAdd (fieldWidth data+fieldWidth data)) := rfl

theorem data_read {side : ℕ} (x : Data side) (i : Fin (dataWidth side)) :
    firstInput x ((layout side).dataInput i) = x i := by
  have same : (layout side).dataInput i =
      (i.castAdd (dataWidth side+3)).castAdd (fieldWidth (dataWidth side)+fieldWidth (dataWidth side)) :=
    Fin.ext rfl
  rw [same]
  calc
    _ = (blocks (dataWidth side) (firstInput x)).1 (i.castAdd (dataWidth side+3)) :=
      (blocks_first_read (dataWidth side) (firstInput x) (i.castAdd (dataWidth side+3))).symm
    _ = _ := by rw [firstBlock]; simp [splitCube]

end RSGPaper.QuarticLiteralDirection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

noncomputable section

namespace RSGPaper.QuarticProjectedData

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticPrimaryLayout
open QuarticNativeSecond

theorem read_at (side : ℕ) (x : Position side) (i : Fin (dataWidth side)) :
    read side x i = x.1 ((layout side).dataInput i) := rfl

theorem lift_at (side : ℕ) (x : Data side) : read side (lift side x) = x := by
  funext i
  rw [read_at]
  let u := (blocks (dataWidth side)).symm ((splitCube (dataWidth side) (dataWidth side+3)).symm (x,0),0,0)
  change u ((layout side).dataInput i) = x i
  have address : (layout side).dataInput i =
      (i.castAdd (dataWidth side+3)).castAdd (fieldWidth (dataWidth side)+fieldWidth (dataWidth side)) :=
    Fin.ext rfl
  rw [address]
  calc
    _ = (blocks (dataWidth side) u).1 (i.castAdd (dataWidth side+3)) :=
      (blocks_first_read _ _ _).symm
    _ = _ := by
      simp [u,splitCube]

theorem reads_a {side : ℕ} (x : Data side) : read side (a x) = x := by
  funext i
  exact data_read x i

end RSGPaper.QuarticProjectedData

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticThirdDerivatives

open BooleanMonomials
open CubicGauge
open QuarticDifferenceDegree
open QuarticTripleGuard

variable {k : ℕ}

theorem constant (f : Cube k → Bit) (degree : Kills 4 f) (a b c x : Cube k) : mixed f a b c x = value f a b c := by
  have disappear : direction x (mixed f a b c) = 0 := degree c b a x
  have at_zero := congrFun disappear (0 : Cube k)
  change mixed f a b c (0+x)+mixed f a b c 0 = 0 at at_zero
  rw [zero_add] at at_zero
  exact add_right_cancel (at_zero.trans (QuarticCayley.double _).symm)

end RSGPaper.QuarticThirdDerivatives

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace RSGPaper.QuarticDataTensor

open BooleanMonomials
open CubicGauge
open QuarticDifferenceDegree
open QuarticThirdDerivatives

variable {k : ℕ}

theorem coordinate_degree (p : Coefficients k) (bound : HomogeneousBound p) (i : Fin k) :
    Kills 4 (coordinate (gradient p) i) := kills_gradient p 3 bound i

theorem tensor_representation (p : Coefficients k) (bound : HomogeneousBound p) (a b c x : Cube k) :
    (fun i => mixed (coordinate (gradient p) i) a b c x) = tensor p a b c := by
  funext i
  exact constant _ (coordinate_degree p bound i) _ _ _ _

end RSGPaper.QuarticDataTensor

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticCanonicalData

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticProjectedData

variable {side : ℕ}

theorem profile_delta (p : Coefficients (dataWidth side)) (a x : Position side) :
    QuarticJointGuards.delta a (profile p) x =
      QuarticJointGuards.delta (read side a) (gradient p) (read side x) := by
  unfold QuarticJointGuards.delta profile
  rw [map_add]

end RSGPaper.QuarticCanonicalData

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

noncomputable section

namespace RSGPaper.QuarticSecondCorrection

open BooleanMonomials
open QuarticChannelLayout
open QuarticNativeSecond
open QuarticSecondPolar
open QuarticNativeCorrection

variable {F : Type} [Field F] [CharP F 2] [Algebra Bit F]

theorem canonical_difference (data : ℕ) (a x : Native data) :
    QuarticJointGuards.delta a (QuarticNativeSecond.profile data) x =
      QuarticNativeSecond.profile data a + nativePolar data a x :=
  QuarticSecondProfile.native_difference _ _ _ a x

theorem polar_comm (data : ℕ) (a b : Native data) : nativePolar data a b = nativePolar data b a := by
  have read (x y : Native data) : nativePolar data x y = QuarticNativeSecond.profile data (y+x) +
      QuarticNativeSecond.profile data y + QuarticNativeSecond.profile data x := by
    have h := canonical_difference data x y
    unfold QuarticJointGuards.delta at h
    rw [h]
    calc
      _ = nativePolar data x y + (QuarticNativeSecond.profile data x + QuarticNativeSecond.profile data x) := by
        rw [QuarticCayley.double,add_zero]
      _ = _ := by abel
  rw [read a b,read b a,add_comm b a]
  abel

theorem corrected_difference (data : ℕ) (f : Native data → Native data) (L : Native data →ₗ[Bit] Native data)
    (repr : ∀ x, f x = QuarticNativeSecond.profile data x + L x) (a x : Native data) :
    QuarticJointGuards.delta a f x = f a + nativePolar data a x := by
  unfold QuarticJointGuards.delta
  rw [repr (x+a),repr x,repr a,map_add]
  calc
    _ = (QuarticNativeSecond.profile data (x+a)+QuarticNativeSecond.profile data x)+L a + (L x+L x) := by abel
    _ = _ := by
      rw [QuarticCayley.double,add_zero]
      have base := canonical_difference data a x
      unfold QuarticJointGuards.delta at base
      rw [base]
      abel

end RSGPaper.QuarticSecondCorrection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1850000

noncomputable section

namespace RSGPaper.QuarticLocalProfiles

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticFieldCoordinates
open QuarticNativeSecond
open QuarticLiteralDirection
open QuarticProjectedData
open QuarticGuardRows
open QuarticSecondCorrection

variable {side : ℕ}

theorem pull_delta {A B C : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B] [AddCommGroup C]
    (P : A →ₗ[Bit] B) (f : B → C) (a x : A) :
    QuarticJointGuards.delta a (f ∘ P) x = QuarticJointGuards.delta (P a) f (P x) := by
  change f (P (x+a))+f (P x) = f (P x+P a)+f (P x)
  rw [map_add]

theorem data_double (p : Coefficients (dataWidth side)) (a b x : Position side) :
    QuarticJointGuards.delta a (QuarticJointGuards.delta b (QuarticCanonicalData.profile p)) x =
      QuarticJointGuards.delta (read side a) (QuarticJointGuards.delta (read side b) (gradient p)) (read side x) := by
  have h : QuarticJointGuards.delta b (QuarticCanonicalData.profile p) =
      QuarticJointGuards.delta (read side b) (gradient p) ∘ read side :=
    funext (QuarticCanonicalData.profile_delta p b)
  rw [h,pull_delta]

theorem double_of_affine {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]
    (f : A → B) (c : B) (L : A →ₗ[Bit] B) (shape : ∀ x, f x = c+L x) (a x : A) :
    QuarticJointGuards.delta a f x = L a := by
  unfold QuarticJointGuards.delta
  rw [shape (x+a),shape x,map_add]
  calc
    _ = L a+(c+c)+(L x+L x) := by abel
    _ = _ := by rw [QuarticCayley.double,QuarticCayley.double,add_zero,add_zero]

theorem first_double (a b x : Position side) :
    QuarticJointGuards.delta a (QuarticJointGuards.delta b (firstProfile side)) x = QuarticFirstPolar.polar b a :=
  double_of_affine _ _ (firstPolarMap b) (QuarticNativeCorrection.canonical_difference (mask side) b) a x

end RSGPaper.QuarticLocalProfiles

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticCanonicalResidual

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticLocalProfiles
open QuarticDifferenceDegree
open QuarticProjectedData
open QuarticDataTensor
open QuarticGraphSteps (Channel Factor)

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

theorem data_third (p : Coefficients (dataWidth side)) (bound : HomogeneousBound p) (a b c x : Position side) :
    Δ a (Δ b (Δ c (QuarticCanonicalData.profile p))) x = tensor p (read side a) (read side b) (read side c) := by
  have eq : Δ b (Δ c (QuarticCanonicalData.profile p)) =
      (Δ (read side b) (Δ (read side c) (gradient p))) ∘ read side :=
    funext (data_double p b c)
  rw [eq,pull_delta]
  exact tensor_representation p bound (read side a) (read side b) (read side c) (read side x)

end RSGPaper.QuarticCanonicalResidual

end

section

set_option autoImplicit false
set_option maxHeartbeats 1880000

noncomputable section

namespace RSGPaper.QuarticNormalizationData

open BooleanMonomials
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticLocalProfiles
open QuarticCanonicalResidual
open QuarticNativeWitnessSpace
open QuarticProjectedData
open QuarticSecondCorrection
open QuarticDataTensor

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

theorem double_shape (f : Position side → Label side) (p : Coefficients (dataWidth side))
    (L : Position side →ₗ[Bit] Position side) (shape : Shape f p L) (a b x : Position side) :
    Δ a (Δ b f) x =
      (Δ a (Δ b (QuarticCanonicalData.profile p)) x,QuarticFirstPolar.polar b a,nativePolar (dataWidth side) b a) := by
  have repr : f = fun x => (QuarticCanonicalData.profile p x,firstProfile side x,
      QuarticNativeSecond.profile (dataWidth side) x+L x) := funext shape
  rw [repr]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact first_double a b x
    · let g := fun x => QuarticNativeSecond.profile (dataWidth side) x+L x
      have constant := double_of_affine (Δ b g) (g b) (nativePolar (dataWidth side) b)
        (corrected_difference (dataWidth side) g L (fun _ => rfl) b) a x
      exact constant

theorem triple_shape (f : Position side → Label side) (p : Coefficients (dataWidth side))
    (L : Position side →ₗ[Bit] Position side) (shape : Shape f p L) (degree : HomogeneousBound p)
    (a b c x : Position side) :
    Δ a (Δ b (Δ c f)) x = (tensor p (read side a) (read side b) (read side c),0,0) := by
  have h := funext (double_shape f p L shape b c)
  rw [h]
  apply Prod.ext
  · exact data_third p degree a b c x
  · apply Prod.ext
    · exact QuarticCayley.double _
    · exact QuarticCayley.double _

end RSGPaper.QuarticNormalizationData

end

section

set_option autoImplicit false
set_option maxHeartbeats 1660000

noncomputable section

namespace RSGPaper.QuarticSecondSupport

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticNativeSecond
open QuarticGuardTable
open QuarticGuardLaws
open QuarticNormalizeGuards
open QuarticGraphSteps (Channel)

variable {side : ℕ}

theorem member_iff (x : Position side) :
    x ∈ allowed side ↔ ∃ y : QuarticSecondPolar.Gradient (E (dataWidth side)),
      y.2.2 = 0 ∧ embedding (dataWidth side) y = x := Iff.rfl

end RSGPaper.QuarticSecondSupport

end

section

set_option autoImplicit false
set_option maxHeartbeats 1850000

noncomputable section

namespace RSGPaper.QuarticCancellation

open BooleanMonomials
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticNormalizationData
open QuarticNativeWitnessSpace
open QuarticProjectedData
open QuarticCoreHyperplane
open QuarticDataTensor
open QuarticSecondCorrection

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

def attainable (S : Submodule Bit (Position side → Label side)) (a : Position side) :
    Submodule Bit (Data side) where
  carrier := {z | ∃ h ∈ S, h 0 = 0 ∧ (∀ x, (h x).2 = 0) ∧ h a = (z,0,0)}
  zero_mem' := ⟨0,S.zero_mem,rfl,fun _ => rfl,rfl⟩
  add_mem' := by
    rintro z z' ⟨h,hs,h0,hquad,ha⟩ ⟨k,ks,k0,kquad,ka⟩
    refine ⟨h+k,S.add_mem hs ks,?_,?_,?_⟩
    · rw [Pi.add_apply,h0,k0,add_zero]
    · intro x
      change (h x).2+(k x).2 = 0
      rw [hquad,kquad,add_zero]
    · rw [Pi.add_apply,ha,ka]
      apply Prod.ext
      · rfl
      · exact add_zero _
  smul_mem' := by
    rintro t z ⟨h,hs,h0,hquad,ha⟩
    refine ⟨t•h,S.smul_mem t hs,?_,?_,?_⟩
    · rw [Pi.smul_apply,h0,smul_zero]
    · intro x
      change t • (h x).2 = 0
      rw [hquad,smul_zero]
    · rw [Pi.smul_apply,ha]
      apply Prod.ext
      · rfl
      · exact smul_zero _

theorem polar_supported (a b : Position side) :
    nativePolar (dataWidth side) a b ∈ QuarticSecondSupport.allowed side :=
  (QuarticSecondSupport.member_iff _).mpr ⟨_,rfl,rfl⟩

theorem can_cancel (S : Submodule Bit (Position side → Label side)) (closed : DifferenceClosed S)
    (f : Position side → Label side) (start : ∀ a, Δ a f ∈ S)
    (p : Coefficients (dataWidth side)) (L : Position side →ₗ[Bit] Position side)
    (shape : Shape f p L) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticSliceRead.QuarticEntries p weight) (positive : 0 < side)
    (a : Position side) : contracted p (read side a) ≤ attainable S a := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b,c,rfl⟩
  let v := Δ (lift side b) (Δ (lift side c) f)
  have v_mem : v ∈ S := closed _ (start (lift side c)) (lift side b)
  have second : (v 0).2.2 ∈ QuarticSecondSupport.allowed side := by
    change (Δ (lift side b) (Δ (lift side c) f) 0).2.2 ∈ _
    rw [double_shape f p L shape]
    exact polar_supported _ _
  have c_mem : (fun _ => v 0) ∈ S :=
    QuarticNormalizationSecond.label_constants S closed f start p L shape degree weight entries positive (v 0) second
  refine ⟨v+(fun _ => v 0),S.add_mem v_mem c_mem,?_⟩
  constructor
  · exact QuarticCayley.double (v 0)
  constructor
  · intro x
    change (v x).2+(v 0).2 = 0
    have same : (v x).2 = (v 0).2 := by
      change (Δ (lift side b) (Δ (lift side c) f) x).2 =
        (Δ (lift side b) (Δ (lift side c) f) 0).2
      rw [double_shape f p L shape,double_shape f p L shape]
    rw [same,QuarticCayley.double]
  · have reads : ((v+(fun _ : Position side => v 0)) : Position side → Label side) a = Δ a v 0 := by
      change v a+v 0 = v (0+a)+v 0
      rw [zero_add]
    rw [reads]
    unfold v
    rw [triple_shape f p L shape degree,lift_at,lift_at]

end RSGPaper.QuarticCancellation

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticLocalStabilizer

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticLocalProfiles
open QuarticFirstPolar
open QuarticGuardRows
open QuarticCanonicalProfiles

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

theorem polar_symm (a b : Position side) : polar a b = polar b a := by
  rcases a with ⟨u,v,s⟩
  rcases b with ⟨x,y,t⟩
  change (s•y+t•v,s•x+t•u,dot u y+dot x v) = (t•v+s•y,t•u+s•x,dot x v+dot u y)
  exact Prod.ext (add_comm _ _) (Prod.ext (add_comm _ _) (add_comm _ _))

theorem commute_differences {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (a b x : A) (f : A → B) : Δ a (Δ b f) x = Δ b (Δ a f) x := by
  unfold QuarticJointGuards.delta
  rw [add_assoc x a b,add_comm a b,← add_assoc x b a]
  abel

theorem reading_endpoint {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module Bit B]
    (a b : A) (f : A → B) : Δ a f 0+Δ a (Δ b f) 0 = Δ a f b := by
  rw [commute_differences a b]
  change Δ a f 0+(Δ a f (0+b)+Δ a f 0) = Δ a f b
  rw [zero_add,add_comm (Δ a f b) (Δ a f 0),QuarticCayley.cancel_twice]

end RSGPaper.QuarticLocalStabilizer

end

section

set_option autoImplicit false
set_option maxHeartbeats 1850000

noncomputable section

namespace RSGPaper.QuarticClauseAdjustment

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticNormalizationData
open QuarticNativeWitnessSpace
open QuarticCancellation
open QuarticDataTensor
open QuarticSecondCorrection
open QuarticProjectedData
open QuarticLocalStabilizer (polar_symm reading_endpoint)

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

theorem adjusts_clause (S : Submodule Bit (Position side → Label side)) (closed : DifferenceClosed S)
    (f : Position side → Label side) (start : ∀ a, Δ a f ∈ S)
    (p : Coefficients (dataWidth side)) (L : Position side →ₗ[Bit] Position side)
    (shape : Shape f p L) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticSliceRead.QuarticEntries p weight) (positive : 0 < side)
    (origin : f 0 = 0) (support : ∀ x, (f x).2.2 ∈ QuarticSecondSupport.allowed side)
    (u : Data side) (data_offset : QuarticClauseOffset.offset p u ∈ QuarticCoreHyperplane.contracted p u)
    (second_offset : (f (a u)).2.2 = nativePolar (dataWidth side) (a u) (b u)) :
    ∃ h ∈ S, (f+h) 0 = 0 ∧ (f+h) (a u) = 0 ∧
      ∀ x, (Δ (a u) (f+h) x).2.1 = QuarticFirstPolar.polar (a u) x := by
  let theDir := a u
  let theOffset := b u
  let D := QuarticCanonicalData.profile p
  have data_inside : QuarticClauseOffset.offset p u ∈ attainable S theDir := by
    apply can_cancel S closed f start p L shape degree weight entries positive
    change QuarticClauseOffset.offset p u ∈ QuarticCoreHyperplane.contracted p (read side theDir)
    rw [reads_a]
    exact data_offset
  obtain ⟨k,k_mem,k0,k_quad,k_end⟩ := data_inside
  let v := Δ theOffset f
  have v_mem : v ∈ S := start theOffset
  have v0 : v 0 = f theOffset := QuarticJointGuards.delta_zero theOffset f origin
  have c_mem : (fun _ => v 0) ∈ S := by
    apply QuarticNormalizationSecond.label_constants S closed f start p L shape degree weight entries positive
    change (v 0).2.2 ∈ QuarticSecondSupport.allowed side
    rw [v0]
    exact support theOffset
  let h := v+(fun _ => v 0)+k
  have h_mem : h ∈ S := S.add_mem (S.add_mem v_mem c_mem) k_mem
  have root : (f+h) 0 = 0 := by
    change f 0+(v 0+v 0+k 0) = 0
    rw [origin,k0,QuarticCayley.double,add_zero,add_zero]
  have expands (x : Position side) : Δ theDir (f+h) x =
      Δ theDir f x+Δ theDir (Δ theOffset f) x+Δ theDir k x := by
    unfold h v
    rw [QuarticAffineDifference.adding,QuarticAffineDifference.adding,QuarticAffineDifference.adding]
    have zero : Δ theDir (fun _ : Position side => Δ theOffset f 0) x = 0 := QuarticCayley.double _
    rw [zero,add_zero,add_assoc]
  have sub_first (x : Position side) :
      (Δ theDir (f+h) x).2.1 = QuarticFirstPolar.polar theDir x := by
    rw [expands,double_shape f p L shape]
    have first : (Δ theDir f x).2.1 =
        firstProfile side theDir+QuarticFirstPolar.polar theDir x := by
      have lhs := congrArg (fun z : Label side => z.2.1) (shape (x+theDir))
      have rhs := congrArg (fun z : Label side => z.2.1) (shape x)
      calc
        _ = firstProfile side (x+theDir)+firstProfile side x := congrArg₂ (·+·) lhs rhs
        _ = _ := QuarticNativeCorrection.canonical_difference (mask side) theDir x
    have killed : (Δ theDir k x).2.1 = 0 := by
      change (k (x+theDir)).2.1+(k x).2.1 = 0
      rw [show (k (x+theDir)).2.1 = 0 from congrArg Prod.fst (k_quad _),
        show (k x).2.1 = 0 from congrArg Prod.fst (k_quad _),add_zero]
    change (Δ theDir f x).2.1+QuarticFirstPolar.polar theOffset theDir+(Δ theDir k x).2.1 = _
    rw [first,killed,add_zero,polar_symm theOffset theDir]
    have offset : firstProfile side theDir = QuarticFirstPolar.polar theDir theOffset := first_offset u
    rw [offset,add_right_comm,QuarticCayley.double,zero_add]
  have end_derivative : Δ theDir (f+h) 0 = 0 := by
    apply Prod.ext
    · rw [expands,double_shape f p L shape]
      have read_f : (Δ theDir f 0).1 = Δ theDir D 0 := by
        have lhs := congrArg Prod.fst (shape ((0 : Position side)+theDir))
        have rhs := congrArg Prod.fst (shape (0 : Position side))
        exact congrArg₂ (·+·) lhs rhs
      change (Δ theDir f 0).1+Δ theDir (Δ theOffset D) 0+(Δ theDir k 0).1 = 0
      rw [read_f,reading_endpoint]
      have given : Δ theDir D theOffset = QuarticClauseOffset.offset p u := by
        unfold D QuarticClauseOffset.offset
        rw [QuarticCanonicalData.profile_delta,reads_a]
      have landed : (Δ theDir k 0).1 = QuarticClauseOffset.offset p u := by
        rw [QuarticJointGuards.delta_zero theDir k k0,k_end]
      rw [given,landed,QuarticCayley.double]
    · apply Prod.ext
      · rw [sub_first]
        exact map_zero (QuarticGuardRows.firstPolarMap theDir)
      · rw [expands,double_shape f p L shape]
        have read_f : (Δ theDir f 0).2.2 = (f theDir).2.2 :=
          congrArg (fun y : Label side => y.2.2) (QuarticJointGuards.delta_zero theDir f origin)
        have end_k : (Δ theDir k 0).2.2 = 0 := by
          rw [QuarticJointGuards.delta_zero theDir k k0]
          exact congrArg Prod.snd (k_quad _)
        change (Δ theDir f 0).2.2+nativePolar (dataWidth side) theOffset theDir+(Δ theDir k 0).2.2 = 0
        rw [read_f,show (f theDir).2.2 = _ from second_offset,polar_comm _ theOffset theDir,end_k,
          QuarticCayley.double,add_zero]
  rw [QuarticJointGuards.delta_zero theDir _ root] at end_derivative
  exact ⟨h,h_mem,root,end_derivative,sub_first⟩

end RSGPaper.QuarticClauseAdjustment

end

theorem solution :
∀ {side : ℕ}
  (S :
    Submodule RSGPaper.BooleanMonomials.Bit
      (RSGPaper.QuarticLiteralDirection.Position side → RSGPaper.QuarticCanonicalProfiles.Label side)),
  RSGPaper.QuarticNormalizationData.DifferenceClosed S →
    ∀ (f : RSGPaper.QuarticLiteralDirection.Position side → RSGPaper.QuarticCanonicalProfiles.Label side),
      (∀ (a : RSGPaper.QuarticLiteralDirection.Position side), RSGPaper.QuarticJointGuards.delta a f ∈ S) →
        ∀ (p : RSGPaper.BooleanMonomials.Coefficients (RSGPaper.QuarticChannelLayout.dataWidth side))
          (L :
            RSGPaper.QuarticLiteralDirection.Position side →ₗ[RSGPaper.BooleanMonomials.Bit]
              RSGPaper.QuarticLiteralDirection.Position side),
          RSGPaper.QuarticNormalizationData.Shape f p L →
            RSGPaper.QuarticDataTensor.HomogeneousBound p →
              ∀ (weight : RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.BooleanMonomials.Bit),
                RSGPaper.QuarticSliceRead.QuarticEntries p weight →
                  0 < side →
                    f 0 = 0 →
                      (∀ (x : RSGPaper.QuarticLiteralDirection.Position side),
                          (f x).2.2 ∈ RSGPaper.QuarticSecondSupport.allowed side) →
                        ∀ (u : RSGPaper.QuarticLiteralDirection.Data side),
                          RSGPaper.QuarticClauseOffset.offset p u ∈ RSGPaper.QuarticCoreHyperplane.contracted p u →
                            (f (RSGPaper.QuarticLiteralDirection.a u)).2.2 =
                                (RSGPaper.QuarticSecondCorrection.nativePolar
                                    (RSGPaper.QuarticChannelLayout.dataWidth side)
                                    (RSGPaper.QuarticLiteralDirection.a u))
                                  (RSGPaper.QuarticLiteralDirection.b u) →
                              ∃ h ∈ S,
                                (f + h) 0 = 0 ∧
                                  (f + h) (RSGPaper.QuarticLiteralDirection.a u) = 0 ∧
                                    ∀ (x : RSGPaper.QuarticLiteralDirection.Position side),
                                      (RSGPaper.QuarticJointGuards.delta (RSGPaper.QuarticLiteralDirection.a u) (f + h)
                                              x).2.1 =
                                        RSGPaper.QuarticFirstPolar.polar (RSGPaper.QuarticLiteralDirection.a u) x := RSGPaper.QuarticClauseAdjustment.adjusts_clause
#print axioms solution
