-- Prove2me | solution 1 for QW01.pair_encoder
-- status  : ACCEPTED   (prove)
-- author  : @mprotti
-- created : 2026-12-18T00:49:17.362351+00:00
-- url     : https://prove2.me/submissions/00ee2f36-0f20-4c4f-81c5-a50858397efb

import Definitions.hex_75.hex_47.Def_QW01_Gates
import Definitions.hex_fc.hex_09.Def_QW01_recovers
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Theorems.hex_5c.hex_15.Thm_QW01_receiver_split

/- Triangle -/
/- The three labelled planes in Encoders.md. This verifies simultaneous
   symplectic coordinates, including the endpoint frame equations. It
   makes no assumption that such a coordinate argument alone proves an
   operator-algebra assertion about completely positive channels. -/
namespace Triangle
variable {F : Type*} [Field F] [NeZero (2:F)] [NeZero (3:F)]

@[ext] structure V (F : Type*) where
  x : F
  z : F

structure W (F : Type*) where
  a : V F
  b : V F
  c : V F

def e : V F := ⟨1,0⟩
def f : V F := ⟨0,1⟩
def w (x y : V F) : F := x.x*y.z - x.z*y.x
def area (x y : W F) := w x.a y.a + w x.b y.b + w x.c y.c
def M (v : V F) : V F := ⟨v.x, -3*v.z⟩
def K (v : V F) : V F := ⟨v.x, 6*v.x+4*v.z⟩
def P (v : V F) : W F := ⟨v, M v, K v⟩
def Q (v : V F) : W F := ⟨v, M ⟨v.x+v.z, v.z⟩, K v⟩
def S (v : V F) : W F := ⟨v, M ⟨-3*v.x+2*v.z, 4*v.x-3*v.z⟩,
                              K ⟨-3*v.x+2*v.z, v.x-v.z⟩⟩

def E (v : V F) : V F := ⟨(7*v.x+2*v.z)/3, (20*v.x+7*v.z)/3⟩
def O (v : V F) : V F := ⟨19*v.x/3 - (8*v.z/3)/3, 32*v.x-13*v.z/3⟩
def B (v : V F) : V F := ⟨v.x-v.z/3, v.z⟩
def Sp (u : V F → V F) := ∀ x y, w (u x) (u y) = w x y

omit [NeZero (2:F)] in
theorem rotations : Sp (E (F:=F)) ∧ Sp (O (F:=F)) ∧ Sp (B (F:=F)) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro x y <;> simp only [w,E,O,B] <;>
    field_simp [NeZero.ne (3:F)] <;> ring

omit [NeZero (2:F)] in
theorem registered (x : V F) :
    Q x = ⟨x,B (P x).b,(P x).c⟩ ∧
    S (E x) = ⟨E x,O (P x).b,E (P x).c⟩ := by
  simp only [Q,S,P,M,K,E,B,O,W.mk.injEq,V.mk.injEq]
  refine ⟨?_,?_⟩ <;> repeat' first | constructor | rfl
  all_goals field_simp [NeZero.ne (3:F)]; ring

omit [NeZero (2:F)] [NeZero (3:F)] in
theorem individual (x y : V F) :
    area (P x) (P y) = 2*w x y ∧ area (Q x) (Q y) = 2*w x y ∧
    area (S x) (S y) = 2*w x y := by
  simp only [P,Q,S,M,K,area,w]
  refine ⟨?_,?_,?_⟩ <;> ring

def H01 (v : V F) : V F := ⟨v.x - 3*v.z/2,v.z⟩
def H02 (v : V F) : V F := ⟨-v.x+v.z,-4*v.x+3*v.z⟩
def H12 (v : V F) : V F := ⟨5*v.x - 7*v.z/2,-4*v.x+3*v.z⟩

def Fits (p q : V F → W F) (g : V F → V F) :=
  Sp g ∧ ∀ x y, area (p x) (q y) = 2 * w x (g y)

omit [NeZero (3:F)] in
theorem pairwise : Fits (P (F:=F)) Q H01 ∧ Fits (P (F:=F)) S H02 ∧
                    Fits (Q (F:=F)) S H12 := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> intro x y <;>
    simp only [P,Q,S,M,K,area,w,H01,H02,H12] <;>
    field_simp [NeZero.ne (2:F)] <;> ring

omit [NeZero (3:F)] in
theorem forced {p q : V F → W F} {g h : V F → V F}
    (a : Fits p q g) (b : Fits p q h) : g = h := by
  funext y
  have hx := (a.2 f y).symm.trans (b.2 f y)
  have hz := (a.2 e y).symm.trans (b.2 e y)
  apply V.ext
  · simpa [w,f] using mul_left_cancel₀ (NeZero.ne (2:F)) hx
  · simpa [w,e] using mul_left_cancel₀ (NeZero.ne (2:F)) hz

def Together (p q s : V F → W F) :=
  ∃ g h : V F → V F, Fits p q g ∧ Fits p s h ∧
    ∀ x y, area (q x) (s y) = 2 * w (g x) (h y)

omit [NeZero (3:F)] in
theorem defect (v : V F) :
    (H01 (H12 v)).x - (H02 v).x = 12*v.x - 9*v.z ∧
    (H01 (H12 v)).z = (H02 v).z := by
  simp only [H01,H02,H12]
  exact ⟨by field_simp [NeZero.ne (2:F)]; ring, trivial⟩

theorem obstruction : ¬ Together (P (F:=F)) Q S := by
  rintro ⟨g,h,a,b,c⟩
  obtain ⟨x,y,_⟩ := pairwise (F:=F)
  have first := forced a x
  have second := forced b y
  subst g h
  have bad := c f e
  simp only [area,Q,S,M,K,w,f,e,H01,H02] at bad
  have good : (24 : F) ≠ 0 := by
    rw [show (24 : F) = 3*2*2*2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (NeZero.ne _) (NeZero.ne _))
      (NeZero.ne _)) (NeZero.ne _)
  apply good
  field_simp [NeZero.ne (2:F)] at bad
  linear_combination -bad

end Triangle

/- Witness -/
/- A branch obstruction. Restricted Weyl matrices on a putative p-dimensional
   invariant subspace obey the same commutation equations. Here the p² anchor
   matrices together with one more have p²+1 distinct eigenvalue profiles for
   conjugation. No computational basis, choice of encoding or matrix entries
   are assumed. Branch and Channel supply the reduction from exact recovery. -/
namespace Witness
open Triangle Module
variable {I J K E : Type*} [Field K] [AddCommGroup E] [Module K E]

theorem independent [Fintype I] (op : J → Module.End K E) (v : I → E) (c : J → I → K)
    (nz : ∀ i, v i ≠ 0) (acts : ∀ j i, op j (v i) = c j i • v i)
    (sep : ∀ i k, (∀ j, c j i = c j k) → i = k) : LinearIndependent K v := by
  classical
  have isolate (i : I) (s : Finset I) (hi : i ∉ s) :
      ∃ T : Module.End K E, T (v i) ≠ 0 ∧ ∀ a ∈ s, T (v a) = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨LinearMap.id, nz i, by simp⟩
    | @insert a s _ ih =>
      have diff : ∃ j, c j i ≠ c j a := by
        by_contra! h
        exact hi ((sep i a h).symm ▸ Finset.mem_insert_self a s)
      obtain ⟨j,ne⟩ := diff
      obtain ⟨T,hT,h0⟩ := ih (fun h => hi (Finset.mem_insert_of_mem h))
      let R : Module.End K E := T.comp (op j - c j a • LinearMap.id)
      have rule (k : I) : R (v k) = (c j k - c j a) • T (v k) := by
        simp [R, acts, sub_smul]
      refine ⟨R, ?_, ?_⟩
      · rw [rule]
        exact smul_ne_zero (sub_ne_zero.mpr ne) hT
      · intro k hk
        rw [rule]
        rcases Finset.mem_insert.mp hk with h | h
        · simp [h]
        · simp [h0 k h]
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  obtain ⟨T,n,h⟩ := isolate i (Finset.univ.erase i) (by simp)
  have relation := congrArg T hg
  rw [map_sum, map_zero] at relation
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at relation
  · rw [map_smul] at relation
    exact (smul_eq_zero.mp relation).resolve_right n
  · intro a ha ne
    rw [map_smul, h a (Finset.mem_erase.mpr ⟨ne,ha⟩), smul_zero]

variable {F : Type} [Field F] [NeZero (2:F)] [NeZero (3:F)]
abbrev Axis (F : Type) := Option (F × F)

def operator : Axis F → W F
  | some (x,z) => P ⟨x,z⟩
  | none => Q f

def probe : Axis F → W F
  | some (x,z) => P ⟨x,z⟩
  | none => S e

def value (j i : Axis F) := area (probe j) (operator i)

lemma extra (x z : F) (eq : ∀ j, value j (some (x,z)) = value j none) : False := by
  have u := eq (some (1,0))
  have v := eq (some (0,1))
  have k := eq none
  simp only [value,operator,probe,P,Q,S,K,M,e,f,area,w] at u v k
  have h24 : (24:F) ≠ 0 := by
    rw [show (24:F)=3*2*2*2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (NeZero.ne _) (NeZero.ne _))
      (NeZero.ne _)) (NeZero.ne _)
  apply h24
  linear_combination -k - u - 4*v

theorem distinct (a b : Axis F) (eq : ∀ j, value j a = value j b) : a = b := by
  rcases a with _ | ⟨x,z⟩ <;> rcases b with _ | ⟨y,t⟩
  · rfl
  · exact (extra y t (fun j => (eq j).symm)).elim
  · exact (extra x z eq).elim
  have u := eq (some (1,0))
  have v := eq (some (0,1))
  change area (P e) (P ⟨x,z⟩) = area (P e) (P ⟨y,t⟩) at u
  change area (P f) (P ⟨x,z⟩) = area (P f) (P ⟨y,t⟩) at v
  rw [(individual _ _).1,(individual _ _).1] at u v
  have hz : z = t := by simpa [w,e] using mul_left_cancel₀ (NeZero.ne (2:F)) u
  have hx : x = y := by simpa [w,f] using mul_left_cancel₀ (NeZero.ne (2:F)) v
  rw [hz,hx]

variable [Fintype F] [DecidableEq F]

theorem no_matrices (χ : F → K) (inj : Function.Injective χ)
    (X A B : Axis F → Matrix F F K) (nz : ∀ i, X i ≠ 0) (inverse : ∀ j, A j * B j = 1)
    (commute : ∀ j i, A j * X i = χ (value j i) • (X i * A j)) : False := by
  let op : Axis F → Module.End K (Matrix F F K) := fun j =>
    { toFun := fun m => A j * m * B j
      map_add' := by intro a b; simp [mul_add,add_mul]
      map_smul' := by intro r a; simp }
  have acts (j i) : op j (X i) = χ (value j i) • X i := by
    change A j * X i * B j = _
    rw [commute, smul_mul_assoc, mul_assoc, inverse, mul_one]
  have lin := independent op X (fun j i => χ (value j i)) nz acts
    (by intro i k h; exact distinct i k (fun j => inj (h j)))
  have bad := lin.fintype_card_le_finrank
  simp [Axis,Module.finrank_matrix] at bad

end Witness

/- Branch -/
/- A conditional branch theorem in ordinary finite matrices. Valid for arbitrary
   fields of operator entries, so the Kraus adjoints can be supplied abstractly.
   The hypotheses spell out the three ingredients that need physical input:
   the Weyl relations, the range restriction on the Heisenberg map, and scalar
   products of Kraus branches for a reversible channel. -/
namespace Branch
open Triangle Witness Module
variable {F K I : Type} [Field F] [Field K] [Fintype F] [Fintype I]
  [DecidableEq F] [DecidableEq I]

structure Trial (F K I : Type) [Field K] [Fintype F] [Fintype I] where
  count : ℕ
  L : Fin count → Matrix I F K
  R : Fin count → Matrix F I K

def adj (t : Trial F K I) : Matrix F F K →ₗ[K] Matrix I I K where
  toFun X := ∑ j, t.L j * X * t.R j
  map_add' := by intro X Y; simp [Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' := by intro r X; simp [Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

def generator (Y : W F → Matrix I I K) (S : V F → W F) (a : F × F) :=
  Y (S ⟨a.1,a.2⟩)

structure Pass (Y : W F → Matrix I I K) (V₀ : Matrix I F K)
    (S : V F → W F) (t : Trial F K I) : Prop where
  complete : (∑ j, t.L j * t.R j) = 1
  scalar : ∀ j, ∃ c : K, t.R j * V₀ = c • (1 : Matrix F F K)
  supported : LinearMap.range (adj t) ≤ Submodule.span K (Set.range (generator Y S))

variable {Y : W F → Matrix I I K} {V₀ : Matrix I F K} {S₀ : V F → W F} {t : Trial F K I}

omit [Field F] in
theorem intertwine (h : Pass Y V₀ S₀ t) (X : Matrix F F K) :
    (adj t X) * V₀ = V₀ * X := by
  calc
    _ = (∑ j, t.L j * t.R j) * V₀ * X := by
      change (∑ j, t.L j * X * t.R j) * V₀ = _
      simp only [Matrix.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro j _
      obtain ⟨c,hc⟩ := h.scalar j
      simp [Matrix.mul_assoc,hc,Matrix.mul_smul,Matrix.smul_mul]
    _ = _ := by rw [h.complete,Matrix.one_mul]

omit [Field F] in
theorem split (h : Pass Y V₀ S₀ t) (nz : V₀ ≠ 0) :
    ∃ D : Matrix F I K, D * V₀ = 1 := by
  have some : ∃ j, t.R j * V₀ ≠ 0 := by
    by_contra! allzero
    apply nz
    calc
      V₀ = (∑ j, t.L j * t.R j) * V₀ := by rw [h.complete, Matrix.one_mul]
      _ = 0 := by simp [Matrix.sum_mul, Matrix.mul_assoc, allzero]
  obtain ⟨j,k⟩ := some
  obtain ⟨c,hc⟩ := h.scalar j
  have cn : c ≠ 0 := by
    intro e
    apply k
    rw [hc,e,zero_smul]
  exact ⟨c⁻¹ • t.R j, by rw [Matrix.smul_mul,hc,inv_smul_smul₀ cn]⟩

omit [Field F] in
theorem stable (h : Pass Y V₀ S₀ t) (nz : V₀ ≠ 0) (x : V F) :
    ∃ X : Matrix F F K, Y (S₀ x) * V₀ = V₀ * X := by
  obtain ⟨D,hd⟩ := split h nz
  have inj : Function.Injective (adj t) := by
    intro X Z eq
    have same := congrArg (fun A => D * (A * V₀)) eq
    simpa only [intertwine h, ← Matrix.mul_assoc, hd, Matrix.one_mul] using same
  have eq : LinearMap.range (adj t) = Submodule.span K (Set.range (generator Y S₀)) := by
    apply Submodule.eq_of_le_of_finrank_le h.supported
    rw [LinearMap.finrank_range_of_inj inj]
    have estimate := finrank_range_le_card (R:=K) (generator Y S₀)
    simpa [Set.finrank, Module.finrank_matrix] using estimate
  have belong : Y (S₀ x) ∈ LinearMap.range (adj t) := by
    rw [eq]
    exact Submodule.subset_span ⟨(x.x,x.z),rfl⟩
  obtain ⟨X,hX⟩ := belong
  exact ⟨X, by rw [← hX, intertwine h]⟩

variable [NeZero (2:F)] [NeZero (3:F)]

theorem no_common_branch (χ : F → K) (inj : Function.Injective χ)
    (V₀ : Matrix I F K) (nz : V₀ ≠ 0) (Y : W F → Matrix I I K)
    (inv : ∀ v, ∃ Z : Matrix I I K, Z * Y v = 1)
    (weyl : ∀ v w, Y v * Y w = χ (area v w) • (Y w * Y v))
    (t u v : Trial F K I) (h₀ : Pass Y V₀ P t) (h₁ : Pass Y V₀ Q u)
    (h₂ : Pass Y V₀ S v) : False := by
  obtain ⟨D,hd⟩ := split h₀ nz
  have ops (i : Axis F) : ∃ X : Matrix F F K, Y (operator i) * V₀ = V₀ * X := by
    rcases i with _ | ⟨x,z⟩
    · exact stable h₁ nz f
    · exact stable h₀ nz ⟨x,z⟩
  have probes (i : Axis F) : ∃ A : Matrix F F K, Y (probe i) * V₀ = V₀ * A := by
    rcases i with _ | ⟨x,z⟩
    · exact stable h₂ nz e
    · exact stable h₀ nz ⟨x,z⟩
  choose X hX using ops
  choose A hA using probes
  have nonzero (i : Axis F) : X i ≠ 0 := by
    intro zero
    obtain ⟨Z,hZ⟩ := inv (operator i)
    apply nz
    calc
      V₀ = Z * (Y (operator i) * V₀) := by rw [← Matrix.mul_assoc,hZ,Matrix.one_mul]
      _ = 0 := by rw [hX,zero,Matrix.mul_zero,Matrix.mul_zero]
  have inverse (j : Axis F) : ∃ B : Matrix F F K, A j * B = 1 := by
    obtain ⟨Z,hZ⟩ := inv (probe j)
    refine ⟨D * Z * V₀,mul_eq_one_comm.mpr ?_⟩
    rw [Matrix.mul_assoc, ← hA, ← Matrix.mul_assoc, Matrix.mul_assoc D Z,
      hZ,Matrix.mul_one,hd]
  choose B hB using inverse
  apply no_matrices χ inj X A B nonzero hB
  intro j i
  have both : V₀ * (A j * X i) = V₀ * (χ (value j i) • (X i * A j)) := by
    rw [← Matrix.mul_assoc, ← hA, Matrix.mul_assoc, ← hX, ← Matrix.mul_assoc, weyl,
      Matrix.smul_mul, Matrix.mul_assoc, hA, ← Matrix.mul_assoc, hX, Matrix.mul_assoc,
      Matrix.mul_smul]
    rfl
  have eq := congrArg (fun T => D * T) both
  simpa only [← Matrix.mul_assoc,hd,Matrix.one_mul] using eq

end Branch

/- Channel -/
/- Exact recovery in a Kraus representation. The physical hypotheses are now
   just the range bound (one of the three specified physical planes) and the
   Weyl multiplication rules. No assumption about the encoding's form. -/
namespace Channel
open Triangle Branch
open scoped Matrix
variable {J F I : Type} [Fintype J] [Fintype F] [DecidableEq F]

theorem zero_terms (v : J → ℂ) (h : ∑ j, v j * star (v j) = 0) :
    ∀ j, v j = 0 := by
  have q : (∑ j, Complex.normSq (v j)) = 0 := by
    apply Complex.ofReal_eq_zero.mp
    rw [Complex.ofReal_sum]
    simpa only [← Complex.mul_conj, starRingEnd_apply] using h
  have eq := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ (Finset.univ : Finset J)) => Complex.normSq_nonneg (v j))).mp q
  exact fun i => Complex.normSq_eq_zero.mp (eq i (Finset.mem_univ i))

theorem entry (M : Matrix F F ℂ) (i j a b : F) :
    (M * (Matrix.single a b (1:ℂ) : Matrix F F ℂ) * Mᴴ) i j = M i a * star (M j b) := by
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and]

def Recovers (A : J → Matrix F F ℂ) : Prop :=
  ∀ X : Matrix F F ℂ, (∑ j, A j * X * (A j)ᴴ) = X

theorem scalar [Nonempty F] (A : J → Matrix F F ℂ) (h : Recovers A) :
    ∀ j, ∃ c : ℂ, A j = c • (1 : Matrix F F ℂ) := by
  have entries (i j a b : F) :
      (∑ k, A k i a * star (A k j b)) = if a = i ∧ b = j then 1 else 0 := by
    have e := congrArg (fun T : Matrix F F ℂ => T i j) (h (Matrix.single a b 1))
    simpa only [Matrix.sum_apply,entry,Matrix.single_apply] using e
  have off (i a : F) (ha : i ≠ a) : ∀ j, A j i a = 0 := by
    apply zero_terms (fun k => A k i a)
    simpa [Ne.symm ha] using entries i i a a
  have diag (i a : F) : ∀ j, A j i i = A j a a := by
    have sq : (∑ k, (A k i i - A k a a) * star (A k i i - A k a a)) = 0 := by
      simp only [star_sub,sub_mul,mul_sub,Finset.sum_sub_distrib]
      rw [entries,entries,entries,entries]
      simp
    exact fun j => sub_eq_zero.mp (zero_terms _ sq j)
  obtain ⟨b⟩ := ‹Nonempty F›
  intro j
  refine ⟨A j b b, ?_⟩
  ext i a
  by_cases eq : i = a
  · subst a
    simpa using diag i b j
  · simp [off i a eq j, eq]

variable [Fintype I] [DecidableEq I]

noncomputable def channel {n : ℕ} (R : Fin n → Matrix F I ℂ) : Trial F ℂ I :=
  ⟨n, fun i => (R i)ᴴ, R⟩

structure Works (Y : W F → Matrix I I ℂ) (S₀ : V F → W F)
    (V₀ : J → Matrix I F ℂ) {n : ℕ} (R : Fin n → Matrix F I ℂ) : Prop where
  tp : (∑ j, (R j)ᴴ * R j) = 1
  support : LinearMap.range (adj (channel R)) ≤ Submodule.span ℂ (Set.range (generator Y S₀))
  inverse : Recovers (fun i : J × Fin n => R i.2 * V₀ i.1)

theorem reduce [Nonempty F] {Y : W F → Matrix I I ℂ} {S₀ : V F → W F}
    {V₀ : J → Matrix I F ℂ} {n : ℕ} {R : Fin n → Matrix F I ℂ}
    (w : Works Y S₀ V₀ R) (i : J) : Pass Y (V₀ i) S₀ (channel R) :=
  ⟨w.tp,fun j => scalar _ w.inverse (i,j),w.support⟩

variable [Field F] [NeZero (2:F)] [NeZero (3:F)]

theorem no_common_encoder (χ : F → ℂ) (inj : Function.Injective χ)
    (Y : W F → Matrix I I ℂ) (inv : ∀ v, ∃ Z : Matrix I I ℂ, Z * Y v = 1)
    (weyl : ∀ v w, Y v * Y w = χ (area v w) • (Y w * Y v))
    (V₀ : J → Matrix I F ℂ) (tp : (∑ j, (V₀ j)ᴴ * V₀ j) = 1)
    {a b c : ℕ} (R : Fin a → Matrix F I ℂ) (T : Fin b → Matrix F I ℂ)
    (U : Fin c → Matrix F I ℂ)
    (h₀ : Works Y P V₀ R) (h₁ : Works Y Q V₀ T) (h₂ : Works Y S V₀ U) : False := by
  have exists_nz : ∃ i, V₀ i ≠ 0 := by
    by_contra! hz
    simp [hz] at tp
  obtain ⟨i,nz⟩ := exists_nz
  exact no_common_branch χ inj (V₀ i) nz Y inv weyl _ _ _ (reduce h₀ i) (reduce h₁ i) (reduce h₂ i)

end Channel

/- Factor -/
/- A single bottleneck channel is specified by a factor extraction.
   T_b maps a physical state to a logical state on Kraus branch b.
   All finite Kraus encoders and informed decoders are quantified. -/
noncomputable section
namespace Factor
open scoped Matrix
variable {D I B H L : Type} [Fintype I] [DecidableEq I]
  [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]

structure Port (D I B : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype B] [DecidableEq B] where
  T : B → Matrix D I ℂ
  split : ∀ b c, T b * (T c)ᴴ = if b = c then 1 else 0
  tp : (∑ b, (T b)ᴴ * T b) = 1

def Port.lift (P : Port D I B) : Matrix D D ℂ →ₗ[ℂ] Matrix I I ℂ where
  toFun X := ∑ b, (P.T b)ᴴ * X * P.T b
  map_add' := by intro X Y; simp [Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' := by intro r X; simp [Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

theorem Port.left (P : Port D I B) (b : B) (X : Matrix D D ℂ) :
    P.T b * P.lift X = X * P.T b := by
  change P.T b * (∑ c, (P.T c)ᴴ * X * P.T c) = _
  rw [Matrix.mul_sum,Finset.sum_eq_single b]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,P.split,if_pos rfl,Matrix.one_mul]
  · intro c _ cb
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,P.split,if_neg (Ne.symm cb),
      Matrix.zero_mul,Matrix.zero_mul]
  · simp

theorem Port.right (P : Port D I B) (b : B) (X : Matrix D D ℂ) :
    P.lift X * (P.T b)ᴴ = (P.T b)ᴴ * X := by
  change (∑ c, (P.T c)ᴴ * X * P.T c) * (P.T b)ᴴ = _
  rw [Matrix.sum_mul,Finset.sum_eq_single b]
  · rw [Matrix.mul_assoc,P.split,if_pos rfl,Matrix.mul_one]
  · intro c _ cb
    rw [Matrix.mul_assoc,P.split,if_neg cb,Matrix.mul_zero]
  · simp

theorem Port.star (P : Port D I B) (X : Matrix D D ℂ) :
    (P.lift X)ᴴ = P.lift Xᴴ := by
  change (∑ c, (P.T c)ᴴ * X * P.T c)ᴴ = ∑ c, (P.T c)ᴴ * Xᴴ * P.T c
  simp [Matrix.conjTranspose_sum,Matrix.mul_assoc]

theorem Port.detect (P : Port D I B) {X Y : Matrix I D ℂ}
    (h : ∀ b, P.T b * X = P.T b * Y) : X = Y := by
  calc
    X = (∑ b, (P.T b)ᴴ * P.T b) * X := by rw [P.tp,Matrix.one_mul]
    _ = (∑ b, (P.T b)ᴴ * P.T b) * Y := by
      simp only [Matrix.sum_mul,Matrix.mul_assoc,h]
    _ = Y := by rw [P.tp,Matrix.one_mul]

def TP {A J K : Type} [Fintype A] [Fintype J] [Fintype K] [DecidableEq J]
    (M : A → Matrix K J ℂ) : Prop := ∑ a, (M a)ᴴ * M a = 1

def Perfect (P : H → Port D I B) : Prop :=
  ∃ (m : ℕ) (E : Fin m → Matrix I D ℂ), TP E ∧ ∀ h,
    ∃ (n : ℕ) (R : Fin n → Matrix D D ℂ), TP R ∧
      Channel.Recovers (fun z : Fin m × Fin n × B => R z.2.1 * (P h).T z.2.2 * E z.1)

def Stable (V : Matrix I D ℂ) (A : Matrix I I ℂ) : Prop :=
  ∃ X : Matrix D D ℂ, A * V = V * X

structure Through (P : Port D I B) (V : Matrix I D ℂ) : Prop where
  inverse : ∃ S : Matrix D I ℂ, S * V = 1
  stable : ∀ X, Stable V (P.lift X)
  full : ∀ Y : Matrix D D ℂ, ∃ X, P.lift X * V = V * Y

theorem through_of_scalar {n : ℕ} (P : Port D I B) (V : Matrix I D ℂ) (nz : V ≠ 0)
    (R : Fin n → Matrix D D ℂ) (tp : TP R)
    (sc : ∀ a b, ∃ c : ℂ, R a * P.T b * V = c • (1 : Matrix D D ℂ)) :
    Through P V := by
  have some : ∃ a b, R a * P.T b * V ≠ 0 := by
    by_contra! h
    apply nz
    apply P.detect
    intro b
    rw [Matrix.mul_zero]
    calc
      P.T b * V = (∑ a, (R a)ᴴ * R a) * (P.T b * V) := by rw [show _ = _ from tp,Matrix.one_mul]
      _ = 0 := by
        simp only [Matrix.sum_mul,Matrix.mul_assoc]
        simp [← Matrix.mul_assoc (R _) (P.T b) V,h]
  obtain ⟨a,b,k⟩ := some
  obtain ⟨c,hc⟩ := sc a b
  have cn : c ≠ 0 := by
    rintro rfl
    exact k (by simpa using hc)
  let M := P.T b * V
  let N := c⁻¹ • R a
  have nm : N * M = 1 := by
    unfold M N
    rw [Matrix.smul_mul,← Matrix.mul_assoc,hc,inv_smul_smul₀ cn]
  have mn : M * N = 1 := mul_eq_one_comm.mp nm
  have multiples (d : B) : ∃ r : ℂ, P.T d * V = r • M := by
    obtain ⟨e,he⟩ := sc a d
    refine ⟨c⁻¹*e,?_⟩
    calc
      _ = M * (N * (P.T d * V)) := by rw [← Matrix.mul_assoc,mn,Matrix.one_mul]
      _ = _ := by
        unfold N
        rw [Matrix.smul_mul,← Matrix.mul_assoc (R a),he,Matrix.mul_smul,
            Matrix.mul_smul,Matrix.mul_one,smul_smul]
  have act (X : Matrix D D ℂ) : P.lift X * V = V * (N * X * M) := by
    apply P.detect
    intro d
    obtain ⟨r,hr⟩ := multiples d
    rw [← Matrix.mul_assoc,P.left,Matrix.mul_assoc,hr,← Matrix.mul_assoc (P.T d) V,hr,
        Matrix.mul_smul, Matrix.smul_mul,← Matrix.mul_assoc M,← Matrix.mul_assoc M N,
        mn,Matrix.one_mul]
  exact ⟨⟨N * P.T b,by rw [Matrix.mul_assoc];exact nm⟩,
    fun X => ⟨_,act X⟩, fun Y => ⟨M*Y*N,by
      rw [act,← Matrix.mul_assoc N,← Matrix.mul_assoc N M,nm,Matrix.one_mul,
          Matrix.mul_assoc Y,nm,Matrix.mul_one]⟩⟩

theorem necessary [Nonempty D] {P : H → Port D I B} (ok : Perfect P) :
    ∃ V : Matrix I D ℂ, V ≠ 0 ∧ ∀ h, Through (P h) V := by
  obtain ⟨m,E,tp,work⟩ := ok
  have nz : ∃ j, E j ≠ 0 := by
    by_contra! hz
    simp [TP,hz] at tp
  obtain ⟨j,hj⟩ := nz
  refine ⟨E j,hj,?_⟩
  intro h
  obtain ⟨n,R,r,recov⟩ := work h
  exact through_of_scalar _ _ hj R r (fun a b => Channel.scalar _ recov (j,a,b))

theorem centre (A : Matrix D D ℂ) (h : ∀ X, X * A = A * X) :
    ∃ c : ℂ, A = c • (1 : Matrix D D ℂ) := by
  have t : A ∈ Set.range (Matrix.scalar D) :=
    Matrix.mem_range_scalar_iff_commute_single'.mpr (fun _ _ => h _)
  obtain ⟨c,rfl⟩ := t
  exact ⟨c,by ext i j; by_cases h : i = j <;> simp [h]⟩

end Factor
end

/- Recovery -/
noncomputable section
namespace Factor
open scoped Matrix
variable {D I B H : Type} [Fintype I] [DecidableEq I]
  [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]

-- An intertwiner that is already scalar in norm can be turned into an isometry.
omit [DecidableEq I] [Fintype D] in
theorem normalize [Nonempty D] {V : Matrix I D ℂ}
    (nz : V ≠ 0) {c : ℂ} (h : Vᴴ * V = c • (1 : Matrix D D ℂ)) :
    ∃ r : ℂ, (r • V)ᴴ * (r • V) = 1 := by
  obtain ⟨d⟩ := ‹Nonempty D›
  let s := ∑ i, Complex.normSq (V i d)
  have eq : (s:ℂ) = c := by
    have q := congrArg (fun A : Matrix D D ℂ => A d d) h
    simpa [s,Complex.ofReal_sum,← Complex.mul_conj,Matrix.mul_apply, mul_comm] using q
  have nn : 0 ≤ s := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have cn : c ≠ 0 := by
    intro e
    apply nz
    ext i j
    have z : (∑ k, V k j * star (V k j)) = 0 := by
      have q := congrArg (fun A : Matrix D D ℂ => A j j) h
      simpa [e,Matrix.mul_apply,mul_comm] using q
    exact Channel.zero_terms (fun k => V k j) z i
  refine ⟨(↑(Real.sqrt s):ℂ)⁻¹,?_⟩
  have two : (↑(Real.sqrt s):ℂ) * ↑(Real.sqrt s) = c := by
    rw [← pow_two,← Complex.ofReal_pow,Real.sq_sqrt nn,eq]
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,h,smul_smul,smul_smul]
  simp only [star_inv₀, Complex.star_def,Complex.conj_ofReal,← mul_inv, two,
    inv_mul_cancel₀ cn,one_smul]

theorem intertwiner_norm [Nonempty D] (P : Port D I B) {V : Matrix I D ℂ}
    (nz : V ≠ 0) (inter : ∀ X, P.lift X * V = V * X) : ∃ r : ℂ, (r • V)ᴴ * (r • V) = 1 := by
  have comm (X : Matrix D D ℂ) : X * (Vᴴ * V) = Vᴴ * V * X := by
    have hx : X * Vᴴ = Vᴴ * P.lift X := by
      have hx := congrArg Matrix.conjTranspose (inter Xᴴ).symm
      simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,P.star] using hx
    rw [← Matrix.mul_assoc,hx,Matrix.mul_assoc,inter,Matrix.mul_assoc]
  obtain ⟨_,c⟩ := centre _ comm
  exact normalize nz c

theorem proj_comm {P : Port D I B} {V : Matrix I D ℂ}
    (iso : Vᴴ * V = 1) (s : ∀ X, Stable V (P.lift X)) (X : Matrix D D ℂ) :
    P.lift X * (V * Vᴴ) = (V * Vᴴ) * P.lift X := by
  have left (Y : Matrix D D ℂ) : V * Vᴴ * (P.lift Y * V) = P.lift Y * V := by
    obtain ⟨Z,hz⟩ := s Y
    rw [hz,← Matrix.mul_assoc,Matrix.mul_assoc V Vᴴ, iso,Matrix.mul_one]
  have right : Vᴴ * P.lift X * (V * Vᴴ) = Vᴴ * P.lift X := by
    have hr := congrArg Matrix.conjTranspose (left Xᴴ)
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,P.star] using hr
  calc
    _ = (V * Vᴴ * (P.lift X * V)) * Vᴴ := by rw [left,Matrix.mul_assoc]
    _ = V * (Vᴴ * P.lift X * (V * Vᴴ)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [right,Matrix.mul_assoc]

theorem try_decoder [Nonempty D] (P : Port D I B) (V : Matrix I D ℂ)
    (iso : Vᴴ * V = 1) (s : ∀ X, Stable V (P.lift X)) :
    ∃ U : Matrix D D ℂ, Uᴴ * U = 1 ∧ ∀ b, ∃ c : ℂ, U * P.T b * V = c • (1 : Matrix D D ℂ) := by
  let M := fun b => P.T b * V
  have cross (b d : B) : ∃ c : ℂ, M b * (M d)ᴴ = c • (1 : Matrix D D ℂ) := by
    apply centre
    intro X
    unfold M
    rw [Matrix.conjTranspose_mul]
    calc
      _ = P.T b * ((P.lift X) * (V * Vᴴ)) * (P.T d)ᴴ := by
        rw [← Matrix.mul_assoc (P.T b) (P.lift X),P.left]
        simp only [Matrix.mul_assoc]
      _ = P.T b * ((V * Vᴴ) * P.lift X) * (P.T d)ᴴ := by rw [proj_comm iso s]
      _ = _ := by
        simp only [Matrix.mul_assoc,P.right]
  have nz : ∃ d, M d ≠ 0 := by
    by_contra! all
    have vz : V = 0 := P.detect (fun d => (all d).trans (Matrix.mul_zero _).symm)
    simp [vz] at iso
  obtain ⟨d,nd⟩ := nz
  obtain ⟨c,hc⟩ := cross d d
  have nn : (M d)ᴴ ≠ 0 := by simpa only [Ne,Matrix.conjTranspose_eq_zero] using nd
  obtain ⟨r,hr⟩ := normalize nn (c:=c) (by rw [Matrix.conjTranspose_conjTranspose,hc])
  let U := r • (M d)ᴴ
  have uu : U * Uᴴ = 1 := mul_eq_one_comm.mp hr
  refine ⟨U,hr,?_⟩
  intro b
  obtain ⟨a,ha⟩ := cross b d
  have mult : M b * U = (r*a) • (1 : Matrix D D ℂ) := by
    unfold U
    rw [Matrix.mul_smul,ha,smul_smul]
  refine ⟨r*a,?_⟩
  rw [Matrix.mul_assoc]
  change U * M b = _
  calc
    _ = U * (M b * U) * Uᴴ := by rw [Matrix.mul_assoc,Matrix.mul_assoc,uu,Matrix.mul_one]
    _ = _ := by rw [mult,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,uu]

omit [DecidableEq B] in
theorem scalar_recovers {A : B → Matrix D D ℂ} (tp : TP A)
    (sc : ∀ b, ∃ c : ℂ, A b = c • (1 : Matrix D D ℂ)) : Channel.Recovers A := by
  intro X
  calc
    _ = (∑ b, (A b)ᴴ * A b) * X := by
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro b _
      obtain ⟨c,hc⟩ := sc b
      simp [hc,smul_smul,mul_comm]
    _ = _ := by rw [show _ = _ from tp,Matrix.one_mul]

theorem sufficient [Nonempty D] {P : H → Port D I B} (V : Matrix I D ℂ)
    (iso : Vᴴ * V = 1) (s : ∀ h X, Stable V ((P h).lift X)) : Perfect P := by
  refine ⟨1,fun _ => V,by simp [TP,iso],?_⟩
  intro h
  obtain ⟨U,hu,w⟩ := try_decoder (P h) V iso (s h)
  refine ⟨1,fun _ => U,by simp [TP,hu],scalar_recovers ?_ (fun z => w z.2.2)⟩
  unfold TP
  simp only [Fintype.sum_prod_type,Fintype.sum_unique,Matrix.conjTranspose_mul]
  calc
    _ = Vᴴ * (∑ b, ((P h).T b)ᴴ * (P h).T b) * V := by
      rw [Matrix.mul_sum,Matrix.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro b _
      simp only [Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul]
    _ = _ := by rw [(P h).tp,Matrix.mul_one,iso]

end Factor
end

/- GainRank -/
/- A rank criterion in arbitrary dimension. No Gram factorization, field
   size, nondegenerate pairing, group, or realizability is assumed in the
   first characterization. The second statement identifies the kernel
   when projection is supplied by nondegenerate pairings. -/
namespace GainRank
open Module Submodule

variable {F V W I : Type*} [Field F]
  [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

def col (H : I → I → V →ₗ[F] V) (j : I) : V →ₗ[F] (I → V) :=
  LinearMap.pi (fun i => H i j)

def joint (H : I → I → V →ₗ[F] V) : Submodule F (I → V) :=
  ⨆ i, LinearMap.range (col H i)

def Closes (H : I → I → V →ₗ[F] V) : Prop :=
  ∀ i j k x, H i j (H j k x) = H i k x

theorem rank_iff [Finite I] [Nonempty I] [FiniteDimensional F V]
    (H : I → I → V →ₗ[F] V) (d : ∀ i x, H i i x = x) :
    finrank F (joint H) = finrank F V ↔ Closes H := by
  have inj (j : I) : Function.Injective (col H j) := by
    intro x y h
    have e : H j j x = H j j y := congrFun h j
    simpa [d] using e
  have eq (j : I) := LinearMap.finrank_range_of_inj (inj j)
  have subset (j : I) : LinearMap.range (col H j) ≤ joint H :=
    le_iSup (fun i => LinearMap.range (col H i)) j
  constructor
  · intro h i j k x
    have e : LinearMap.range (col H j) = joint H :=
      eq_of_le_of_finrank_le (subset j) ((h.trans (eq j).symm).le)
    have m : col H k x ∈ joint H := subset k ⟨x,rfl⟩
    rw [← e] at m
    obtain ⟨y,hy⟩ := m
    have atj : H j j y = H j k x := congrFun hy j
    rw [d] at atj
    rw [← atj]
    exact congrFun hy i
  · intro close
    obtain ⟨j⟩ := ‹Nonempty I›
    have e : joint H = LinearMap.range (col H j) := by
      apply le_antisymm _ (subset j)
      apply iSup_le
      intro k x hx
      obtain ⟨y,rfl⟩ := hx
      exact ⟨H j k y, funext fun i => close i j k y⟩
    rw [e,eq]

-- A local certificate. An outside pivot can force agreement on a group.
theorem anchor (H : I → I → V →ₗ[F] V)
    (A : Set I) (o : I)
    (h : ∀ i ∈ A, ∀ j ∈ A, ∀ x, H i o (H o j x) = H i j x)
    (two : ∀ j ∈ A, ∀ x, H o j (H j o x) = x) :
    Closes (fun i j : A => H i.val j.val) := by
  intro i j k x
  change H i j (H j k x) = H i k x
  rw [← h i i.property j j.property, ← h j j.property k k.property,
      two j j.property, h i i.property k k.property]

def carrier (E : I → V →ₗ[F] W) : Submodule F W := ⨆ i, LinearMap.range (E i)

theorem restriction (E : I → V →ₗ[F] W) (R : I → W →ₗ[F] V) :
    (carrier E).map (LinearMap.pi R) = joint (fun i j => (R i).comp (E j)) := by
  unfold carrier joint
  rw [Submodule.map_iSup]
  congr 1
  funext j
  rw [← LinearMap.range_comp]
  rfl

theorem dim_restriction [FiniteDimensional F W]
    (E : I → V →ₗ[F] W) (R : I → W →ₗ[F] V) :
    finrank F (joint (fun i j => (R i).comp (E j))) +
      finrank F (LinearMap.ker ((LinearMap.pi R).domRestrict (carrier E))) =
        finrank F (carrier E) := by
  rw [← restriction, ← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_add_finrank_ker _

theorem ker_iff (E : I → V →ₗ[F] W) (R : I → W →ₗ[F] V)
    (J : V → V → F) (ω : W →ₗ[F] W →ₗ[F] F)
    (nd : ∀ y, (∀ v, J v y = 0) ↔ y = 0)
    (pair : ∀ i x w, ω (E i x) w = J x (R i w))
    (w : carrier E) :
    w ∈ LinearMap.ker ((LinearMap.pi R).domRestrict (carrier E)) ↔
      ∀ u ∈ carrier E, ω u w.val = 0 := by
  constructor
  · intro h
    change LinearMap.pi R w.val = 0 at h
    let K := LinearMap.ker (ω.flip w.val)
    have sub : carrier E ≤ K := by
      apply iSup_le
      intro j v hv
      obtain ⟨x,rfl⟩ := hv
      change ω (E j x) w.val = 0
      rw [pair]
      exact (nd _).mpr (congrFun h j) x
    exact fun u hu => sub hu
  · intro h
    apply LinearMap.mem_ker.mpr
    funext j
    change R j w.val = 0
    apply (nd _).mp
    intro x
    rw [← pair]
    exact h _ ((le_iSup (fun i => LinearMap.range (E i)) j : _ ≤ carrier E) ⟨x,rfl⟩)

end GainRank

/- Relative -/
/- Common Kraus recovery, reduced to consistency of transition maps. 
   We need no assumption that the labels are linearly independent. -/
noncomputable section
namespace Factor
open scoped Matrix
open Module

theorem simultaneous {M A : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [Fintype A] (g : A → Module.End ℂ M) (comm : ∀ i j x, g i (g j x) = g j (g i x))
    (S : Submodule ℂ M) (nz : ∃ x ∈ S, x ≠ 0) (stable : ∀ i x, x ∈ S → g i x ∈ S) :
    ∃ x ∈ S, x ≠ 0 ∧ ∀ i, ∃ c : ℂ, g i x = c • x := by
  classical
  suffices aux : ∀ F : Finset A, ∃ x ∈ S, x ≠ 0 ∧ ∀ i ∈ F, ∃ c : ℂ, g i x = c • x by
    obtain ⟨x,hx,n,e⟩ := aux Finset.univ
    exact ⟨x,hx,n,fun i => e i (Finset.mem_univ _)⟩
  intro F
  induction F using Finset.induction_on generalizing S with
  | empty =>
    obtain ⟨x,hx,n⟩ := nz
    exact ⟨x,hx,n,by simp⟩
  | @insert a F _ ih =>
    obtain ⟨x,hx,n⟩ := nz
    have : Nontrivial S := ⟨⟨⟨x,hx⟩,0,fun e => n (congrArg Subtype.val e)⟩⟩
    let f : Module.End ℂ S := (g a).restrict (stable a)
    obtain ⟨r,hr⟩ := f.exists_eigenvalue
    obtain ⟨y,hy,ny⟩ := hr.exists_hasEigenvector
    let K := S ⊓ Module.End.eigenspace (g a) r
    have ky : y.val ∈ K :=
      ⟨y.property,Module.End.mem_eigenspace_iff.mpr
        (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hy))⟩
    have fixed (i : A) (z : M) (hz : z ∈ K) : g i z ∈ K := by
      refine ⟨stable i z hz.1,Module.End.mem_eigenspace_iff.mpr ?_⟩
      rw [comm,Module.End.mem_eigenspace_iff.mp hz.2,map_smul]
    obtain ⟨z,hz,zn,ze⟩ := ih K ⟨y.val,ky,fun e => ny (Subtype.ext e)⟩ fixed
    refine ⟨z,hz.1,zn,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with (rfl|h)
    · exact ⟨r,Module.End.mem_eigenspace_iff.mp hz.2⟩
    · exact ze i h

variable {D I B H L : Type} [Fintype I] [DecidableEq I]
  [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]

def atCode (V : Matrix I D ℂ) : Submodule ℂ (Matrix I I ℂ) where
  carrier := {A | Stable V A}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro A C ⟨X,hx⟩ ⟨Y,hy⟩
    exact ⟨X+Y,by rw [Matrix.add_mul,hx,hy,Matrix.mul_add]⟩
  smul_mem' := by
    rintro r A ⟨X,hx⟩
    exact ⟨r • X,by rw [Matrix.smul_mul,hx,Matrix.mul_smul]⟩

def intertwiners (P : Port D I B) : Submodule ℂ (Matrix I D ℂ) where
  carrier := {V | ∀ X, P.lift X * V = V * X}
  zero_mem' := by intro X; simp
  add_mem' := by
    intro V W hv hw X
    rw [Matrix.mul_add,hv X,hw X,Matrix.add_mul]
  smul_mem' := by
    intro r V hv X
    rw [Matrix.mul_smul,hv X,Matrix.smul_mul]

def comms (C : Matrix I I ℂ) : Submodule ℂ (Matrix I I ℂ) where
  carrier := {A | A * C = C * A}
  zero_mem' := by simp
  add_mem' := by
    intro A B ha hb
    change A*C=C*A at ha
    change B*C=C*B at hb
    change (A+B)*C=C*(A+B)
    rw [Matrix.add_mul,Matrix.mul_add,ha,hb]
  smul_mem' := by
    intro r A ha
    change A*C=C*A at ha
    change (r • A)*C=C*(r • A)
    rw [Matrix.smul_mul,Matrix.mul_smul,ha]

theorem rel_comm {A B C : Matrix I I ℂ} {c : ℂ} (nz : c ≠ 0) (unit : Bᴴ * B = 1)
    (ab : A * B = c • (B * A)) (ac : A * C = c • (C * A)) :
    A * (Bᴴ * C) = (Bᴴ * C) * A := by
  have rev := mul_eq_one_comm.mp unit
  have q : c • (A * Bᴴ) = Bᴴ * A := by
    have t := congrArg (fun Y => Bᴴ * Y * Bᴴ) ab
    simpa only [Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc,unit,Matrix.one_mul,
      Matrix.mul_assoc (Bᴴ * A) B Bᴴ,rev,Matrix.mul_one] using t.symm
  apply smul_right_injective (Matrix I I ℂ) nz
  dsimp only
  rw [← Matrix.mul_assoc,← Matrix.smul_mul,q,Matrix.mul_assoc,ac,Matrix.mul_smul,
      Matrix.mul_assoc]

theorem central_code {P : Port D I B} {V : Matrix I D ℂ}
    (h : Through P V) {C : Matrix I I ℂ} (stable : Stable V C)
    (comm : ∀ X, P.lift X * C = C * P.lift X) : ∃ c : ℂ, C * V = c • V := by
  obtain ⟨Z,hz⟩ := stable
  obtain ⟨S,hs⟩ := h.inverse
  have all (Y : Matrix D D ℂ) : Y * Z = Z * Y := by
    obtain ⟨X,hx⟩ := h.full Y
    have e : V * (Y*Z) = V * (Z*Y) := by
      rw [← Matrix.mul_assoc,← hx,Matrix.mul_assoc,← hz,← Matrix.mul_assoc,comm,
        Matrix.mul_assoc,hx,← Matrix.mul_assoc,hz,Matrix.mul_assoc]
    have a := congrArg (fun W => S * W) e
    simpa only [← Matrix.mul_assoc,hs,Matrix.one_mul] using a
  obtain ⟨c,hc⟩ := centre Z all
  exact ⟨c,by rw [hz,hc,Matrix.mul_smul,Matrix.mul_one]⟩

/-- Logical labels L, phases f and transitions g need no choice of a basis in Lean. -/
structure Law (P : H → Port D I B) (Y : H → L → Matrix I I ℂ)
    (g : H → H → L → L) (f : L → L → ℂ) : Prop where
  diagonal : ∀ i x, g i i x = x
  unit : ∀ i x, (Y i x)ᴴ * Y i x = 1
  nz : ∀ x y, f x y ≠ 0
  sep : ∀ x y, (∀ z, f z x = f z y) → x = y
  phase : ∀ i j x y, Y i x * Y j y = f x (g i j y) • (Y j y * Y i x)
  algebra : ∀ i, LinearMap.range (P i).lift = Submodule.span ℂ (Set.range (Y i))

variable {P : H → Port D I B} {Y : H → L → Matrix I I ℂ}
  {g : H → H → L → L} {f : L → L → ℂ}

def relative (Y : H → L → Matrix I I ℂ) (g : H → H → L → L) (i j : H) (x : L) :=
  (Y i (g i j x))ᴴ * Y j x

theorem Law.member (w : Law P Y g f) (i : H) (x : L) :
    ∃ X, (P i).lift X = Y i x := by
  apply LinearMap.mem_range.mp
  rw [w.algebra]
  exact Submodule.subset_span ⟨x,rfl⟩

theorem Law.comm (w : Law P Y g f) (i j k : H) (x : L) (e : g k i (g i j x) = g k j x)
    (X : Matrix D D ℂ) : (P k).lift X * relative Y g i j x = relative Y g i j x * (P k).lift X := by
  let C := relative Y g i j x
  have le : LinearMap.range (P k).lift ≤ comms C := by
    rw [w.algebra]
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact rel_comm (w.nz z (g k j x)) (w.unit i _) (by rw [w.phase,e]) (w.phase k j z x)
  exact le ⟨X,rfl⟩

theorem Law.ratio (w : Law P Y g f) {V : Matrix I D ℂ} (t : ∀ i, Through (P i) V)
    (i j : H) (x : L) : ∃ c : ℂ, Y j x * V = c • (Y i (g i j x) * V) := by
  obtain ⟨W,hw⟩ := w.member i (g i j x)
  obtain ⟨Z,hz⟩ := w.member j x
  have stable : Stable V (relative Y g i j x) := by
    obtain ⟨A,ha⟩ := (t i).stable Wᴴ
    obtain ⟨B,hb⟩ := (t j).stable Z
    refine ⟨A*B,?_⟩
    unfold relative
    rw [← hw,← hz, (P i).star,Matrix.mul_assoc,hb,← Matrix.mul_assoc,ha,Matrix.mul_assoc]
  obtain ⟨c,hc⟩ := central_code (t i) stable (w.comm i j i x (w.diagonal i _))
  have r := congrArg (fun T => Y i (g i j x) * T) hc
  refine ⟨c,?_⟩
  unfold relative at r
  rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,mul_eq_one_comm.mp (w.unit _ _),
    Matrix.one_mul,Matrix.mul_smul] at r

end Factor
end

/- ExactRate -/
/- Necessity, sufficiency and the rank interpretation in one statement. -/
noncomputable section
namespace Factor
open scoped Matrix
open Module
variable {D I B H L : Type} [Fintype I] [DecidableEq I]
  [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
  {P : H → Port D I B} {Y : H → L → Matrix I I ℂ}
  {g : H → H → L → L} {f : L → L → ℂ}

theorem Law.closes_of_branch (w : Law P Y g f) {V : Matrix I D ℂ}
    (nz : V ≠ 0) (t : ∀ i, Through (P i) V) :
    ∀ i j k x, g i j (g j k x) = g i k x := by
  intro i j k x
  obtain ⟨c,hc⟩ := w.ratio t j k x
  apply w.sep
  intro z
  let A := Y i z
  let C := Y k x
  let B₀ := Y j (g j k x)
  have n : C * A * V ≠ 0 := by
    intro h
    apply nz
    calc
      _ = Aᴴ * (Cᴴ * (C * A * V)) := by
        rw [← Matrix.mul_assoc Cᴴ,← Matrix.mul_assoc Cᴴ, show Cᴴ * C = 1 from w.unit _ _,
          Matrix.one_mul,← Matrix.mul_assoc, show Aᴴ * A = 1 from w.unit _ _,Matrix.one_mul]
      _ = _ := by rw [h,Matrix.mul_zero,Matrix.mul_zero]
  have same : C * A * V = c • (B₀ * A * V) := by
    obtain ⟨X,hx⟩ := w.member i z
    obtain ⟨T,ht⟩ := (t i).stable X
    rw [hx] at ht
    unfold A B₀ C
    rw [Matrix.mul_assoc,ht,← Matrix.mul_assoc,hc,Matrix.smul_mul,Matrix.mul_assoc,
        ← ht,Matrix.mul_assoc]
  have alt : A * C * V = f z (g i j (g j k x)) • (C * A * V) := by
    rw [same,Matrix.mul_assoc]
    unfold A B₀ C
    rw [hc,Matrix.mul_smul,← Matrix.mul_assoc,w.phase,Matrix.smul_mul,smul_comm]
  apply smul_left_injective ℂ n
  dsimp only
  rw [← alt]
  unfold A C
  rw [w.phase,Matrix.smul_mul]

theorem Law.closes [Nonempty D] (w : Law P Y g f) (ok : Perfect P) :
    ∀ i j k x, g i j (g j k x) = g i k x := by
  obtain ⟨V,nz,t⟩ := necessary ok
  exact w.closes_of_branch nz t

theorem Law.central [Fintype H] [Fintype L] [Nonempty D] [Nonempty B]
    (w : Law P Y g f) (e : ∀ i j k x, g i j (g j k x) = g i k x) (a : H) :
    ∃ V : Matrix I D ℂ, V ∈ intertwiners (P a) ∧ V ≠ 0 ∧
      ∀ i x, ∃ c : ℂ, relative Y g a i x * V = c • V := by
  let C : H × L → Matrix I I ℂ := fun q => relative Y g a q.1 q.2
  let T : H × L → Module.End ℂ (Matrix I D ℂ) := fun q =>
    { toFun := fun V => C q * V
      map_add' := fun _ _ => Matrix.mul_add _ _ _
      map_smul' := fun _ _ => Matrix.mul_smul _ _ _ }
  have comm (i q) (X : Matrix D D ℂ) : (P i).lift X * C q = C q * (P i).lift X :=
    w.comm a q.1 i q.2 (e _ _ _ _) X
  have all (r q) (V : Matrix I D ℂ) : T r (T q V) = T q (T r V) := by
    obtain ⟨W,hw⟩ := w.member a (g a r.1 r.2)
    obtain ⟨Z,hz⟩ := w.member r.1 r.2
    have split : C r = (P a).lift Wᴴ * (P r.1).lift Z := by
      rw [hz,← (P a).star,hw];rfl
    change C r * (C q * V) = C q * (C r * V)
    rw [split,← Matrix.mul_assoc,Matrix.mul_assoc ((P a).lift Wᴴ) ((P r.1).lift Z),
      comm,← Matrix.mul_assoc ((P a).lift Wᴴ),comm]
    simp only [Matrix.mul_assoc]
  have stable (q) (V : Matrix I D ℂ) (hv : V ∈ intertwiners (P a)) :
      T q V ∈ intertwiners (P a) := by
    intro X
    change (P a).lift X * (C q * V) = C q * V * X
    rw [← Matrix.mul_assoc,comm,Matrix.mul_assoc,hv X,Matrix.mul_assoc]
  have start : ∃ V ∈ intertwiners (P a), V ≠ 0 := by
    obtain ⟨b⟩ := ‹Nonempty B›
    refine ⟨((P a).T b)ᴴ,fun X => (P a).right b X,?_⟩
    intro h
    have hb := (P a).split b b
    simp [h] at hb
  obtain ⟨V,hv,nz,t⟩ := simultaneous T all _ start stable
  exact ⟨V,hv,nz,fun i x => t (i,x)⟩

theorem Law.encode [Fintype H] [Fintype L] [Nonempty H] [Nonempty D] [Nonempty B]
    (w : Law P Y g f) (e : ∀ i j k x, g i j (g j k x) = g i k x) :
    ∃ V : Matrix I D ℂ, Vᴴ * V = 1 ∧ ∀ h X, Stable V ((P h).lift X) := by
  obtain ⟨a⟩ := ‹Nonempty H›
  obtain ⟨V,hv,nz,rel⟩ := w.central e a
  obtain ⟨r,hr⟩ := intertwiner_norm (P a) nz hv
  refine ⟨r • V,hr,?_⟩
  intro h X
  have le : LinearMap.range (P h).lift ≤ atCode (r • V) := by
    rw [w.algebra]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    obtain ⟨A,ha⟩ := w.member a (g a h x)
    obtain ⟨c,hc⟩ := rel h x
    have q := congrArg (fun T => Y a (g a h x) * T) hc
    unfold relative at q
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,mul_eq_one_comm.mp (w.unit _ _),
      Matrix.one_mul,Matrix.mul_smul,← ha,hv A] at q
    exact ⟨c • A, by rw [Matrix.mul_smul,q,Matrix.smul_mul,Matrix.mul_smul]⟩
  exact le ⟨X,rfl⟩

theorem Law.exact [Fintype H] [Fintype L] [Nonempty H] [Nonempty D] [Nonempty B]
    (w : Law P Y g f) :
    Perfect P ↔ ∀ i j k x, g i j (g j k x) = g i k x := by
  refine ⟨w.closes,fun e => ?_⟩
  obtain ⟨V,iso,s⟩ := w.encode e
  exact sufficient V iso s

theorem full_rate_iff [Fintype H] [Fintype L] [Nonempty H] [Nonempty D] [Nonempty B]
    {K : Type} [Field K] [AddCommGroup L] [Module K L] [FiniteDimensional K L]
    (R : H → H → L →ₗ[K] L) (w : Law P Y (fun i j x => R i j x) f) :
    Perfect P ↔ finrank K (GainRank.joint R) = finrank K L := by
  exact w.exact.trans (GainRank.rank_iff R w.diagonal).symm

end Factor
end

/- Raw -/
/- Replace the factor-extraction assumption on the channel by two direct
   observable conditions. No decoder has been chosen in the necessity proof. -/
noncomputable section
namespace Factor
open scoped Matrix
open Module
variable {D I O B C J K H : Type}
  [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype J] [Fintype K]

def adj (A : J → Matrix O I ℂ) : Matrix O O ℂ →ₗ[ℂ] Matrix I I ℂ where
  toFun X := ∑ b, (A b)ᴴ * X * A b
  map_add' := by intro X Y; simp [Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' := by intro r X; simp [Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

def seq (A : J → Matrix O I ℂ) (R : K → Matrix D O ℂ) (z : K × J) :=
  R z.1 * A z.2

omit [Fintype I] [DecidableEq I] [DecidableEq O] [DecidableEq D] in
theorem compose (A : J → Matrix O I ℂ) (R : K → Matrix D O ℂ) (X : Matrix D D ℂ) :
    adj (seq A R) X = adj A (adj R X) := by
  change (∑ c, (seq A R c)ᴴ * X * seq A R c) =
    ∑ b, (A b)ᴴ * (∑ a, (R a)ᴴ * X * R a) * A b
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [seq,Matrix.conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]

theorem tp_one (A : J → Matrix O I ℂ) : adj A 1 = 1 ↔ TP A := by
  change (∑ b, (A b)ᴴ * 1 * A b) = 1 ↔ _
  simp [TP]

omit [DecidableEq D] in
theorem chain {A : J → Matrix O I ℂ} {R : K → Matrix D O ℂ}
    (a : TP A) (r : TP R) : TP (seq A R) := by
  classical
  rw [← tp_one,compose,(tp_one R).mpr r,(tp_one A).mpr a]

theorem adj_id [Nonempty D] {A : J → Matrix D D ℂ} :
    (∀ X, adj A X = X) ↔ Channel.Recovers A := by
  let W := fun j => (A j)ᴴ
  constructor
  · intro t
    have q : Channel.Recovers W := by
      intro X
      simpa only [W, Matrix.conjTranspose_conjTranspose] using
        (show (∑ j, (A j)ᴴ * X * A j) = X from t X)
    apply scalar_recovers ((tp_one A).mp (t 1))
    intro j
    obtain ⟨c,hc⟩ := Channel.scalar W q j
    have h := congrArg Matrix.conjTranspose hc
    exact ⟨star c,by simpa [W] using h⟩
  · intro t X
    have tp : TP W := by
      simpa [TP,W] using t 1
    have q : ∀ j, ∃ c : ℂ, W j = c • (1 : Matrix D D ℂ) := by
      intro j
      obtain ⟨c,hc⟩ := Channel.scalar A t j
      exact ⟨star c,by simp [W,hc]⟩
    change (∑ j, (A j)ᴴ * X * A j) = X
    simpa only [W,Matrix.conjTranspose_conjTranspose] using scalar_recovers tp q X

def Supported (A : J → Matrix O I ℂ) (P : Port D I B) :=
  LinearMap.range (adj A) ≤ LinearMap.range P.lift

def Delivered (A : J → Matrix O I ℂ) (P : Port D I B) (Q : Port D O C) :=
  ∀ X, adj A (Q.lift X) = P.lift X

def RawPerfect (A : H → J → Matrix O I ℂ) : Prop :=
  ∃ (m : ℕ) (E : Fin m → Matrix I D ℂ), TP E ∧ ∀ h,
    ∃ (n : ℕ) (R : Fin n → Matrix D O ℂ), TP R ∧
      Channel.Recovers (seq E (seq (A h) R))

theorem through_of_range (P : Port D I B) (V : Matrix I D ℂ) (nz : V ≠ 0)
    (R : J → Matrix D I ℂ) (tp : TP R)
    (sc : ∀ a, ∃ c : ℂ, R a * V = c • (1 : Matrix D D ℂ))
    (bound : Supported R P) : Through P V := by
  have inter (X : Matrix D D ℂ) : adj R X * V = V * X := by
    calc
      _ = (∑ j, (R j)ᴴ * R j) * V * X := by
        change (∑ j, (R j)ᴴ * X * R j) * V = _
        simp only [Matrix.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro j _
        obtain ⟨c,hc⟩ := sc j
        simp [Matrix.mul_assoc,hc,Matrix.mul_smul,Matrix.smul_mul]
      _ = _ := by rw [show _ = _ from tp, Matrix.one_mul]
  have some : ∃ j, R j * V ≠ 0 := by
    by_contra! h
    apply nz
    calc
      V = (∑ j, (R j)ᴴ * R j) * V := by rw [show _ = _ from tp, Matrix.one_mul]
      _ = 0 := by simp [Matrix.sum_mul,Matrix.mul_assoc,h]
  obtain ⟨j,hj⟩ := some
  obtain ⟨c,hc⟩ := sc j
  have cn : c ≠ 0 := by
    intro e
    exact hj (by rw [hc,e,zero_smul])
  let S := c⁻¹ • R j
  have hs : S * V = 1 := by unfold S; rw [Matrix.smul_mul,hc,inv_smul_smul₀ cn]
  have inj : Function.Injective (adj R) := by
    intro X Z eq
    have s := congrArg (fun T => S * (T * V)) eq
    simpa only [inter, ← Matrix.mul_assoc, hs, Matrix.one_mul] using s
  have eq : LinearMap.range (adj R) = LinearMap.range P.lift := by
    apply Submodule.eq_of_le_of_finrank_le bound
    rw [LinearMap.finrank_range_of_inj inj]
    exact LinearMap.finrank_range_le _
  refine ⟨⟨S,hs⟩,?_,?_⟩
  · intro X
    have hx : P.lift X ∈ LinearMap.range (adj R) := by rw [eq]; exact ⟨X,rfl⟩
    obtain ⟨Y,hy⟩ := hx
    exact ⟨Y,by rw [← hy,inter]⟩
  · intro Y
    obtain ⟨X,hx⟩ := bound (show adj R Y ∈ LinearMap.range (adj R) from ⟨Y,rfl⟩)
    exact ⟨X,by rw [hx,inter]⟩

theorem raw_necessary [Nonempty D] {A : H → J → Matrix O I ℂ} (P : H → Port D I B)
    (tp : ∀ h, TP (A h)) (b : ∀ h, Supported (A h) (P h))
    (ok : RawPerfect (D:=D) A) : ∃ V : Matrix I D ℂ, V ≠ 0 ∧ ∀ h, Through (P h) V := by
  obtain ⟨m,E,et,work⟩ := ok
  have nz : ∃ j, E j ≠ 0 := by
    by_contra! hz
    simp [TP,hz] at et
  obtain ⟨j,hj⟩ := nz
  refine ⟨E j,hj,?_⟩
  intro h
  obtain ⟨n,R,r,recov⟩ := work h
  apply through_of_range _ _ hj (seq (A h) R) (chain (tp h) r)
    (fun a => Channel.scalar _ recov (a,j))
  rintro _ ⟨X,rfl⟩
  rw [compose]
  exact b h ⟨adj R X,rfl⟩



def pack (R : K → Matrix D O ℂ) : Fin (Fintype.card K) → Matrix D O ℂ :=
  R ∘ (Fintype.equivFin K).symm

omit [Fintype O] [DecidableEq O] [DecidableEq D] in
theorem adj_pack (R : K → Matrix D O ℂ) (X : Matrix D D ℂ) : adj (pack R) X = adj R X :=
  Equiv.sum_comp (Fintype.equivFin K).symm (fun k => (R k)ᴴ * X * R k)

theorem raw_sufficient [Nonempty D] {A : H → J → Matrix O I ℂ} (P : H → Port D I B)
    (Q : H → Port D O C) (d : ∀ h, Delivered (A h) (P h) (Q h))
    (ok : Perfect P) : RawPerfect (D:=D) A := by
  obtain ⟨m,E,et,work⟩ := ok
  refine ⟨m,E,et,?_⟩
  intro h
  obtain ⟨n,R,r,recov⟩ := work h
  let W := seq (Q h).T R
  refine ⟨_,pack W,?_,?_⟩
  · rw [← tp_one,adj_pack,tp_one]
    exact chain (show TP (Q h).T from (Q h).tp) r
  · have h0 : Channel.Recovers (seq E (seq (P h).T R)) := by
      intro X
      let L := fun z : Fin m × Fin n × B => R z.2.1 * (P h).T z.2.2 * E z.1
      exact (Equiv.sum_comp (Equiv.prodComm (Fin n × B) (Fin m))
        (fun z => L z * X * (L z)ᴴ)).trans (recov X)
    apply adj_id.mp
    intro X
    have t := adj_id.mpr h0 X
    rw [compose,compose] at t
    rw [compose,compose,adj_pack,show W = seq (Q h).T R by rfl, compose]
    change adj E (adj (A h) ((Q h).lift (adj R X))) = _
    rw [d h]
    exact t

theorem raw_iff [Nonempty D] [Nonempty B] [Nonempty H] [Fintype H]
    {L : Type} [Fintype L] {A : H → J → Matrix O I ℂ} (P : H → Port D I B)
    (Q : H → Port D O C) (tp : ∀ h, TP (A h))
    (b : ∀ h, Supported (A h) (P h)) (d : ∀ h, Delivered (A h) (P h) (Q h))
    {Y : H → L → Matrix I I ℂ} {g : H → H → L → L} {f : L → L → ℂ}
    (w : Law P Y g f) :
    RawPerfect (D:=D) A ↔ ∀ i j k x, g i j (g j k x) = g i k x := by
  constructor
  · intro ok
    obtain ⟨V,nz,t⟩ := raw_necessary P tp b ok
    exact w.closes_of_branch nz t
  · exact fun e => raw_sufficient P Q d (w.exact.mpr e)

end Factor
end

/- Physical -/
noncomputable section
namespace QW01
open scoped Matrix
variable {p : ℕ} [Fact p.Prime]

/-- Kraus family after tracing out the discarded sites with a maximally mixed exterior. -/
def physical (U : Gates p) : Three p × Three p → Matrix (Three p) (Three p) ℂ :=
  fun j => (↑(Real.sqrt ((p : ℝ)^3)) : ℂ)⁻¹ • block U j.1 j.2

omit [Fact p.Prime] in
private theorem amplitude_sq (p : ℕ) :
    ((Real.sqrt ((p : ℝ)^3) : ℂ)⁻¹) * ((Real.sqrt ((p : ℝ)^3) : ℂ)⁻¹) =
      ((p : ℂ)^3)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
    Complex.ofReal_pow, Complex.ofReal_natCast]

theorem physical_adj (U : Gates p) (X : Matrix (Three p) (Three p) ℂ) :
    Factor.adj (physical U) X = pull U X := by
  change (∑ j, (physical U j)ᴴ * X * physical U j) = _
  rw [Fintype.sum_prod_type]
  simp only [pull, physical, Matrix.conjTranspose_smul, star_inv₀, Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, amplitude_sq,
    Finset.smul_sum]

private def actionK {I O J : Type} [Fintype I] [Fintype J]
    (A : J → Matrix O I ℂ) (X : Matrix I I ℂ) : Matrix O O ℂ :=
  ∑ j, A j * X * (A j)ᴴ

private theorem actionK_seq {I O D J K : Type} [Fintype I] [Fintype O] [Fintype J] [Fintype K]
    (A : J → Matrix O I ℂ) (R : K → Matrix D O ℂ) (X : Matrix I I ℂ) :
    actionK (Factor.seq A R) X = actionK R (actionK A X) := by
  unfold actionK
  rw [Fintype.sum_prod_type]
  simp only [Factor.seq, Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

private theorem actionK_physical (U : Gates p) (X : Matrix (Three p) (Three p) ℂ) :
    actionK (physical U) X = transmit U X := by
  unfold actionK
  rw [Fintype.sum_prod_type]
  simp only [transmit, physical, Matrix.conjTranspose_smul, star_inv₀, Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, amplitude_sq,
    Finset.smul_sum]

theorem physical_recovers {m : ℕ} (E : Encoder p m) (U : Gates p) :
    recovers E U ↔ ∃ (n : ℕ) (R : Decoder p n), Factor.TP R ∧
      Channel.Recovers (Factor.seq E (Factor.seq (physical U) R)) := by
  unfold recovers
  refine exists_congr (fun n => exists_congr (fun R => and_congr_right (fun _ => ?_)))
  change (∀ X, actionK R (transmit U (actionK E X)) = X) ↔
    ∀ X, actionK (Factor.seq E (Factor.seq (physical U) R)) X = X
  simp only [actionK_seq, actionK_physical]

end QW01
end

/- Roots -/
namespace QW01

variable {p : ℕ}

theorem root_zero : root (0 : Site p) = 1 := by
  simp [root]

variable [Fact p.Prime]

theorem root_add (a b : Site p) : root (a+b) = root a * root b := by
  unfold root
  rw [← Complex.exp_add, ← add_div, ← mul_add, ← Nat.cast_add]
  rcases lt_or_ge (a.val + b.val) p with h | h
  · rw [ZMod.val_add_of_lt h]
  · have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    rw [ZMod.val_add_val_of_le h, Nat.cast_add, mul_add, add_div,
        mul_div_cancel_right₀ _ hp, Complex.exp_periodic]

omit [Fact p.Prime] in
theorem root_unit (a : Site p) : star (root a) * root a = 1 := by
  unfold root
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_I, Complex.conj_ofReal,
    mul_neg, neg_mul, neg_div, neg_add_cancel, Complex.exp_zero]

theorem root_star (a : Site p) : star (root a) = root (-a) := by
  apply mul_right_cancel₀ (show root a ≠ 0 from Complex.exp_ne_zero _)
  rw [root_unit, ← root_add, neg_add_cancel, root_zero]

theorem root_ne (a : Site p) (ha : a ≠ 0) : root a ≠ 1 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hπ : (0 : ℝ) < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have hv : (0 : ℝ) < a.val := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero a).mp ha))
  let x : ℝ := 2 * Real.pi * a.val / p
  have h₀ : 0 < x := div_pos (mul_pos hπ hv) hp
  have h₁ : x < 2 * Real.pi :=
    (div_lt_iff₀ hp).mpr (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (ZMod.val_lt a)) hπ)
  have eq : root a = Complex.exp ((x : ℂ) * Complex.I) := by
    unfold root x
    push_cast
    congr 1
    ring
  intro h
  rw [eq] at h
  have hc := congrArg Complex.re h
  rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hc
  exact h₀.ne' ((Real.cos_eq_one_iff_of_lt_of_lt ((neg_neg_of_pos hπ).trans h₀) h₁).mp hc)

end QW01

/- Words -/
noncomputable section
namespace QW01
open scoped Matrix
variable {p : ℕ} [Fact p.Prime]

def om (v w : Word p) : Site p := v.1*w.2 - v.2*w.1

def om2 (v w : Word p × Word p) : Site p := om v.1 w.1 + om v.2 w.2

def om3 (v w : Labels p) : Site p := om v.1 w.1 + om v.2.1 w.2.1 + om v.2.2 w.2.2

theorem two_ne_word (hp : 5 ≤ p) : (2 : Site p) ≠ 0 := by
  intro h
  have v : (2 : Site p).val = 2 := ZMod.val_ofNat_of_lt (show 2 < p by omega)
  rw [h, ZMod.val_zero] at v
  contradiction

theorem entry_zero (a b : Site p) : entry 0 a b = if a = b then 1 else 0 := by
  simp [entry, root_zero]

theorem entry_mul (hp : 5 ≤ p) (v w : Word p) (a b : Site p) :
    (∑ t, entry v a t * entry w t b) = root (-om v w / 2) * entry (v+w) a b := by
  rw [Finset.sum_eq_single_of_mem (b + w.1) (Finset.mem_univ _) _]
  · simp only [entry, Prod.fst_add, Prod.snd_add, if_true, add_assoc b w.1 v.1,
      add_comm w.1 v.1]
    by_cases h : a = b + (v.1+w.1)
    · rw [if_pos h, if_pos h, ← root_add, ← root_add]
      congr 1
      unfold om
      have hn := two_ne_word hp
      field_simp
      ring
    · rw [if_neg h, if_neg h, zero_mul, mul_zero]
  · intro t _ ht
    simp [entry, ht]

theorem entry_adj (hp : 5 ≤ p) (v : Word p) (a b : Site p) :
    star (entry v b a) = entry (-v) a b := by
  simp only [entry, Prod.fst_neg, Prod.snd_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq]
  by_cases h : a + v.1 = b
  · rw [if_pos h.symm, if_pos h, root_star, ← h]
    congr 1
    have hn := two_ne_word hp
    field_simp
    ring
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

theorem word2_zero : word2 (0 : Word p × Word p) = 1 := by
  ext a b
  simp [word2, entry_zero, Matrix.one_apply, Prod.ext_iff, ite_and]
  split_ifs <;> rfl

theorem word2_mul (hp : 5 ≤ p) (v w : Word p × Word p) :
    word2 v * word2 w = root (-om2 v w / 2) • word2 (v+w) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, word2, Matrix.of_apply,
    Prod.fst_add, Prod.snd_add, Fintype.sum_prod_type]
  conv_lhs =>
    enter [2, t, 2, u]
    rw [mul_mul_mul_comm]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, entry_mul hp]
  rw [mul_mul_mul_comm, om2, neg_add, add_div, root_add]

theorem word2_adj (hp : 5 ≤ p) (v : Word p × Word p) :
    (word2 v)ᴴ = word2 (-v) := by
  ext a b
  simp only [Matrix.conjTranspose_apply, word2, Matrix.of_apply, Prod.fst_neg,
    Prod.snd_neg, star_mul, entry_adj hp]
  exact mul_comm _ _

theorem word3_zero : word3 (0 : Labels p) = 1 := by
  ext a b
  simp [word3, entry_zero, Matrix.one_apply, Prod.ext_iff, ite_and]
  split_ifs <;> rfl

theorem word3_mul (hp : 5 ≤ p) (v w : Labels p) :
    word3 v * word3 w = root (-om3 v w / 2) • word3 (v+w) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, word3, Matrix.of_apply,
    Prod.fst_add, Prod.snd_add, Fintype.sum_prod_type]
  conv_lhs =>
    enter [2, t, 2, u, 2, r]
    rw [mul_mul_mul_comm, mul_mul_mul_comm
      (entry v.1 a.1 t) (entry v.2.1 a.2.1 u)]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, entry_mul hp]
  rw [mul_mul_mul_comm (root (-om v.1 w.1/2)), mul_mul_mul_comm,
    om3, neg_add, neg_add, add_div, add_div, root_add, root_add]

theorem word3_adj (hp : 5 ≤ p) (v : Labels p) :
    (word3 v)ᴴ = word3 (-v) := by
  ext a b
  simp only [Matrix.conjTranspose_apply, word3, Matrix.of_apply, Prod.fst_neg,
    Prod.snd_neg, star_mul, entry_adj hp]
  ring

end QW01
end

/- Exterior -/
/- A finite circuit isometry between whole spaces, with fixed decompositions
   on both boundaries. An input exterior is uniformly mixed. The output
   exterior is discarded. No assumption on the reduced Kraus operators. -/
noncomputable section
namespace Factor
open scoped Matrix
open Module
variable {D I O B C H E F G T : Type}
  [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]
  [Fintype T] [DecidableEq T]

def amp (E : Type) [Fintype E] : ℂ := (↑(Real.sqrt (Fintype.card E)):ℂ)⁻¹

omit [DecidableEq E] in
theorem norm_amp (E : Type) [Fintype E] [Nonempty E] :
    (star (amp E) * amp E) * (Fintype.card E:ℂ) = 1 := by
  have q : (↑(Real.sqrt (Fintype.card E)):ℂ) * ↑(Real.sqrt (Fintype.card E)) = ↑(Fintype.card E) := by
    rw [← pow_two,← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  have pos : (Fintype.card E:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [amp,star_inv₀,Complex.star_def,Complex.conj_ofReal,← mul_inv,q,inv_mul_cancel₀ pos]

def mix (S : Port I G E) (b : E) : Matrix G I ℂ := amp E • (S.T b)ᴴ

theorem mix_diag (S : Port I G E) (A : Matrix G G ℂ)
    (Y : Matrix I I ℂ) (t : E → ℂ)
    (h : ∀ b, S.T b * A * (S.T b)ᴴ = t b • Y) :
    adj (mix S) A = (star (amp E) * amp E * ∑ b, t b) • Y := by
  change (∑ b, (mix S b)ᴴ * A * mix S b) = _
  simp only [mix,Matrix.conjTranspose_smul,Matrix.conjTranspose_conjTranspose,
    Matrix.smul_mul,Matrix.mul_smul,h,← Finset.sum_smul,smul_smul,mul_assoc]
  rw [← Finset.mul_sum,← Finset.mul_sum,mul_left_comm]

theorem mix_lift [Nonempty E] (S : Port I G E) (X : Matrix I I ℂ) :
    adj (mix S) (S.lift X) = X := by
  have h (b : E) : S.T b * S.lift X * (S.T b)ᴴ = (1:ℂ) • X := by
    rw [S.left, Matrix.mul_assoc,S.split,if_pos rfl,Matrix.mul_one,one_smul]
  rw [mix_diag _ _ _ _ h]
  rw [show (∑ _b : E, (1:ℂ)) = ↑(Fintype.card E) by simp,norm_amp,one_smul]

theorem mix_tp [Nonempty E] (S : Port I G E) : TP (mix S) := by
  rw [← tp_one]
  have e : S.lift 1 = 1 := (tp_one S.T).mpr S.tp
  exact (congrArg (adj (mix S)) e.symm).trans (mix_lift _ _)

def circuit (S : Port I G E) (U : Matrix T G ℂ) (R : Port O T F) :=
  seq (seq (mix S) (fun _ : Unit => U)) R.T

theorem pull (S : Port I G E) (U : Matrix T G ℂ) (R : Port O T F) (X : Matrix O O ℂ) :
    adj (circuit S U R) X = adj (mix S) (Uᴴ * R.lift X * U) := by
  unfold circuit
  rw [compose,compose]
  have u (M : Matrix T T ℂ) : adj (fun _ : Unit => U) M = Uᴴ * M * U := by
    change (∑ _a : Unit, Uᴴ * M * U) = _
    simp
  rw [u]
  rfl

theorem circuit_tp [Nonempty E] (S : Port I G E) (U : Matrix T G ℂ) (R : Port O T F)
    (iso : Uᴴ * U = 1) : TP (circuit S U R) :=
  chain (chain (mix_tp S) (show TP (fun _ : Unit => U) by simp [TP,iso])) R.tp

/-- Pulls with an exterior having zero trace. Only its diagonal is needed. -/
def Lost (S : Port I G E) (U : Matrix T G ℂ) (R : Port O T F) (X : Matrix O O ℂ) : Prop :=
  ∃ (Y : Matrix I I ℂ) (t : E → ℂ), ∑ b, t b = 0 ∧
    ∀ b, S.T b * (Uᴴ * R.lift X * U) * (S.T b)ᴴ = t b • Y

theorem lost_zero (S : Port I G E) (U : Matrix T G ℂ) (R : Port O T F) {X : Matrix O O ℂ}
    (h : Lost S U R X) : adj (circuit S U R) X = 0 := by
  obtain ⟨Y,t,eq,ht⟩ := h
  rw [pull,mix_diag _ _ _ _ ht,eq,mul_zero,zero_smul]

structure Boundary (S : Port I G E) (U : Matrix T G ℂ) (R : Port O T F)
    (P : Port D I B) (Q : Port D O C) : Prop where
  iso : Uᴴ * U = 1
  clean : ∀ X, Uᴴ * R.lift (Q.lift X) * U = S.lift (P.lift X)
  total : ⊤ ≤ LinearMap.range Q.lift ⊔ Submodule.span ℂ {X | Lost S U R X}

variable {S : Port I G E} {U : Matrix T G ℂ} {R : Port O T F}
  {P : Port D I B} {Q : Port D O C}
theorem Boundary.delivered [Nonempty E] (h : Boundary S U R P Q) :
    Delivered (circuit S U R) P Q := by
  intro X
  rw [pull,h.clean,mix_lift]

theorem Boundary.supported [Nonempty E] (h : Boundary S U R P Q) :
    Supported (circuit S U R) P := by
  have incl : ⊤ ≤ Submodule.comap (adj (circuit S U R)) (LinearMap.range P.lift) := by
    apply h.total.trans
    apply sup_le
    · rintro _ ⟨X,rfl⟩
      exact ⟨X,(h.delivered X).symm⟩
    · apply Submodule.span_le.mpr
      intro X hX
      exact ⟨0,by rw [map_zero,lost_zero S U R hX]⟩
  rintro _ ⟨X,rfl⟩
  exact incl (show X ∈ (⊤ : Submodule ℂ (Matrix O O ℂ)) from trivial)

theorem physical_iff [Nonempty D] [Nonempty B] [Nonempty E] [Nonempty H] [Fintype H]
    {L : Type} [Fintype L] {K : Type} [Field K] [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] (S : Port I G E) (U : H → Matrix T G ℂ) (R : Port O T F)
    (P : H → Port D I B) (Q : H → Port D O C)
    (ports : ∀ h, Boundary S (U h) R (P h) (Q h))
    {Y : H → L → Matrix I I ℂ} {f : L → L → ℂ} (M : H → H → L →ₗ[K] L)
    (w : Law P Y (fun i j x => M i j x) f) :
    RawPerfect (D:=D) (fun h => circuit S (U h) R) ↔
    finrank K (GainRank.joint M) = finrank K L := by
  exact (raw_iff P Q (fun h => circuit_tp S (U h) R (ports h).iso)
    (fun h => (ports h).supported) (fun h => (ports h).delivered) w).trans
    (GainRank.rank_iff M w.diagonal).symm

end Factor
end

/- Projection -/
noncomputable section
namespace Factor
open scoped Matrix
open Matrix
variable {I B D : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype D] [DecidableEq D]

/-- An inclusion of the coordinate axes on which an idempotent diagonal is one. -/
theorem coordinates (d : I → ℂ) (h : ∀ i, d i * d i = d i) :
    ∃ n : ℕ, ∃ Z : Matrix I (Fin n) ℂ, Zᴴ * Z = 1 ∧ Z * Zᴴ = diagonal d := by
  classical
  let A := {i // d i = 1}
  let n := Fintype.card A
  let e : Fin n ≃ A := (Fintype.equivFin A).symm
  let u := fun j => (e j).val
  have inj : Function.Injective u := fun _ _ he => e.injective (Subtype.ext he)
  let Z := Matrix.of (fun i j => if i = u j then (1:ℂ) else 0)
  refine ⟨n,Z,?_,?_⟩
  · ext a b
    by_cases ab : a=b
    · subst b
      simp [Matrix.mul_apply,Z]
    · rw [Matrix.one_apply_ne ab,Matrix.mul_apply]
      refine Finset.sum_eq_zero ?_
      intro i _
      by_cases eq : i = u a
      · subst i
        simp [Z,inj.ne ab]
      · simp [Z,eq]
  · ext i j
    by_cases ij : i = j
    · subst j
      rw [diagonal_apply_eq,Matrix.mul_apply]
      by_cases a : d i = 1
      · let t : A := ⟨i,a⟩
        have hu : u (e.symm t) = i := by simp [u,t]
        rw [Finset.sum_eq_single_of_mem (e.symm t) (Finset.mem_univ _)]
        · simp [Z,hu,a]
        · intro k _ hk
          have ne : i ≠ u k := by
            intro e'
            exact hk (inj (e'.symm.trans hu.symm))
          simp [Z,ne]
      · have z : d i = 0 := (mul_eq_zero.mp (show d i * (d i - 1) = 0 by
          rw [mul_sub,h,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr a)
        rw [z]
        refine Finset.sum_eq_zero ?_
        intro k _
        have ne : i ≠ u k := by
          intro e'
          apply a
          rw [e']
          exact (e k).property
        simp [Z,ne]
    · rw [diagonal_apply_ne _ ij,Matrix.mul_apply]
      refine Finset.sum_eq_zero ?_
      intro k _
      by_cases eq : i = u k
      · subst i
        simp [Z,Ne.symm ij]
      · simp [Z,eq]

theorem columns (A : Matrix I I ℂ) (sa : Aᴴ = A) (idp : A*A=A) :
    ∃ n : ℕ, ∃ Z : Matrix I (Fin n) ℂ, Zᴴ * Z = 1 ∧ Z * Zᴴ = A := by
  have h : A.IsHermitian := sa
  let U := h.eigenvectorUnitary
  let d : I → ℂ := RCLike.ofReal ∘ h.eigenvalues
  let f := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) U
  have spec : A = f (diagonal d) := h.spectral_theorem
  have idem : diagonal d * diagonal d = diagonal d := by
    apply f.injective
    rw [map_mul]
    change f (diagonal d) * f (diagonal d) = f (diagonal d)
    rw [← spec,idp]
  rw [diagonal_mul_diagonal] at idem
  obtain ⟨n,Z,iz,pz⟩ := coordinates d (fun i => by
    simpa only [diagonal_apply_eq] using congrArg (fun M : Matrix I I ℂ => M i i) idem)
  refine ⟨n,(U : Matrix I I ℂ) * Z,?_,?_⟩
  · have unit : (U : Matrix I I ℂ)ᴴ * U = 1 := Unitary.coe_star_mul_self U
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Zᴴ,unit,Matrix.mul_one,iz]
  · rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (U : Matrix I I ℂ) Z,pz]
    exact spec.symm

theorem Port.cardinal (P : Port D I B) :
    Fintype.card I = Fintype.card B * Fintype.card D := by
  have t := congrArg Matrix.trace P.tp
  rw [Matrix.trace_sum,Matrix.trace_one] at t
  simp only [fun b => Matrix.trace_mul_comm (P.T b)ᴴ (P.T b),
    P.split,if_true,Matrix.trace_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at t
  exact_mod_cast t.symm

abbrev block (D I : Type) [Fintype D] [Fintype I] := Fin (Fintype.card I / Fintype.card D)

theorem Port.reindex_size {n : ℕ} [Nonempty D] (P : Port D I (Fin n)) : Fintype.card I / Fintype.card D = n := by
  rw [P.cardinal,Fintype.card_fin,Nat.mul_div_cancel _ Fintype.card_pos]

end Factor
end

/- Weyl -/
/- Finite shift and phase relations force a complete strip of matrix units.
   No assumed tensor-factor extraction and no irreducibility assumption. -/
noncomputable section
namespace Factor
open scoped Matrix
open Matrix
variable {I D : Type} [Fintype I] [DecidableEq I] [AddCommGroup D] [Fintype D]

structure Pairing (D : Type) [AddCommGroup D] where
  χ : D → D → ℂ
  mult : ∀ z x y, χ z (x+y) = χ z x * χ z y
  zero : ∀ x, χ 0 x = 1
  left : ∀ z, z ≠ 0 → ∃ x, χ z x ≠ 1
  right : ∀ x, x ≠ 0 → ∃ z, χ z x ≠ 1

theorem Pairing.orth (b : Pairing D) (z : D) (nz : z ≠ 0) :
    ∑ x, b.χ z (-x) = 0 := by
  obtain ⟨y,ne⟩ := b.left z nz
  have h : b.χ z y * (∑ x, b.χ z x) = ∑ x, b.χ z x := by
    rw [Finset.mul_sum]
    simp only [← b.mult]
    exact Equiv.sum_comp (Equiv.addLeft y) (b.χ z)
  refine (Equiv.sum_comp (Equiv.neg D) (b.χ z)).trans ?_
  exact (mul_eq_zero.mp (show (b.χ z y - 1) * (∑ x, b.χ z x) = 0 by
    rw [sub_mul,h,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr ne)

structure Weyl (I : Type) [Fintype I] [DecidableEq I] (b : Pairing D) where
  X : D → Matrix I I ℂ
  Z : D → Matrix I I ℂ
  x0 : X 0 = 1
  z0 : Z 0 = 1
  addX : ∀ x y, X x * X y = X (x+y)
  addZ : ∀ x y, Z x * Z y = Z (x+y)
  adjX : ∀ x, (X x)ᴴ = X (-x)
  adjZ : ∀ x, (Z x)ᴴ = Z (-x)
  swap : ∀ z x, Z z * X x = b.χ z x • (X x * Z z)

variable {b : Pairing D} (W : Weyl I b)
namespace Weyl
def word (x : D × D) := W.X x.1 * W.Z x.2
def proj := (Fintype.card D:ℂ)⁻¹ • ∑ z, W.Z z
def unit (x y : D) := W.X x * W.proj * (W.X y)ᴴ

omit [Fintype D] in
theorem unitary (x : D × D) : (W.word x)ᴴ * W.word x = 1 := by
  unfold word
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (W.Z x.2)ᴴ (W.X x.1)ᴴ, W.adjX,W.addX,neg_add_cancel,
    W.x0,Matrix.mul_one,W.adjZ,W.addZ,neg_add_cancel,W.z0]

theorem proj_sa : W.projᴴ = W.proj := by
  unfold proj
  rw [conjTranspose_smul,conjTranspose_sum]
  simp only [star_inv₀,star_natCast,W.adjZ]
  exact congrArg _ (Equiv.sum_comp (Equiv.neg D) W.Z)

theorem fixed (a : D) : W.Z a * W.proj = W.proj := by
  unfold proj
  rw [Matrix.mul_smul,Matrix.mul_sum]
  simp only [W.addZ]
  exact congrArg _ (Equiv.sum_comp (Equiv.addLeft a) W.Z)

theorem fixed' (a : D) : W.proj * W.Z a = W.proj := by
  unfold proj
  rw [Matrix.smul_mul,Matrix.sum_mul]
  simp only [W.addZ]
  exact congrArg _ (Equiv.sum_comp (Equiv.addRight a) W.Z)

theorem proj_idem : W.proj * W.proj = W.proj := by
  have n : (Fintype.card D:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _ = (Fintype.card D:ℂ)⁻¹ • ∑ z : D, W.Z z * W.proj := by
      rw [← Matrix.sum_mul,← Matrix.smul_mul];rfl
    _ = _ := by
      simp only [W.fixed,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ]
      rw [inv_smul_smul₀ n]

theorem shifted (x : D) (h : x ≠ 0) : W.proj * W.X x * W.proj = 0 := by
  obtain ⟨z,hz⟩ := b.right x h
  have e : W.proj * W.X x * W.proj = b.χ z x • (W.proj * W.X x * W.proj) := by
    calc
      _ = W.proj * (W.Z z * W.X x) * W.proj := by
        rw [← Matrix.mul_assoc, W.fixed']
      _ = _ := by
        rw [W.swap,Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc,Matrix.mul_assoc
          (W.proj * W.X x),W.fixed]
  exact (smul_eq_zero.mp (show (b.χ z x-1) • (W.proj * W.X x * W.proj) = 0 by
    rw [sub_smul,one_smul,← e,sub_self])).resolve_left (sub_ne_zero.mpr hz)

theorem expansion (x y : D) :
    W.unit x y = (Fintype.card D:ℂ)⁻¹ • ∑ z, b.χ z (-y) • W.word (x + -y,z) := by
  unfold unit proj word
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,W.adjX]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro z _
  rw [Matrix.mul_assoc,W.swap,Matrix.mul_smul,← Matrix.mul_assoc,W.addX]

theorem total : ∑ x, W.unit x x = 1 := by
  have n : (Fintype.card D:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [W.expansion,add_neg_cancel,← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · simp only [b.zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
      inv_smul_smul₀ n,word,W.x0,W.z0]
  · intro z _ hz
    rw [b.orth z hz,zero_smul]

end Weyl
end Factor
end

/- WeylPort -/
noncomputable section
namespace Factor
open scoped Matrix
open Matrix Module
variable {I D B : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype D] [DecidableEq D]

def stack (L : D → Matrix I B ℂ) (b : B) : Matrix D I ℂ :=
  Matrix.of (fun x i => (L x)ᴴ b i)

omit [Fintype I] [DecidableEq I] [DecidableEq B] in
theorem stack_unit (L : D → Matrix I B ℂ) (x y : D) :
    adj (stack L) (single x y 1) = L x * (L y)ᴴ := by
  change (∑ b, (stack L b)ᴴ * single x y 1 * stack L b) = _
  ext i j
  rw [Matrix.sum_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
  · simp [stack, Matrix.mul_single_apply_same]
  · intro d _ ne
    rw [mul_single_apply_of_ne _ _ _ _ d ne,zero_mul]

theorem stack_factor (L : D → Matrix I B ℂ)
    (ortho : ∀ x y, (L x)ᴴ * L y = if x = y then 1 else 0)
    (total : ∑ x, L x * (L x)ᴴ = 1) :
    ∃ P : Port D I B, ∀ x y, P.lift (single x y 1) = L x * (L y)ᴴ := by
  have split (b c : B) : stack L b * (stack L c)ᴴ = if b = c then 1 else 0 := by
    ext x y
    have h : (stack L b * (stack L c)ᴴ) x y = ((L x)ᴴ * L y) b c := by
      simp [Matrix.mul_apply,stack]
    rw [h,ortho]
    by_cases bc : b=c <;> by_cases xy : x=y <;> simp [bc,xy,Matrix.one_apply]
  have tp : TP (stack L) := by
    rw [← tp_one,← Matrix.sum_single_one,map_sum]
    simp only [stack_unit,total]
  exact ⟨⟨stack L,split,tp⟩,stack_unit L⟩

theorem Port.inj [Nonempty B] (P : Port D I B) : Function.Injective P.lift := by
  obtain ⟨b⟩ := ‹Nonempty B›
  intro X Y e
  have t := congrArg (fun A => P.T b * A * (P.T b)ᴴ) e
  simpa only [P.left,Matrix.mul_assoc,P.split,if_true,Matrix.mul_one] using t

theorem recover_linear {M : Type} [AddCommGroup M] [Module ℂ M]
    (g : Matrix D D ℂ →ₗ[ℂ] M) (X : Matrix D D ℂ) :
    g X = ∑ i, ∑ j, X i j • g (single i j 1) := by
  conv_lhs => rw [matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]

namespace Weyl
variable [AddCommGroup D] {b : Pairing D} (W : Weyl I b)

omit [DecidableEq D] in
theorem orthogonal (Z : Matrix I B ℂ) (iso : Zᴴ * Z = 1) (sp : Z * Zᴴ = W.proj) (x : D)
    (h : x ≠ 0) : Zᴴ * W.X x * Z = 0 := by
  have l : Zᴴ * W.proj = Zᴴ := by rw [← sp,← Matrix.mul_assoc,iso,Matrix.one_mul]
  have r : W.proj * Z = Z := by rw [← sp,Matrix.mul_assoc,iso,Matrix.mul_one]
  calc
    _ = Zᴴ * W.proj * W.X x * (W.proj * Z) := by rw [l,r]
    _ = Zᴴ * (W.proj * W.X x * W.proj) * Z := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [W.shifted x h,Matrix.mul_zero,Matrix.zero_mul]

theorem make : ∃ P : Port D I (block D I), ∀ x y, P.lift (single x y 1) = W.unit x y := by
  obtain ⟨n,Z,iso,sp⟩ := columns W.proj W.proj_sa W.proj_idem
  let L := fun x => W.X x * Z
  have pair (x y : D) : L x * (L y)ᴴ = W.unit x y := by
    unfold L unit
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (W.X x),sp]
  have o (x y : D) : (L x)ᴴ * L y = if x = y then 1 else 0 := by
    unfold L
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Zᴴ (W.X x)ᴴ,W.adjX,W.addX]
    by_cases xy : x=y
    · rw [if_pos xy,xy,neg_add_cancel,W.x0,Matrix.mul_one,iso]
    · rw [if_neg xy,W.orthogonal Z iso sp _ (mt neg_add_eq_zero.mp xy)]
  obtain ⟨P,h⟩ := stack_factor L o (by simp only [pair,W.total])
  have e : Fintype.card I / Fintype.card D = n := P.reindex_size
  subst n
  exact ⟨P,fun x y => (h x y).trans (pair x y)⟩

theorem algebra [Nonempty B] (P : Port D I B) (realize : ∀ x y, P.lift (single x y 1) = W.unit x y) :
    LinearMap.range P.lift = Submodule.span ℂ (Set.range W.word) := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨A,rfl⟩
    rw [recover_linear]
    refine Submodule.sum_mem _ (fun i _ => Submodule.sum_mem _ (fun j _ => ?_))
    apply Submodule.smul_mem
    rw [realize,W.expansion]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun z _ => ?_))
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
  · rw [LinearMap.finrank_range_of_inj P.inj]
    have t := finrank_range_le_card (R:=ℂ) W.word
    simpa [Set.finrank, Module.finrank_matrix] using t

end Weyl
end Factor
end

/- Pull -/
/- A finite matrix circuit, specified on a receiver basis. Leak means that
   a pulled-back operator has an exterior factor with a nontrivial commutator.
   Clean shift/phase subgroups are supplied in matching phase conventions. -/
noncomputable section
namespace Factor
open scoped Matrix
open Module
variable {D I O H E F G T L : Type}
  [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype D] [DecidableEq D] [AddCommGroup D]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  [Fintype G] [DecidableEq G] [Fintype T] [DecidableEq T]

structure Frame (O L : Type) [Fintype O] [DecidableEq O] [Fintype L] where
  Y : L → Matrix O O ℂ
  f : L → L → ℂ
  cardinal : Fintype.card L = Fintype.card O * Fintype.card O
  unit : ∀ x, (Y x)ᴴ * Y x = 1
  phase : ∀ x y, Y x * Y y = f x y • (Y y * Y x)
  sep : ∀ x y, (∀ z, f z x = f z y) → x = y

theorem Frame.complete [Nonempty O] [Fintype L] (V : Frame O L) :
    Submodule.span ℂ (Set.range V.Y) = ⊤ := by
  let g := fun z => LinearMap.mulLeftRight ℂ (V.Y z, (V.Y z)ᴴ)
  have a (z y) : g z (V.Y y) = V.f z y • V.Y y := by
    change V.Y z * V.Y y * (V.Y z)ᴴ = _
    rw [V.phase,Matrix.smul_mul,Matrix.mul_assoc,mul_eq_one_comm.mp (V.unit z),Matrix.mul_one]
  have nz (x) : V.Y x ≠ 0 := by
    intro h
    have q := V.unit x
    simp [h] at q
  have : Nonempty L := Fintype.card_pos_iff.mp (by rw [V.cardinal]; exact Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  exact (Witness.independent g V.Y V.f nz a V.sep).span_eq_top_of_card_eq_finrank
    (by simpa [Module.finrank_matrix] using V.cardinal)

theorem trace_phase (Z A : Matrix E E ℂ) (u : Aᴴ * A = 1)
    {r : ℂ} (n : r ≠ 1) (e : A * Z = r • (Z * A)) : Matrix.trace Z = 0 := by
  have same : Matrix.trace Z = r * Matrix.trace Z := by
    have t := congrArg Matrix.trace (congrArg (fun M => M * Aᴴ) e)
    simpa only [Matrix.trace_mul_cycle A Z Aᴴ,u,Matrix.one_mul,Matrix.smul_mul,
      Matrix.mul_assoc Z A,mul_eq_one_comm.mp u,Matrix.mul_one,Matrix.trace_smul,
      smul_eq_mul] using t
  exact (mul_eq_zero.mp (show (r-1)*Matrix.trace Z = 0 by
    rw [sub_mul,one_mul,← same,sub_self])).resolve_left (sub_ne_zero.mpr n)

def Leak (S : Port I G E) (U : Matrix T G ℂ) (R : Port O T F) (X : Matrix O O ℂ) :=
  ∃ (Y : Matrix I I ℂ) (Z A : Matrix E E ℂ) (r : ℂ),
    Aᴴ * A = 1 ∧ r ≠ 1 ∧ A * Z = r • (Z * A) ∧
    ∀ a c, S.T a * (Uᴴ * R.lift X * U) * (S.T c)ᴴ = Z a c • Y

theorem Leak.lost {S : Port I G E} {U : Matrix T G ℂ} {R : Port O T F} {X : Matrix O O ℂ}
    (h : Leak S U R X) : Lost S U R X := by
  obtain ⟨Y,Z,A,r,u,n,e,k⟩ := h
  exact ⟨Y,fun a => Z a a,trace_phase Z A u n e,fun a => k a a⟩

variable [Fintype L] {b : Pairing D}
structure Tracks (S : Port I G E) (U : Matrix T G ℂ) (R : Port O T F)
    (A : Weyl I b) (W : Weyl O b) (V : Frame O L) : Prop where
  iso : Uᴴ * U = 1
  pull : ∀ x, Uᴴ * R.lift (W.word x) * U = S.lift (A.word x)
  split : ∀ z, (∃ x c, V.Y z = (c:ℂ) • W.word x) ∨ Leak S U R (V.Y z)

variable {S : Port I G E} {U : Matrix T G ℂ} {R : Port O T F}
  {A : Weyl I b} {W : Weyl O b} {V : Frame O L}

omit [DecidableEq D] in
theorem Tracks.unit (h : Tracks S U R A W V) (x y : D) :
    Uᴴ * R.lift (W.unit x y) * U = S.lift (A.unit x y) := by
  rw [W.expansion,A.expansion]
  simp only [map_smul,map_sum,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_sum,Matrix.sum_mul,h.pull]

theorem Tracks.boundary [Nonempty O] [Nonempty (block D O)] (h : Tracks S U R A W V)
    (P : Port D I (block D I)) (Q : Port D O (block D O))
    (p : ∀ x y, P.lift (Matrix.single x y 1) = A.unit x y)
    (q : ∀ x y, Q.lift (Matrix.single x y 1) = W.unit x y) : Boundary S U R P Q := by
  refine ⟨h.iso,?_,?_⟩
  · intro X
    rw [recover_linear Q.lift X,recover_linear P.lift X]
    simp only [q,p,map_smul,map_sum,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,
      Matrix.sum_mul,h.unit]
  · rw [← V.complete]
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    rcases h.split z with ⟨x,c,e⟩|l
    · apply Submodule.mem_sup_left
      rw [e,W.algebra Q q]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x,rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span l.lost)

omit [AddCommGroup D] in
theorem block_nonempty [Nonempty I] (P : Port D I (block D I)) : Nonempty (block D I) := by
  apply Fintype.card_pos_iff.mp
  have e := P.cardinal
  have n := Fintype.card_pos (α:=I)
  rw [e] at n
  exact Nat.pos_of_mul_pos_right n

/-- Physical conclusion under Weyl relations and a complete pullback table.
    No input or output carrier factor has to be given. -/
theorem weyl_iff [Nonempty H] [Fintype H] [Nonempty I] [Nonempty O] [Nonempty E]
    {K : Type} [Field K] [Module K D] [FiniteDimensional K D]
    (S : Port I G E) (U : H → Matrix T G ℂ) (R : Port O T F)
    (A : H → Weyl I b) (W : H → Weyl O b) (V : H → Frame O L)
    (track : ∀ h, Tracks S (U h) R (A h) (W h) (V h))
    (M : H → H → (D × D) →ₗ[K] (D × D)) (f : (D × D) → (D × D) → ℂ)
    (diag : ∀ i x, M i i x = x) (nz : ∀ x y, f x y ≠ 0)
    (sep : ∀ x y, (∀ z, f z x = f z y) → x = y)
    (phase : ∀ i j x y, (A i).word x * (A j).word y =
                         f x (M i j y) • ((A j).word y * (A i).word x)) :
    RawPerfect (D:=D) (fun h => circuit S (U h) R) ↔
      finrank K (GainRank.joint M) = finrank K (D × D) := by
  choose P p using (fun h => (A h).make)
  choose Q q using (fun h => (W h).make)
  obtain ⟨a⟩ := ‹Nonempty H›
  have : Nonempty (block D I) := block_nonempty (P a)
  have : Nonempty (block D O) := block_nonempty (Q a)
  exact physical_iff S U R P Q
    (fun h => (track h).boundary (P h) (Q h) (p h) (q h)) (Y:=fun i => (A i).word) (f:=f) M
    ⟨diag,fun i => (A i).unitary,nz,sep,phase,fun i => (A i).algebra (P i) (p i)⟩

end Factor
end

/- Frame3 -/
namespace QW01
open scoped Matrix

theorem root_injective (p : ℕ) [Fact p.Prime] : Function.Injective (@root p) := by
  intro x y h
  by_contra ne
  apply root_ne (x - y) (sub_ne_zero.mpr ne)
  rw [sub_eq_add_neg, root_add, h, ← root_add, add_neg_cancel, root_zero]

variable {p : ℕ} [Fact p.Prime]

theorem word3_comm (hp : 5 ≤ p) (a b : Labels p) :
    word3 a * word3 b = root (-om3 a b) • (word3 b * word3 a) := by
  rw [word3_mul hp, word3_mul hp, smul_smul, ← root_add, add_comm b a]
  have h : -om3 a b / 2 = -om3 a b + -om3 b a / 2 := by
    have hn := two_ne_word hp
    unfold om3 om
    field_simp
    ring
  rw [h]

theorem word3_unit (hp : 5 ≤ p) (a : Labels p) : (word3 a)ᴴ * word3 a = 1 := by
  have h : om3 (-a) a = 0 := by
    simp only [om3, om, Prod.fst_neg, Prod.snd_neg]
    ring
  rw [word3_adj hp, word3_mul hp, h, neg_zero, zero_div, root_zero,
    one_smul, neg_add_cancel, word3_zero]

/-- Equality of all commutators can be tested on six coordinate words. -/
theorem word3_sep (a b : Labels p) (h : ∀ z, root (-om3 z a) = root (-om3 z b)) :
    a = b := by
  have h' (z : Labels p) : om3 z a = om3 z b :=
    neg_injective ((root_injective p) (h z))
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
  · simpa [om3, om] using h' ((0,1),0,0)
  · simpa [om3, om] using h' ((1,0),0,0)
  · simpa [om3, om] using h' (0,(0,1),0)
  · simpa [om3, om] using h' (0,(1,0),0)
  · simpa [om3, om] using h' (0,0,(0,1))
  · simpa [om3, om] using h' (0,0,(1,0))

theorem word3_complete (hp : 5 ≤ p) :
    Submodule.span ℂ (Set.range (@word3 p _)) = ⊤ := by
  let frame : Factor.Frame (Three p) (Labels p) :=
    { Y := word3
      f := fun a b => root (-om3 a b)
      cardinal := by simp only [Labels, Three, Word, Fintype.card_prod, mul_assoc]
      unit := word3_unit hp
      phase := word3_comm hp
      sep := word3_sep }
  exact frame.complete

end QW01

/- UnitaryLift -/
/- Two Weyl systems on the full coordinate space, with the same pairing.
   For a two-site lift, take D to be the two position coordinates and W
   to be the Weyl system on the images of the two coordinate subspaces.
   The operator below conjugates ordered XZ words with no phase error. -/
noncomputable section
namespace Factor.Weyl
open scoped Matrix
variable {D : Type} [Fintype D] [DecidableEq D] [AddCommGroup D]
  {b : Pairing D}

theorem shift_sum (W : Weyl D b) (x : D) :
    W.X x = ∑ t, W.unit (x + t) t := by
  calc
    _ = W.X x * (∑ t, W.unit t t) := by rw [W.total, Matrix.mul_one]
    _ = _ := by
      simp only [Matrix.mul_sum, unit, ← Matrix.mul_assoc, W.addX]

theorem phase_sum (W : Weyl D b) (z : D) :
    W.Z z = ∑ t, b.χ z t • W.unit t t := by
  calc
    _ = W.Z z * (∑ t, W.unit t t) := by rw [W.total, Matrix.mul_one]
    _ = _ := by
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro t _
      unfold unit
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, W.swap,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (W.X t) (W.Z z), W.fixed]

/-- A unitary implementing the change of Weyl generators. -/
theorem unitaryLift (V W : Weyl D b) :
    ∃ U : Matrix D D ℂ, Uᴴ * U = 1 ∧ ∀ v, U * V.word v * Uᴴ = W.word v := by
  obtain ⟨P, p⟩ := V.make
  obtain ⟨Q, q⟩ := W.make
  obtain ⟨a⟩ := block_nonempty P
  have l : P.T a * (P.T a)ᴴ = 1 := by simpa using P.split a a
  have r : Q.T a * (Q.T a)ᴴ = 1 := by simpa using Q.split a a
  let U := (Q.T a)ᴴ * P.T a
  have iso : Uᴴ * U = 1 := by
    unfold U
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, Matrix.mul_assoc (P.T a)ᴴ (Q.T a), r,
      Matrix.mul_one, mul_eq_one_comm.mp l]
  have h (x y : D) : U * V.unit x y = W.unit x y * U := by
    unfold U
    rw [← p, ← q, Matrix.mul_assoc, P.left, ← Matrix.mul_assoc,
      ← Q.right, Matrix.mul_assoc]
  have hx (x : D) : U * V.X x = W.X x * U := by
    rw [V.shift_sum, W.shift_sum, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl (fun t _ => h (x + t) t)
  have hz (z : D) : U * V.Z z = W.Z z * U := by
    rw [V.phase_sum, W.phase_sum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro t _
    rw [Matrix.mul_smul, Matrix.smul_mul, h]
  have hw (v : D × D) : U * V.word v = W.word v * U := by
    unfold word
    rw [← Matrix.mul_assoc, hx, Matrix.mul_assoc, hz, ← Matrix.mul_assoc]
  refine ⟨U, iso, ?_⟩
  intro v
  rw [hw, Matrix.mul_assoc, mul_eq_one_comm.mp iso, Matrix.mul_one]

end Factor.Weyl
end

/- Transport -/
/- Source draft. Abstract labels are kept separate from Hilbert basis
   indices. Covariance is assumed for the entire unitary, before reduction.
   No condition on the reduced channel, its rank or its decoder is assumed. -/
noncomputable section
namespace Factor
open scoped Matrix

variable {D I O E F G T Z L P Y : Type}
  [AddCommGroup D]
  [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  [Fintype G] [DecidableEq G] [Fintype T] [DecidableEq T]
  [Fintype Z] [Fintype L] {b : Pairing D}

/-- All input blocks determine an operator. -/
theorem Port.block_ext (S : Port I G E) (X Y : Matrix G G ℂ)
    (h : ∀ a c, S.T a * X * (S.T c)ᴴ = S.T a * Y * (S.T c)ᴴ) : X = Y := by
  have k (c : E) : X * (S.T c)ᴴ = Y * (S.T c)ᴴ := by
    apply S.detect
    intro a
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h]
  calc
    X = X * (∑ c, (S.T c)ᴴ * S.T c) := by rw [S.tp, Matrix.mul_one]
    _ = Y * (∑ c, (S.T c)ᴴ * S.T c) := by
      simp only [Matrix.mul_sum, ← Matrix.mul_assoc, k]
    _ = Y := by rw [S.tp, Matrix.mul_one]

/-- Changing coordinates by a scalar character preserves the Weyl relations. -/
def Weyl.rephase (W : Weyl O b) (c : D × D → ℂ)
    (zero : c 0 = 1) (add : ∀ x y, c (x+y) = c x * c y)
    (neg : ∀ x, star (c x) = c (-x)) : Weyl O b where
  X x := c (x,0) • W.X x
  Z z := c (0,z) • W.Z z
  x0 := by change c 0 • W.X 0 = 1; rw [zero,W.x0,one_smul]
  z0 := by change c 0 • W.Z 0 = 1; rw [zero,W.z0,one_smul]
  addX := by
    intro x y
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, W.addX, ← add]
    change c (x+y, (0:D)+0) • W.X (x+y) = _
    rw [zero_add]
  addZ := by
    intro x y
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, W.addZ, ← add]
    change c ((0:D)+0, x+y) • W.Z (x+y) = _
    rw [zero_add]
  adjX := by
    intro x
    rw [Matrix.conjTranspose_smul, W.adjX, neg]
    change c (-x, -(0:D)) • W.X (-x) = _
    rw [neg_zero]
  adjZ := by
    intro x
    rw [Matrix.conjTranspose_smul, W.adjZ, neg]
    change c (-(0:D), -x) • W.Z (-x) = _
    rw [neg_zero]
  swap := by
    intro z x
    simp only [Matrix.smul_mul, Matrix.mul_smul, W.swap, smul_smul, mul_assoc, mul_comm]

theorem Weyl.rephase_word (W : Weyl O b) (c : D × D → ℂ)
    (zero : c 0 = 1) (add : ∀ x y, c (x+y) = c x * c y)
    (neg : ∀ x, star (c x) = c (-x)) (v : D × D) :
    (W.rephase c zero add neg).word v = c v • W.word v := by
  rcases v with ⟨x,z⟩
  change (c (x,0) • W.X x) * (c (0,z) • W.Z z) = c (x,z) • (W.X x * W.Z z)
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← add]
  change c (x+0,0+z) • (W.X x * W.Z z) = _
  rw [add_zero,zero_add]

/-- The gate acts on whole-system labels. The input is already ordered
    sender, exterior. The output can have any fixed wire permutation.
    In the six-site application, P, Z and L each have six field coordinates.
    Match is a statement only about labels and follows from the two-layer
    calculation. The function lam is the FORWARD conjugation phase. -/
theorem tracks_of_covariance
    (S : Port I G E) (U : Matrix T G ℂ) (R : Port O T F)
    (A : Weyl I b) (W : Weyl O b) (V : Frame O L) (B : Frame E Z)
    (z₀ : Z) (base : B.Y z₀ = 1) (origin : ∀ a, B.f a z₀ = 1)
    (dI : P → Matrix I I ℂ) (dG : P × Z → Matrix G G ℂ)
    (dT : Y → Matrix T T ℂ) (gate : (P × Z) ≃ Y) (ry : L → Y)
    (src : D × D → P) (dst : D × D → L)
    (lam : P × Z → ℂ) (alpha : D × D → ℂ)
    (nz : ∀ w, lam w ≠ 0) (an : ∀ x, alpha x ≠ 0)
    (iso : Uᴴ * U = 1)
    (blocks : ∀ w a c, S.T a * dG w * (S.T c)ᴴ = B.Y w.2 a c • dI w.1)
    (embed : ∀ y, R.lift (V.Y y) = dT (ry y))
    (cov : ∀ w, U * dG w * Uᴴ = lam w • dT (gate w))
    (labels : ∀ q y, gate (q,z₀) = ry y ↔ ∃ x, q = src x ∧ y = dst x)
    (input : ∀ x, A.word x = alpha x • dI (src x))
    (output : ∀ x, W.word x = (alpha x * lam (src x,z₀)) • V.Y (dst x)) :
    Tracks S U R A W V := by
  classical
  have back (w : P × Z) : Uᴴ * dT (gate w) * U = (lam w)⁻¹ • dG w := by
    have m : dT (gate w) = (lam w)⁻¹ • (U * dG w * Uᴴ) := by
      rw [cov, inv_smul_smul₀ (nz w)]
    rw [m, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        iso, Matrix.one_mul, Matrix.mul_assoc, iso, Matrix.mul_one]
  have inside (q : P) : dG (q,z₀) = S.lift (dI q) := by
    apply S.block_ext
    intro a c
    rw [blocks, S.left, Matrix.mul_assoc, S.split]
    by_cases h : a = c <;> simp [base, h]
  refine ⟨iso, ?_, ?_⟩
  · intro x
    have m := (labels (src x) (dst x)).mpr ⟨x,rfl,rfl⟩
    rw [output, map_smul, embed, ← m, Matrix.mul_smul, Matrix.smul_mul,
        back, mul_smul, smul_inv_smul₀ (nz _), inside, input, map_smul]
  · intro y
    let w := gate.symm (ry y)
    have hg : gate w = ry y := gate.apply_symm_apply _
    by_cases t : w.2 = z₀
    · have m : gate (w.1,z₀) = ry y := by rw [← t]; exact hg
      obtain ⟨x,_,hx⟩ := (labels _ _).mp m
      left
      refine ⟨x,(alpha x * lam (src x,z₀))⁻¹,?_⟩
      rw [output, inv_smul_smul₀ (mul_ne_zero (an _) (nz _)), hx]
    · right
      have ne : ∃ a, B.f a w.2 ≠ 1 := by
        by_contra! h
        exact t (B.sep _ _ (fun a => (h a).trans (origin a).symm))
      obtain ⟨a,ha⟩ := ne
      refine ⟨(lam w)⁻¹ • dI w.1, B.Y w.2, B.Y a, B.f a w.2,
              B.unit a, ha, B.phase a w.2, ?_⟩
      intro j k
      rw [embed, ← hg, back, Matrix.mul_smul, Matrix.smul_mul, blocks, smul_comm]

end Factor
end

/- Logical -/
/-! The logical axis has twice the standard symplectic form. -/
noncomputable section
namespace QW01
open scoped Matrix
variable {p : ℕ} [Fact p.Prime]

def logicalPair (hp : 5 ≤ p) : Factor.Pairing (Site p) where
  χ z x := root (2*z*x)
  mult z x y := by rw [mul_add, root_add]
  zero x := by simp [root_zero]
  left z hz := ⟨1, root_ne _ (mul_ne_zero (mul_ne_zero (two_ne_word hp) hz) one_ne_zero)⟩
  right x hx := ⟨1, root_ne _ (mul_ne_zero (mul_ne_zero (two_ne_word hp) one_ne_zero) hx)⟩

theorem logical_sender_add (i : Fin 3) (v w : Word p) :
    senderPlane i (v+w) = senderPlane i v + senderPlane i w := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl|rfl|rfl <;> simp +decide [senderPlane, Prod.ext_iff]
  all_goals repeat' first | constructor | rfl
  all_goals ring

theorem logical_receiver_add (i : Fin 3) (v w : Word p) :
    received i (v+w) = received i v + received i w := by
  by_cases h : i = 2 <;>
    simp only [received, unEven, h, if_true, if_false, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  all_goals repeat' first | constructor | rfl
  all_goals ring

theorem logical_sender_om (i : Fin 3) (v w : Word p) :
    om3 (senderPlane i v) (senderPlane i w) = 2 * om v w := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl|rfl|rfl <;> simp +decide [om3, om, senderPlane] <;> ring

theorem logical_receiver_om (hp : 5 ≤ p) (i : Fin 3) (v w : Word p) :
    om3 (received i v) (received i w) = 2 * om v w := by
  have h2 := two_ne_word hp
  have h3 : (3 : Site p) ≠ 0 := by
    intro h
    have v' : (3 : Site p).val = 3 := ZMod.val_ofNat_of_lt (show 3 < p by omega)
    rw [h, ZMod.val_zero] at v'
    contradiction
  have h4 : (4 : Site p) ≠ 0 := by
    rw [show (4 : Site p) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  by_cases h : i = 2 <;> simp [om3, om, received, unEven, h] <;>
    field_simp [h2,h3,h4] <;> ring

private theorem plane_zero (f : Word p → Labels p)
    (ha : ∀ v w, f (v+w) = f v + f w) : f 0 = 0 := by
  apply add_left_cancel (a := f 0)
  rw [← ha, add_zero, add_zero]

private theorem plane_neg (f : Word p → Labels p)
    (ha : ∀ v w, f (v+w) = f v + f w) (v : Word p) : f (-v) = -f v := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ha, neg_add_cancel, plane_zero f ha]

private def planeW (hp : 5 ≤ p) (f : Word p → Labels p)
    (ha : ∀ v w, f (v+w) = f v + f w) (ho : ∀ v w, om3 (f v) (f w) = 2 * om v w) :
    Factor.Weyl (Three p) (logicalPair hp) where
  X x := word3 (f (x,0))
  Z z := word3 (f (0,z))
  x0 := by change word3 (f 0) = 1; rw [plane_zero f ha, word3_zero]
  z0 := by change word3 (f 0) = 1; rw [plane_zero f ha, word3_zero]
  addX x y := by
    rw [word3_mul hp, ho, ← ha]
    simp [om, root_zero, Prod.mk_add_mk]
  addZ x y := by
    rw [word3_mul hp, ho, ← ha]
    simp [om, root_zero, Prod.mk_add_mk]
  adjX x := by rw [word3_adj hp, ← plane_neg f ha]; simp [Prod.neg_mk]
  adjZ z := by rw [word3_adj hp, ← plane_neg f ha]; simp [Prod.neg_mk]
  swap z x := by
    rw [word3_mul hp, word3_mul hp, ho, ho, add_comm (f (0,z)), smul_smul]
    simp only [logicalPair, ← root_add]
    congr 2
    simp only [om]
    have hn := two_ne_word hp
    field_simp
    ring

private theorem planeW_word (hp : 5 ≤ p) (f : Word p → Labels p)
    (ha : ∀ v w, f (v+w) = f v + f w) (ho : ∀ v w, om3 (f v) (f w) = 2 * om v w)
    (v : Word p) :
    (planeW hp f ha ho).word v = root (-(v.1*v.2)) • word3 (f v) := by
  change word3 (f (v.1,0)) * word3 (f (0,v.2)) = _
  rw [word3_mul hp, ho, ← ha]
  simp only [om, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta, mul_zero, sub_zero]
  congr 2
  have hn := two_ne_word hp
  field_simp

def senderW (hp : 5 ≤ p) (i : Fin 3) : Factor.Weyl (Three p) (logicalPair hp) :=
  planeW hp (senderPlane i) (logical_sender_add i) (logical_sender_om i)

def receiverW (hp : 5 ≤ p) (i : Fin 3) : Factor.Weyl (Three p) (logicalPair hp) :=
  planeW hp (received i) (logical_receiver_add i) (logical_receiver_om hp i)

theorem senderW_word (hp : 5 ≤ p) (i : Fin 3) (v : Word p) :
    (senderW hp i).word v = root (-(v.1*v.2)) • word3 (senderPlane i v) :=
  planeW_word hp _ (logical_sender_add i) (logical_sender_om i) v

theorem receiverW_word (hp : 5 ≤ p) (i : Fin 3) (v : Word p) :
    (receiverW hp i).word v = root (-(v.1*v.2)) • word3 (received i v) :=
  planeW_word hp _ (logical_receiver_add i) (logical_receiver_om hp i) v

end QW01
end

/- Delivery -/
namespace QW01
variable {p : ℕ} [Fact p.Prime]

/-- A transmitter port is fixed before the phase of the physical implementation.
The receiver port can absorb the inverse character of that implementation. -/
theorem delivery (hp : 5 ≤ p) (i : Fin 3) (U : Gates p)
    (P : Factor.Port (Site p) (Three p) (Factor.block (Site p) (Three p)))
    (hP : ∀ x y, P.lift (Matrix.single x y 1) = (senderW hp i).unit x y)
    (hsplit : (∃ c : Word p → ℂ, c 0 = 1 ∧ (∀ u v, c (u+v) = c u * c v) ∧
      ∀ v, star (c v) * c v = 1 ∧
        pull U (word3 (received i v)) = c v • word3 (senderPlane i v)) ∧
    (∀ y : Labels p, (¬ ∃ v, y = received i v) → pull U (word3 y) = 0)) :
    (∃ Q : Factor.Port (Site p) (Three p) (Factor.block (Site p) (Three p)),
        ∀ X, pull U (Q.lift X) = P.lift X) ∧ (∀ X, pull U X ∈ LinearMap.range P.lift) := by
  let S := senderW hp i
  let R := receiverW hp i
  have hS := senderW_word hp i
  have hR := receiverW_word hp i
  obtain ⟨⟨c,hc₀,hcadd,hm⟩,hout⟩ := hsplit
  let d := fun v => star (c v)
  have hd₀ : d 0 = 1 := by simp only [d, hc₀, star_one]
  have hdadd (x y : Word p) : d (x+y) = d x * d y := by
    unfold d
    rw [hcadd, star_mul, mul_comm]
  have hdneg (x : Word p) : star (d x) = d (-x) := by
    unfold d
    have hn : c x ≠ 0 := right_ne_zero_of_mul (by rw [(hm x).1]; exact one_ne_zero)
    apply congrArg star
    apply mul_right_cancel₀ hn
    rw [(hm x).1, ← hcadd, neg_add_cancel, hc₀]
  let W := R.rephase d hd₀ hdadd hdneg
  have hword (v : Word p) : Factor.adj (physical U) (W.word v) = S.word v := by
    unfold W R S
    rw [Factor.Weyl.rephase_word, hR, hS, map_smul, map_smul, physical_adj,
      (hm v).2, smul_comm, smul_smul (d v) (c v), show d v * c v = 1 from (hm v).1, one_smul]
  constructor
  · obtain ⟨Q,hQ⟩ := W.make
    refine ⟨Q, fun X => ?_⟩
    have hu (x y : Site p) : Factor.adj (physical U) (W.unit x y) = (senderW hp i).unit x y := by
      rw [W.expansion, S.expansion]
      simp only [map_smul, map_sum, hword]
    rw [← physical_adj, Factor.recover_linear Q.lift X, Factor.recover_linear P.lift X]
    simp only [hQ, hP, map_sum, map_smul, hu]
  · let : Nonempty (Factor.block (Site p) (Three p)) := Factor.block_nonempty P
    have bound : Submodule.span ℂ (Set.range (@word3 p _)) ≤
        (LinearMap.range P.lift).comap (Factor.adj (physical U)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨y,rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, physical_adj]
      by_cases hy : ∃ v, y = received i v
      · obtain ⟨v,rfl⟩ := hy
        rw [(hm v).2, S.algebra P hP]
        apply Submodule.smul_mem
        have hn : root (-(v.1*v.2)) ≠ 0 := Complex.exp_ne_zero _
        have he : word3 (senderPlane i v) = (root (-(v.1*v.2)))⁻¹ • S.word v := by
          unfold S
          rw [hS, inv_smul_smul₀ hn]
        rw [he]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v,rfl⟩)
      · rw [hout y hy]
        exact Submodule.zero_mem _
    rw [word3_complete hp] at bound
    intro X
    rw [← physical_adj]
    exact bound (Submodule.mem_top : X ∈ (⊤ : Submodule ℂ _))

end QW01

/- Carrier -/
/- A direct gate-level proof. On the translating port the left output of
   the first bond must vanish. The third label feeds the next bond with
   a zero exterior input. The three returned labels are the moving word. -/
namespace Carrier
open Triangle
variable {F : Type*} [Field F] [NeZero (2:F)]

def o : V F := ⟨0,0⟩
structure G (F : Type*) where
  l : V F → V F → V F
  r : V F → V F → V F

def clean (g : G F) (x : W F) := g.l x.a x.b = o
def step (g : G F) (x : W F) : W F :=
  ⟨g.r x.a x.b, g.l x.c o, g.r x.c o⟩

def first : G F :=
  ⟨fun x y => ⟨-2*(x.x-y.x), (18*(x.x-y.x)-3*x.z-y.z)/(2*2)⟩,
   fun x y => ⟨x.x-3*y.x,-(x.z+y.z)/2⟩⟩

def second : G F :=
  ⟨fun x y => ⟨4*(x.x-y.x), (9*(x.x-y.x)+3*x.z+y.z)/(2*2*2)⟩,
   fun x y => ⟨x.x-3*y.x,-(x.z+y.z)/2⟩⟩

def third : G F :=
  ⟨fun x y => ⟨x.x-y.x, (9*(x.x-y.x)-6*x.z-8*y.z)/2⟩,
   fun x y => ⟨x.x-3*y.x/(2*2),4*(x.z+y.z)⟩⟩

def sym (g : G F) := ∀ x y u v, w (g.l x y) (g.l u v) + w (g.r x y) (g.r u v) =
  w x u + w y v

def dets (g : G F) (a b : F) :=
  w (g.l e o) (g.l f o) = a ∧ w (g.l o e) (g.l o f) = b ∧
  w (g.r e o) (g.r f o) = b ∧ w (g.r o e) (g.r o f) = a

theorem preserves : sym (first (F:=F)) ∧ sym (second (F:=F)) ∧ sym (third (F:=F)) := by
  refine ⟨?_,?_,?_⟩ <;> intro x y u v <;>
    simp only [first,second,third,w] <;> field_simp [NeZero.ne (2:F)] <;> ring

theorem determinants : dets (first (F:=F)) (3/2) (-1/2) ∧ dets second (3/2 : F) (-1/2) ∧
    dets third (-3 : F) 4 := by
  simp only [dets,e,f,o,w,first,second,third]
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;>
    field_simp [NeZero.ne (2:F)] <;> ring

def phase1 (x : V F) : W F :=
  ⟨⟨-2*x.x,x.z⟩,⟨-2*x.x,-3*x.z⟩,⟨x.x,-3*x.x-2*x.z⟩⟩
def phase2 (x : V F) : W F :=
  ⟨⟨4*x.x,x.z⟩,⟨4*x.x,-3*x.z/(2*2)⟩,⟨x.x,3*x.x/2+x.z⟩⟩

theorem period (x : V F) :
    (clean first (P x) ∧ step first (P x) = phase1 x) ∧
    (clean second (phase1 x) ∧ step second (phase1 x) = phase2 x) ∧
    (clean third (phase2 x) ∧ step third (phase2 x) = P x) := by
  rcases x with ⟨u,v⟩
  simp only [clean,step,first,second,third,P,M,K,phase1,phase2,o,W.mk.injEq,V.mk.injEq]
  repeat' first | constructor | rfl
  all_goals first | trivial | (field_simp [NeZero.ne (2:F)] <;> ring) | ring

def survives (x : W F) := clean first x ∧ clean second (step first x)

variable [NeZero (3:F)]

theorem exact_plane (v : W F) : survives v ↔ ∃ x, v = P x := by
  constructor
  · rintro ⟨h,k⟩
    rcases v with ⟨a,b,c⟩
    have hx := congrArg V.x h
    have hz := congrArg V.z h
    simp only [o,first] at hx hz
    have head : a.x = b.x :=
      sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (neg_ne_zero.mpr (NeZero.ne (2:F))))
    have z := (div_eq_zero_iff.mp hz).resolve_right (mul_ne_zero (NeZero.ne _) (NeZero.ne _))
    have mid : b = M a := by
      apply V.ext
      · exact head.symm
      · simp only [M]
        rw [head] at z
        linear_combination -z
    have kx := congrArg V.x k
    have kz := congrArg V.z k
    simp only [o,first,second,step,mid,M] at kx kz
    have xeq : c.x = a.x := by
      apply mul_left_cancel₀ (show (2:F) ≠ 0 from NeZero.ne _)
      have four : (4:F) ≠ 0 := by
        rw [show (4:F)=2*2 by ring]
        exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
      have eq := (mul_eq_zero.mp kx).resolve_left four
      linear_combination eq
    have eq := (div_eq_zero_iff.mp kz).resolve_right
      (mul_ne_zero (mul_ne_zero (NeZero.ne _) (NeZero.ne _)) (NeZero.ne _))
    rw [xeq] at eq
    field_simp [NeZero.ne (2:F)] at eq
    have tail : c = K a := by
      apply V.ext
      · exact xeq
      · simp only [K]
        apply mul_left_cancel₀ (NeZero.ne (3:F))
        linear_combination -eq
    exact ⟨a, by rw [mid,tail]; rfl⟩
  · rintro ⟨x,rfl⟩
    have p := period x
    exact ⟨p.1.1, by rw [p.1.2]; exact p.2.1.1⟩

def change (d b : V F → V F) (word : W F) : W F :=
  ⟨d word.a, b word.b, d word.c⟩

omit [NeZero (2:F)] in
theorem onto (x : V F) : ∃ y, E y = x := by
  refine ⟨⟨(7*x.x-2*x.z)/3,(-20*x.x+7*x.z)/3⟩,?_⟩
  ext <;> simp only [E] <;> field_simp [NeZero.ne (3:F)] <;> ring

theorem rotated (v : W F) :
    ((∃ u, survives u ∧ v = change id B u) ↔ ∃ x, v = Q x) ∧
    ((∃ u, survives u ∧ v = change E O u) ↔ ∃ x, v = S x) := by
  constructor
  · constructor
    · rintro ⟨u,h,rfl⟩
      obtain ⟨x,rfl⟩ := (exact_plane u).mp h
      exact ⟨x, (registered x).1.symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨P x,(exact_plane _).mpr ⟨x,rfl⟩,(registered x).1⟩
  · constructor
    · rintro ⟨u,h,rfl⟩
      obtain ⟨x,rfl⟩ := (exact_plane u).mp h
      exact ⟨E x, (registered x).2.symm⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := onto x
      exact ⟨P y,(exact_plane _).mpr ⟨y,rfl⟩,(registered y).2⟩

end Carrier

/- SixSite -/
/- Six-site label calculation for the depth-two receiver.
   The gates are written as functions on columns with two field entries per
   site. The only output sites retained by receiver are 2, 3 and 4.
   This file concerns labels only. The operator realization is separate. -/
namespace SixSite
open Triangle Carrier

variable {F : Type*} [Field F] [NeZero (2 : F)] [NeZero (3 : F)]

structure Sites (F : Type*) where
  s0 : V F
  s1 : V F
  s2 : V F
  s3 : V F
  s4 : V F
  s5 : V F

def sender (x : W F) : Sites F := ⟨x.a, x.b, x.c, o, o, o⟩
def receiver (y : W F) : Sites F := ⟨o, o, y.a, y.b, y.c, o⟩
def readout (v : Sites F) : W F := ⟨v.s2, v.s3, v.s4⟩

def evenBonds (g : G F) (v : Sites F) : Sites F :=
  ⟨g.l v.s0 v.s1, g.r v.s0 v.s1, g.l v.s2 v.s3,
   g.r v.s2 v.s3, g.l v.s4 v.s5, g.r v.s4 v.s5⟩

def oddBonds (g : G F) (v : Sites F) : Sites F :=
  ⟨v.s0, g.l v.s1 v.s2, g.r v.s1 v.s2, g.l v.s3 v.s4, g.r v.s3 v.s4, v.s5⟩

def anchor (v : Sites F) := oddBonds second (evenBonds first v)

omit [NeZero (2 : F)] [NeZero (3 : F)] in
theorem sender_step (v : W F) :
    anchor (sender v) =
      ⟨first.l v.a v.b,
       second.l (step first v).a (step first v).b,
       (step second (step first v)).a,
       (step second (step first v)).b,
       (step second (step first v)).c, o⟩ := by
  have hl : first.l (o : V F) o = o := by simp [first, o]
  have hr : first.r (o : V F) o = o := by simp [first, o]
  simp only [anchor, oddBonds, evenBonds, sender, step, hl, hr]

theorem anchor_iff (x y : W F) :
    anchor (sender x) = receiver y ↔ ∃ t, x = P t ∧ y = phase2 t := by
  rw [sender_step]
  constructor
  · intro h
    have h0 : clean first x := congrArg Sites.s0 h
    have h1 : clean second (step first x) := congrArg Sites.s1 h
    have hout : step second (step first x) = y := congrArg readout h
    obtain ⟨t, ht⟩ := (exact_plane x).mp ⟨h0, h1⟩
    rw [ht, (period t).1.2, (period t).2.1.2] at hout
    exact ⟨t, ht, hout.symm⟩
  · rintro ⟨t, rfl, rfl⟩
    obtain ⟨⟨ha, hb⟩, ⟨hc, hd⟩, _⟩ := period t
    unfold clean at ha hc
    rw [ha, hb, hc, hd]; rfl

inductive History
  | zero
  | one
  | two

def even (h : History) : V F → V F :=
  match h with
  | .zero => id
  | .one => id
  | .two => E

def odd (h : History) : V F → V F :=
  match h with
  | .zero => id
  | .one => B
  | .two => O

def unEven (h : History) (u : V F) : V F :=
  match h with
  | .zero => u
  | .one => u
  | .two => ⟨(7*u.x - 2*u.z)/3, (-20*u.x + 7*u.z)/3⟩

def unOdd (h : History) (u : V F) : V F :=
  match h with
  | .zero => u
  | .one => ⟨u.x + u.z/3, u.z⟩
  | .two => ⟨-13*u.x/3 + (8*u.z/3)/3, -32*u.x + 19*u.z/3⟩

omit [NeZero (2 : F)] in
theorem rotation_inverse (h : History) (u : V F) :
    even h (unEven h u) = u ∧ odd h (unOdd h u) = u ∧
    unEven h (even h u) = u ∧ unOdd h (odd h u) = u := by
  rcases u with ⟨x, z⟩
  cases h <;> simp only [even, odd, unEven, unOdd, E, O, B, id, V.mk.injEq]
  all_goals repeat' first | constructor | rfl
  all_goals field_simp [NeZero.ne (3 : F)]; ring

def frame (h : History) (x : W F) := change (even h) (odd h) x
def unframe (h : History) (x : W F) := change (unEven h) (unOdd h) x

omit [NeZero (2 : F)] in
theorem frame_inverse (h : History) (x : W F) :
    frame h (unframe h x) = x ∧ unframe h (frame h x) = x := by
  rcases x with ⟨a, b, c⟩
  simp only [frame, unframe, change, (rotation_inverse h a).1,
    (rotation_inverse h b).2.1, (rotation_inverse h c).1,
    (rotation_inverse h a).2.2.1, (rotation_inverse h b).2.2.2,
    (rotation_inverse h c).2.2.1, and_self]

def plane (h : History) : V F → W F :=
  match h with
  | .zero => P
  | .one => Q
  | .two => S

omit [NeZero (2 : F)] in
theorem plane_eq (h : History) (t : V F) : frame h (P t) = plane h (even h t) := by
  cases h with
  | zero => rfl
  | one => exact (registered t).1.symm
  | two => exact (registered t).2.symm

def rotate (a b : V F → V F) (v : Sites F) : Sites F :=
  ⟨a v.s0, b v.s1, a v.s2, b v.s3, a v.s4, b v.s5⟩

/-- Three copies of L0 diag(E⁻¹,O⁻¹), then two copies of L1. -/
def circuit (h : History) (v : Sites F) : Sites F :=
  anchor (rotate (unEven h) (unOdd h) v)

omit [NeZero (2 : F)] [NeZero (3 : F)] in
theorem circuit_sender (h : History) (x : W F) :
    circuit h (sender x) = anchor (sender (unframe h x)) := by
  have he : unEven h (o : V F) = o := by cases h <;> simp [unEven, o]
  have ho : unOdd h (o : V F) = o := by cases h <;> simp [unOdd, o]
  simp only [circuit, rotate, unframe, change, sender, he, ho]

/-- Gᵢ s x = r y exactly when x = Fᵢ P t and y = C t for a unique t. -/
theorem exact_forward (h : History) (x y : W F) :
    circuit h (sender x) = receiver y ↔
      ∃! t, x = frame h (P t) ∧ y = phase2 t := by
  rw [circuit_sender, anchor_iff]
  constructor
  · rintro ⟨t, hx, hy⟩
    have he := congrArg (frame h) hx
    rw [(frame_inverse h x).1] at he
    refine ⟨t, ⟨he, hy⟩, ?_⟩
    rintro u ⟨hu, _⟩
    have eq := congrArg (unframe h) (hu.symm.trans he)
    rw [(frame_inverse h (P u)).2, (frame_inverse h (P t)).2] at eq
    exact congrArg W.a eq
  · rintro ⟨t, ⟨rfl, rfl⟩, _⟩
    exact ⟨t, (frame_inverse h (P t)).2, rfl⟩

/-- Registered input Vᵢ u reaches C Eᵢ⁻¹ u. -/
theorem transported (h : History) (u : V F) :
    circuit h (sender (plane h u)) = receiver (phase2 (unEven h u)) := by
  have hv := plane_eq h (unEven h u)
  rw [(rotation_inverse h u).1] at hv
  rw [← hv, circuit_sender, (frame_inverse h (P (unEven h u))).2]
  exact (anchor_iff _ _).mpr ⟨unEven h u, rfl, rfl⟩

/- Explicit reverse bonds. No inverse-circuit premise is needed. -/
def reverseFirst : G F :=
  ⟨fun x y => ⟨-3*x.x/(2*2) - y.x/2, -9*x.x/2 - 2*x.z + y.z⟩,
   fun x y => ⟨-x.x/(2*2) - y.x/2, 9*x.x/2 + 2*x.z - 3*y.z⟩⟩

def reverseSecond : G F :=
  ⟨fun x y => ⟨3*x.x/(2*2*2) - y.x/2, -9*x.x/(2*2*2) + 4*x.z + y.z⟩,
   fun x y => ⟨x.x/(2*2*2) - y.x/2, 9*x.x/(2*2*2) - 4*x.z - 3*y.z⟩⟩

def Cancels (g k : G F) := ∀ x y,
  g.l (k.l x y) (k.r x y) = x ∧ g.r (k.l x y) (k.r x y) = y

omit [NeZero (3 : F)] in
theorem first_inverse :
    Cancels (reverseFirst (F:=F)) first ∧ Cancels first (reverseFirst (F:=F)) := by
  unfold Cancels
  constructor <;> intro x y <;> rcases x with ⟨a, b⟩ <;> rcases y with ⟨c, d⟩ <;>
    simp only [first, reverseFirst, V.mk.injEq]
  all_goals repeat' first | constructor | rfl
  all_goals field_simp [NeZero.ne (2 : F)]; ring

omit [NeZero (3 : F)] in
theorem second_inverse :
    Cancels (reverseSecond (F:=F)) second ∧ Cancels second (reverseSecond (F:=F)) := by
  unfold Cancels
  constructor <;> intro x y <;> rcases x with ⟨a, b⟩ <;> rcases y with ⟨c, d⟩ <;>
    simp only [second, reverseSecond, V.mk.injEq]
  all_goals repeat' first | constructor | rfl
  all_goals field_simp [NeZero.ne (2 : F)]; ring

theorem even_cancel {A : Type*} {g k : G A} (h : Cancels g k) (v : Sites A) :
    evenBonds g (evenBonds k v) = v := by
  rcases v with ⟨a, b, c, d, m, n⟩
  simp only [evenBonds, (h a b).1, (h a b).2, (h c d).1, (h c d).2, (h m n).1, (h m n).2]

theorem odd_cancel {A : Type*} {g k : G A} (h : Cancels g k) (v : Sites A) :
    oddBonds g (oddBonds k v) = v := by
  rcases v with ⟨a, b, c, d, m, n⟩
  simp only [oddBonds, (h b c).1, (h b c).2, (h d m).1, (h d m).2]

omit [NeZero (2 : F)] in
theorem rotate_cancel (h : History) (v : Sites F) :
    rotate (even h) (odd h) (rotate (unEven h) (unOdd h) v) = v ∧
    rotate (unEven h) (unOdd h) (rotate (even h) (odd h) v) = v := by
  rcases v with ⟨a, b, c, d, m, n⟩
  simp only [rotate, (rotation_inverse h a).1, (rotation_inverse h b).2.1,
    (rotation_inverse h c).1, (rotation_inverse h d).2.1, (rotation_inverse h m).1,
    (rotation_inverse h n).2.1, (rotation_inverse h a).2.2.1,
    (rotation_inverse h b).2.2.2, (rotation_inverse h c).2.2.1,
    (rotation_inverse h d).2.2.2, (rotation_inverse h m).2.2.1,
    (rotation_inverse h n).2.2.2, and_self]

def pullback (h : History) (v : Sites F) : Sites F :=
  rotate (even h) (odd h) (evenBonds reverseFirst (oddBonds reverseSecond v))

theorem gate_inverse (h : History) (v : Sites F) :
    pullback h (circuit h v) = v ∧ circuit h (pullback h v) = v := by
  constructor
  · unfold pullback circuit anchor
    rw [odd_cancel (second_inverse (F:=F)).1, even_cancel (first_inverse (F:=F)).1, (rotate_cancel h v).1]
  · unfold pullback circuit anchor
    rw [(rotate_cancel h _).2, even_cancel (first_inverse (F:=F)).2, odd_cancel (second_inverse (F:=F)).2]

theorem exact_backward (h : History) (x y : W F) :
    pullback h (receiver y) = sender x ↔
      ∃! t, x = frame h (P t) ∧ y = phase2 t := by
  rw [← exact_forward h x y]
  constructor
  · intro he
    rw [← he, (gate_inverse h (receiver y)).2]
  · intro he
    rw [← he, (gate_inverse h (sender x)).1]

theorem matched_pullback (h : History) (u : V F) :
    pullback h (receiver (phase2 (unEven h u))) = sender (plane h u) := by
  rw [← transported h u, (gate_inverse h _).1]

/-- A receiver label outside im C has a nonzero exterior input label. -/
theorem forced_leak (h : History) (y : W F) (outside : ¬ ∃ t, y = phase2 t) :
    ¬ ((pullback h (receiver y)).s3 = o ∧ (pullback h (receiver y)).s4 = o ∧
       (pullback h (receiver y)).s5 = o) := by
  generalize he : pullback h (receiver y) = v
  rcases v with ⟨a, b, c, d, m, n⟩
  change ¬ (d = o ∧ m = o ∧ n = o)
  rintro ⟨rfl, rfl, rfl⟩
  obtain ⟨t, ⟨_, hy⟩, _⟩ := (exact_backward h ⟨a, b, c⟩ y).mp he
  exact outside ⟨t, hy⟩

end SixSite

/- Registered -/
/- An application to any list of the three printed histories, allowing
   repetitions. The hypotheses concern the full-space Weyl representation,
   gate covariance and frame conventions. The label split, transition
   maps, consistency test and quantifier over Kraus families are derived. -/
noncomputable section
namespace Registered
open Factor SixSite Triangle Carrier
open scoped Matrix

variable {K : Type} [Field K] [NeZero (2 : K)] [NeZero (3 : K)]

def vec (v : K × K) : V K := ⟨v.1,v.2⟩
def src (i : History) (v : K × K) := plane i (vec v)
def dst (i : History) (v : K × K) := phase2 (unEven i (vec v))
def nil3 : W K := ⟨o,o,o⟩

def join : (W K × W K) ≃ Sites K where
  toFun v := ⟨v.1.a,v.1.b,v.1.c,v.2.a,v.2.b,v.2.c⟩
  invFun v := (⟨v.s0,v.s1,v.s2⟩,⟨v.s3,v.s4,v.s5⟩)
  left_inv := by intro v; rfl
  right_inv := by intro v; rfl

def full (i : History) : (W K × W K) ≃ Sites K :=
  join.trans {
    toFun := SixSite.circuit i
    invFun := pullback i
    left_inv := fun v => (gate_inverse i v).1
    right_inv := fun v => (gate_inverse i v).2 }

theorem labels (i : History) (q y : W K) :
    full i (q,nil3) = receiver y ↔ ∃ u, q = src i u ∧ y = dst i u := by
  change SixSite.circuit i (sender q) = receiver y ↔ _
  constructor
  · intro h
    obtain ⟨t,⟨hq,hy⟩,_⟩ := (exact_forward i q y).mp h
    let u := even i t
    refine ⟨(u.x,u.z),hq.trans (plane_eq i t),?_⟩
    change y = phase2 (unEven i (even i t))
    rw [(rotation_inverse i t).2.2.1, hy]
  · rintro ⟨u,rfl,rfl⟩
    exact transported i (vec u)

def mat (a b c d : K) : (K × K) →ₗ[K] (K × K) where
  toFun v := (a*v.1+b*v.2,c*v.1+d*v.2)
  map_add' := by intro x y; apply Prod.ext <;> simp <;> ring
  map_smul' := by intro r x; apply Prod.ext <;> simp <;> ring

def gain : History → History → (K × K) →ₗ[K] (K × K)
  | .zero,.one => mat 1 (-3/2) 0 1
  | .one,.zero => mat 1 (3/2) 0 1
  | .zero,.two => mat (-1) 1 (-4) 3
  | .two,.zero => mat 3 (-1) 4 (-1)
  | .one,.two => mat 5 (-7/2) (-4) 3
  | .two,.one => mat 3 (7/2) 4 5
  | _,_ => LinearMap.id

omit [NeZero (2 : K)] [NeZero (3 : K)] in
theorem diag (i : History) (x : K × K) : gain i i x = x := by
  cases i <;> rfl

omit [NeZero (3 : K)] in
theorem pairing (i j : History) (x y : K × K) :
    area (src i x) (src j y) = 2 * w (vec x) (vec (gain i j y)) := by
  cases i <;> cases j <;>
    simp [src,plane,P,Q,S,M,Triangle.K,area,w,vec,gain,mat] <;>
    (try field_simp [NeZero.ne (2 : K)]) <;> ring

omit [NeZero (3 : K)] in
theorem inverse (i j : History) (x : K × K) :
    gain i j (gain j i x) = x := by
  cases i <;> cases j <;> apply Prod.ext <;> simp [gain,mat] <;>
    (try field_simp [NeZero.ne (2 : K)]) <;> ring

theorem cover (a b c : History) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (u : History) : u = a ∨ u = b ∨ u = c := by
  cases a <;> cases b <;> cases c <;> cases u <;> simp_all

theorem consistency {H : Type} (h : H → History) :
    GainRank.Closes (fun i j => gain (K:=K) (h i) (h j)) ↔
      ¬ Function.Surjective h := by
  classical
  constructor
  · intro eq onto
    obtain ⟨a,ha⟩ := onto .zero
    obtain ⟨b,hb⟩ := onto .one
    obtain ⟨c,hc⟩ := onto .two
    have bad : gain (h a) (h b) (gain (h b) (h c) ((1 : K),0)) =
        gain (h a) (h c) ((1 : K),0) := eq a b c (1,0)
    rw [ha,hb,hc] at bad
    have defect12 : (gain .zero .one (gain .one .two ((1 : K),0))).1 -
        (gain .zero .two ((1 : K),0)).1 = 12 := by
      simp [gain,mat]; (try field_simp [NeZero.ne (2 : K)]); ring
    have ne : (12 : K) ≠ 0 := by
      rw [show (12 : K) = 3*2*2 by ring]
      exact mul_ne_zero (mul_ne_zero (NeZero.ne _) (NeZero.ne _)) (NeZero.ne _)
    rw [bad,sub_self] at defect12
    exact ne defect12.symm
  · intro small i j k x
    change gain (h i) (h j) (gain (h j) (h k) x) = gain (h i) (h k) x
    by_cases a : h i = h j
    · rw [a,diag]
    by_cases b : h j = h k
    · rw [b,diag]
    by_cases c : h i = h k
    · rw [c,inverse,diag]
    exfalso
    apply small
    intro u
    rcases cover _ _ _ a b c u with t|t|t
    · exact ⟨i,t.symm⟩
    · exact ⟨j,t.symm⟩
    · exact ⟨k,t.symm⟩


variable [Fintype K] [DecidableEq K]
  {H I O E F G T : Type} [Fintype H] [Nonempty H]
  [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype O] [DecidableEq O] [Nonempty O]
  [Fintype E] [DecidableEq E] [Nonempty E]
  [Fintype F] [DecidableEq F]
  [Fintype G] [DecidableEq G] [Fintype T] [DecidableEq T]
  [Fintype (Triangle.W K)] {b : Pairing K}

/-- Conditional application. The global covariance hypothesis now uses the
    actual six-site permutation of labels, with no premise about the set of
    survivors, leakage, joint rank, consistency, or existence of a code.
    For the physical instantiation take mu(t) = ζ^(-t). -/
theorem registered_iff
    (h : H → History)
    (S₀ : Port I G E) (U : H → Matrix T G ℂ) (R₀ : Port O T F)
    (A : H → Weyl I b) (Q₀ : H → Weyl O b)
    (V₀ : Frame O (Triangle.W K)) (B₀ : Frame E (Triangle.W K))
    (base : B₀.Y nil3 = 1) (origin : ∀ a, B₀.f a nil3 = 1)
    (dI : Triangle.W K → Matrix I I ℂ)
    (dG : Triangle.W K × Triangle.W K → Matrix G G ℂ)
    (dT : Sites K → Matrix T T ℂ)
    (lam : H → Triangle.W K × Triangle.W K → ℂ) (alpha : K × K → ℂ)
    (nz : ∀ i w, lam i w ≠ 0) (an : ∀ x, alpha x ≠ 0)
    (iso : ∀ i, (U i)ᴴ * U i = 1)
    (blocks : ∀ v a c, S₀.T a * dG v * (S₀.T c)ᴴ = B₀.Y v.2 a c • dI v.1)
    (embed : ∀ y, R₀.lift (V₀.Y y) = dT (receiver y))
    (cov : ∀ i v, U i * dG v * (U i)ᴴ = lam i v • dT (full (h i) v))
    (input : ∀ i x, (A i).word x = alpha x • dI (src (h i) x))
    (output : ∀ i x, (Q₀ i).word x =
       (alpha x * lam i (src (h i) x,nil3)) • V₀.Y (dst (h i) x))
    (mu : K → ℂ) (inj : Function.Injective mu) (mn : ∀ t, mu t ≠ 0)
    (comm : ∀ a c, dI a * dI c = mu (area a c) • (dI c * dI a)) :
    RawPerfect (D:=K) (fun i => Factor.circuit S₀ (U i) R₀) ↔
      ¬ Function.Surjective h := by
  let f : (K × K) → (K × K) → ℂ := fun x y => mu (2 * w (vec x) (vec y))
  let m := fun i j => gain (K:=K) (h i) (h j)
  have trk (i : H) : Tracks S₀ (U i) R₀ (A i) (Q₀ i) V₀ :=
    tracks_of_covariance S₀ (U i) R₀ (A i) (Q₀ i) V₀ B₀ nil3 base origin
      dI dG dT (full (h i)) receiver (src (h i)) (dst (h i)) (lam i)
      alpha (nz i) an (iso i) blocks embed (cov i) (labels (h i)) (input i) (output i)
  have dd : ∀ i x, m i i x = x := fun i => diag (h i)
  have sep (x y : K × K) (e : ∀ z, f z x = f z y) : x = y := by
    have l := inj (e (0,1))
    have r := inj (e (1,0))
    apply Prod.ext
    · simpa [vec,w] using mul_left_cancel₀ (NeZero.ne (2:K)) l
    · simpa [vec,w] using mul_left_cancel₀ (NeZero.ne (2:K)) r
  have ph (i j : H) (x y : K × K) :
      (A i).word x * (A j).word y =
        f x (m i j y) • ((A j).word y * (A i).word x) := by
    simp only [input, Matrix.smul_mul, Matrix.mul_smul]
    rw [comm (src (h i) x) (src (h j) y), pairing]
    simp only [f, m, smul_smul, mul_assoc, mul_left_comm, mul_comm]
  exact (Factor.weyl_iff S₀ U R₀ A Q₀ (fun _ => V₀) trk m f dd
    (fun _ _ => mn _) sep ph).trans ((GainRank.rank_iff m dd).trans (consistency h))

end Registered
end

/- History -/
namespace QW01

def history (i : Fin 3) : SixSite.History := ![.zero,.one,.two] i

theorem history_onto : Function.Surjective history := by
  intro h
  cases h with
  | zero => exact ⟨0, rfl⟩
  | one => exact ⟨1, rfl⟩
  | two => exact ⟨2, rfl⟩

end QW01

/- Finish -/
/- Restrict the algebra law to the allowed pair, then reuse its single code
   for all lifts of both histories, with the decoder selected afterwards. -/
noncomputable section
namespace QW01

variable {p : ℕ} [Fact p.Prime]
  {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  {P : Fin 3 → Factor.Port (Site p) (Three p) B}
  {Y : Fin 3 → Word p → Matrix (Three p) (Three p) ℂ}
  {f : Word p → Word p → ℂ}

private theorem ne_two_for_gain (hp : 5 ≤ p) : NeZero (2 : Site p) := by
  refine ⟨fun e => ?_⟩
  have v : (2 : Site p).val = 2 := ZMod.val_ofNat_of_lt (show 2 < p by omega)
  rw [e, ZMod.val_zero] at v
  contradiction

private theorem ne_three_for_gain (hp : 5 ≤ p) : NeZero (3 : Site p) := by
  refine ⟨fun e => ?_⟩
  have v : (3 : Site p).val = 3 := ZMod.val_ofNat_of_lt (show 3 < p by omega)
  rw [e, ZMod.val_zero] at v
  contradiction

theorem pair_of_law [Nonempty B] (hp : 5 ≤ p)
    (law : Factor.Law P Y (fun i j x => Registered.gain (history i) (history j) x) f)
    (delivered : ∀ (i : Fin 3) (U : Gates p), valid i U →
      ∃ Q : Factor.Port (Site p) (Three p) C, ∀ X, pull U (Q.lift X) = (P i).lift X)
    (i j : Fin 3) :
    ∃ (m : ℕ) (E : Encoder p m), tp E ∧
      ∀ h : Fin 3, (h = i ∨ h = j) → ∀ U : Gates p, valid h U → recovers E U := by
  let := ne_two_for_gain hp
  let a : Bool → Fin 3 := fun b => if b then j else i
  have restrict : Factor.Law (fun b => P (a b)) (fun b => Y (a b))
      (fun b d x => Registered.gain (history (a b)) (history (a d)) x) f :=
    ⟨fun b => law.diagonal (a b), fun b => law.unit (a b), law.nz, law.sep,
      fun b d => law.phase (a b) (a d), fun b => law.algebra (a b)⟩
  have perfect : Factor.Perfect (fun b => P (a b)) := by
    apply restrict.exact.mpr
    intro b c d x
    cases b <;> cases c <;> cases d <;> simp only [Registered.diag, Registered.inverse]
  obtain ⟨m,E,et,works⟩ := perfect
  let H := {t : Bool × Gates p // valid (a t.1) t.2}
  choose Q q using fun t : H => delivered (a t.val.1) t.val.2 t.property
  let A := fun t : H => physical t.val.2
  let T := fun t : H => P (a t.val.1)
  have clean (t : H) : Factor.Delivered (A t) (T t) (Q t) := by
    intro X
    exact (physical_adj t.val.2 _).trans (q t X)
  have common : Factor.Perfect T := ⟨m,E,et,fun t => works t.val.1⟩
  obtain ⟨n,F,ft,rec⟩ := Factor.raw_sufficient T Q clean common
  refine ⟨n,F,ft,?_⟩
  intro h e U hu
  apply (physical_recovers F U).mpr
  rcases e with rfl | rfl
  · exact rec ⟨(false,U),hu⟩
  · exact rec ⟨(true,U),hu⟩

theorem triple_of_law (hp : 5 ≤ p)
    (law : Factor.Law P Y (fun i j x => Registered.gain (history i) (history j) x) f)
    (delivered : ∀ (i : Fin 3) (U : Gates p), valid i U →
      ∃ Q : Factor.Port (Site p) (Three p) C, ∀ X, pull U (Q.lift X) = (P i).lift X)
    (supported : ∀ (i : Fin 3) (U : Gates p), valid i U →
      ∀ X, pull U X ∈ LinearMap.range (P i).lift)
    (U : Fin 3 → Gates p) (hu : ∀ i, valid i (U i)) :
    ¬ ∃ (m : ℕ) (E : Encoder p m), tp E ∧ ∀ i : Fin 3, recovers E (U i) := by
  let := ne_two_for_gain hp
  let := ne_three_for_gain hp
  let A := fun i => physical (U i)
  have norm (i : Fin 3) : Factor.TP (A i) := by
    obtain ⟨Q,q⟩ := delivered i (U i) (hu i)
    have e : Q.lift 1 = 1 := (Factor.tp_one Q.T).mpr Q.tp
    have e' : (P i).lift 1 = 1 := (Factor.tp_one (P i).T).mpr (P i).tp
    rw [← Factor.tp_one]
    change Factor.adj (physical (U i)) 1 = 1
    rw [physical_adj, ← e, q, e', e]
  have bound (i : Fin 3) : Factor.Supported (A i) (P i) := by
    rintro _ ⟨X,rfl⟩
    change Factor.adj (physical (U i)) X ∈ _
    rw [physical_adj]
    exact supported i (U i) (hu i) X
  rintro ⟨m,E,et,rec⟩
  have ok : Factor.RawPerfect (D := Site p) A :=
    ⟨m,E,et,fun i => (physical_recovers E (U i)).mp (rec i)⟩
  obtain ⟨V,nz,t⟩ := Factor.raw_necessary P norm bound ok
  exact (Registered.consistency (K := Site p) history).mp
    (law.closes_of_branch nz t) history_onto

end QW01
end

/- Law3 -/
namespace QW01
variable {p : ℕ} [Fact p.Prime]

private def triLabel (a : Labels p) : Triangle.W (Site p) :=
  ⟨Registered.vec a.1, Registered.vec a.2.1, Registered.vec a.2.2⟩

private theorem plane_registered (i : Fin 3) (x : Word p) :
    triLabel (senderPlane i x) = Registered.src (history i) x := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hi with rfl|rfl|rfl <;> rfl

theorem sender_pairing (hp : 5 ≤ p) (i j : Fin 3) (x y : Word p) :
    om3 (senderPlane i x) (senderPlane j y) =
      2 * om x (Registered.gain (history i) (history j) y) := by
  let : NeZero (2 : Site p) := ⟨two_ne_word hp⟩
  change Triangle.area (triLabel (senderPlane i x)) (triLabel (senderPlane j y)) = _
  rw [plane_registered, plane_registered]
  exact Registered.pairing _ _ _ _

private theorem phase_separates (hp : 5 ≤ p) (x y : Word p)
    (h : ∀ z : Word p, root (-(2 * om z x)) = root (-(2 * om z y))) : x = y := by
  have e (z : Word p) : om z x = om z y :=
    mul_left_cancel₀ (two_ne_word hp) (neg_injective ((root_injective p) (h z)))
  refine Prod.ext ?_ ?_
  · simpa [om] using e (0,1)
  · simpa [om] using e (1,0)

theorem sender_law (hp : 5 ≤ p)
    (P : Fin 3 → Factor.Port (Site p) (Three p) (Factor.block (Site p) (Three p)))
    (hP : ∀ i x y, (P i).lift (Matrix.single x y 1) = (senderW hp i).unit x y) :
    Factor.Law P (fun i => (senderW hp i).word)
      (fun i j x => Registered.gain (history i) (history j) x)
      (fun x y => root (-(2 * om x y))) := by
  refine ⟨fun i => Registered.diag (history i), fun i => (senderW hp i).unitary,
    fun _ _ => Complex.exp_ne_zero _, phase_separates hp, ?_, ?_⟩
  · intro i j x y
    simp only [senderW_word, Matrix.smul_mul, Matrix.mul_smul]
    rw [word3_comm hp (senderPlane i x) (senderPlane j y), sender_pairing hp]
    simp only [smul_smul, mul_assoc, mul_left_comm, mul_comm]
  · intro i
    have : Nonempty (Factor.block (Site p) (Three p)) := Factor.block_nonempty (P i)
    exact (senderW hp i).algebra (P i) (hP i)

end QW01

/- PairEncoder -/
namespace QW01
end QW01

open QW01

theorem solution (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (i j : Fin 3) (hne : i ≠ j) :
    ∃ (m : ℕ) (E : Encoder p m), tp E ∧
      ∀ h : Fin 3, (h = i ∨ h = j) → ∀ U : Gates p, valid h U → recovers E U := by
  -- The construction also covers equal histories. Keep the original binder.
  have _ := hne
  choose P hP using fun i => (senderW hp i).make
  have law := sender_law hp P hP
  have coord (k : Fin 3) (V : Gates p) (hv : valid k V) :=
    delivery hp k V (P k) (hP k) (receiver_split p hp k V hv)
  have : Nonempty (Factor.block (Site p) (Three p)) := Factor.block_nonempty (P i)
  exact pair_of_law hp law (fun k V hv => (coord k V hv).1) i j
