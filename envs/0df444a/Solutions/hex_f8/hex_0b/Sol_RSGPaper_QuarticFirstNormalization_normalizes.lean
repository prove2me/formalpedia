-- Prove2me | solution 1 for RSGPaper.QuarticFirstNormalization.normalizes
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T17:47:14.142977+00:00
-- url     : https://prove2.me/submissions/ee3dd069-0bcd-4c2d-b157-96df5ca8faff

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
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

section

set_option autoImplicit false

namespace RSGPaper.BooleanMonomials

variable {k : ℕ}

def support (x : Cube k) : Finset (Fin k) := Finset.univ.filter fun i => x i = 1

def cubeEquiv (k : ℕ) : Finset (Fin k) ≃ Cube k where
  toFun := indicator
  invFun := support
  left_inv := by
    intro A
    ext i
    by_cases hi : i ∈ A <;> simp [support, indicator, hi]
  right_inv := by
    intro x
    funext i
    have binary : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
    rcases binary (x i) with no | yes
    · simp [indicator, support, no]
    · simp [indicator, support, yes]

theorem eval_sub (a b : Coefficients k) (x : Cube k) :
    eval (a - b) x = eval a x - eval b x := by
  simp [eval, sub_mul, Finset.sum_sub_distrib]

theorem coefficients_zero (coeff : Coefficients k) (evaluates : ∀ x, eval coeff x = 0) :
    ∀ A, coeff A = 0 := by
  classical
  have claim (n : ℕ) : ∀ A : Finset (Fin k), A.card = n → coeff A = 0 := by
    induction n using Nat.strongRecOn with
    | ind n smaller =>
      intro A nEq
      have zero := evaluates (indicator A)
      rw [eval_indicator] at zero
      rw [Finset.sum_eq_single A] at zero
      · exact zero
      · intro B takes different
        have subset : B ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp takes,different⟩
        have card : B.card < A.card := Finset.card_lt_card subset
        exact smaller B.card (nEq ▸ card) B rfl
      · intro fact
        exact (fact (Finset.mem_powerset.mpr (Finset.Subset.refl _))).elim
  intro A
  exact claim A.card A rfl

theorem eval_injective (k : ℕ) : Function.Injective (@eval k) := by
  intro a b equal
  have zero (x : Cube k) : eval (a - b) x = 0 := by rw [eval_sub, congrFun equal x, sub_self]
  funext A
  exact sub_eq_zero.mp (coefficients_zero (a - b) zero A)

theorem eval_bijective (k : ℕ) : Function.Bijective (@eval k) := by
  classical
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨eval_injective k, Fintype.card_congr (Equiv.arrowCongr (cubeEquiv k) (Equiv.refl Bit))⟩

noncomputable def coefficients (f : Cube k → Bit) : Coefficients k :=
  (Equiv.ofBijective (@eval k) (eval_bijective k)).symm f

@[simp] theorem eval_coefficients (f : Cube k → Bit) : eval (coefficients f) = f :=
  (Equiv.ofBijective (@eval k) (eval_bijective k)).apply_symm_apply f

@[simp] theorem coefficients_eval (f : Coefficients k) : coefficients (eval f) = f :=
  (Equiv.ofBijective (@eval k) (eval_bijective k)).symm_apply_apply f

theorem coefficient_flip (f : Cube k → Bit) (j : Fin k) :
    coefficients (fun x => f (flip j x) + f x) = derivative j (coefficients f) := by
  apply eval_injective k
  funext x
  rw [eval_coefficients, derivative_eval, eval_coefficients]

end RSGPaper.BooleanMonomials

end

section

set_option autoImplicit false

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

def Stable (f : Cube k → Cube k) : Prop :=
  ∀ a x, scalar a f x = scalar a f 0

theorem dot_single (j : Fin k) (v : Cube k) : dot (indicator {j}) v = v j := by
  rw [dot, Finset.sum_eq_single j]
  · simp [indicator]
  · intro i _ other
    simp [indicator, other]
  · simp

theorem scalar_single (f : Cube k → Cube k) (j : Fin k) (x : Cube k) :
    scalar (indicator {j}) f x = direction (indicator {j}) (fun y => f y j) x := by
  rw [scalar, dot_single]
  rfl

private def constantCoefficients (r : Bit) : Coefficients k := fun A => if A = ∅ then r else 0

private theorem eval_constant (r : Bit) : eval (constantCoefficients (k := k) r) = fun _ => r := by
  classical
  funext x
  rw [eval, Finset.sum_eq_single ∅]
  · simp [constantCoefficients, monomial]
  · intro A _ nonempty
    simp [constantCoefficients, nonempty]
  · simp

theorem coefficient_const (r : Bit) (A : Finset (Fin k)) (nonzero : A ≠ ∅) :
    coefficients (fun _ : Cube k => r) A = 0 := by
  rw [← eval_constant r, coefficients_eval]
  simp [constantCoefficients, nonzero]

theorem singleton_forces_zero (f : Cube k → Cube k) (stable : Stable f) (j : Fin k)
    (A : Finset (Fin k)) (nonempty : A ≠ ∅) (outside : j ∉ A) :
    coefficients (coordinate f j) (insert j A) = 0 := by
  have fixed : (fun x => (coordinate f j) (BooleanMonomials.flip j x) + (coordinate f j) x) =
      (fun _ : Cube k => scalar (indicator {j}) f 0) := by
    funext x
    rw [← show scalar (indicator {j}) f x = coordinate f j (BooleanMonomials.flip j x) + coordinate f j x
      from scalar_single f j x]
    exact stable _ _
  have target := coefficient_const (scalar (indicator {j}) f 0) A nonempty
  rw [← fixed, coefficient_flip] at target
  simpa [derivative,outside] using target

theorem no_diagonal_coefficient (f : Cube k → Cube k) (stable : Stable f) (j : Fin k)
    (A : Finset (Fin k)) (large : 2 ≤ A.card) (inside : j ∈ A) :
    coefficients (coordinate f j) A = 0 := by
  have length := Finset.card_erase_add_one inside
  have nonempty : A.erase j ≠ ∅ := by
    intro h
    rw [h, Finset.card_empty] at length
    omega
  have zero := singleton_forces_zero f stable j (A.erase j) nonempty (Finset.notMem_erase j A)
  rwa [Finset.insert_erase inside] at zero

theorem eval_add (a b : Coefficients k) (x : Cube k) :
    eval (a+b) x = eval a x + eval b x := by simp [eval, add_mul, Finset.sum_add_distrib]

theorem coefficients_add (f g : Cube k → Bit) :
    coefficients (f+g) = coefficients f + coefficients g := by
  apply eval_injective k
  funext x
  rw [eval_coefficients, eval_add, eval_coefficients, eval_coefficients]
  rfl

theorem scalar_add_coords (a : Cube k) (f g : Cube k → Bit) :
    direction a (f+g) = direction a f + direction a g := by
  funext x
  change f (x+a) + g (x+a) + (f x + g x) = (f (x+a) + f x) + (g (x+a) + g x)
  abel

theorem joined_directions (a b : Cube k) (f : Cube k → Bit) :
    direction (a+b) f = direction a f + direction b f + direction a (direction b f) := by
  have twice : ∀ v : Bit, v + v = 0 := by decide
  funext x
  have reorder : x + a + b = x + (a+b) := add_assoc x a b
  change f (x+(a+b)) + f x = (f (x+a) + f x) + (f (x+b) + f x) +
    ((f ((x+a)+b) + f (x+a)) + (f (x+b) + f x))
  rw [reorder]
  calc
    _ = f (x+(a+b)) + f x + (f (x+a) + f (x+a)) + (f (x+b) + f (x+b)) + (f x + f x) := by
      rw [twice,twice,twice,add_zero,add_zero,add_zero]
    _ = _ := by abel

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

abbrev partialDirection (i : Fin k) (g : Cube k → Bit) : Cube k → Bit := direction (e i) g
noncomputable abbrev C (f : Cube k → Cube k) (i : Fin k) := coefficients (coordinate f i)

theorem indicator_insert (i : Fin k) {A : Finset (Fin k)} (outside : i ∉ A) :
    indicator (insert i A) = e i + indicator A := by
  funext j
  by_cases same : j = i
  · subst j
    simp [indicator, outside]
  · simp [indicator, same]

theorem scalar_on (A : Finset (Fin k)) (f : Cube k → Cube k) :
    (fun x => scalar (indicator A) f x) =
      ∑ i ∈ A, direction (indicator A) (coordinate f i) := by
  classical
  funext x
  simp only [scalar, dot, indicator, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
    Finset.sum_apply, Pi.add_apply, coordinate, direction]
  congr 1
  ext i
  simp

theorem coeff_scalar_zero (A T : Finset (Fin k)) (f : Cube k → Cube k)
    (stable : Stable f) (nonempty : T ≠ ∅) :
    coefficients (fun x => scalar (indicator A) f x) T = 0 := by
  rw [show (fun x => scalar (indicator A) f x) = (fun _ => scalar (indicator A) f 0)
    from funext (stable (indicator A))]
  exact coefficient_const _ T nonempty

theorem coeff_partial (i : Fin k) (g : Cube k → Bit) (A : Finset (Fin k)) :
    coefficients (partialDirection i g) A = if i ∈ A then 0 else coefficients g (insert i A) := by
  exact congrFun (coefficient_flip g i) A

theorem coeff_double (i j : Fin k) (g : Cube k → Bit) (A : Finset (Fin k))
    (outsideI : i ∉ A) (outsideJ : j ∉ A) (distinct : j ≠ i) :
    coefficients (partialDirection i (partialDirection j g)) A = coefficients g (insert j (insert i A)) := by
  rw [coeff_partial, if_neg outsideI, coeff_partial]
  simp [Finset.mem_insert, distinct, outsideJ]

private theorem pair_scalar (f : Cube k → Cube k) (i j : Fin k) (ij : i ≠ j) :
    (fun x => scalar (indicator {i,j}) f x) =
      direction (e i + e j) (coordinate f i) + direction (e i + e j) (coordinate f j) := by
  rw [scalar_on, Finset.sum_insert (by simpa using ij), Finset.sum_singleton,
    indicator_insert i (by simpa using ij)]

theorem pair_coefficients (f : Cube k → Cube k) (stable : Stable f)
    (i j : Fin k) (ij : i ≠ j) (A : Finset (Fin k)) (nonempty : A ≠ ∅)
    (outsideI : i ∉ A) (outsideJ : j ∉ A) :
    C f i (insert j A) = C f j (insert i A) := by
  have h := coeff_scalar_zero {i,j} A f stable nonempty
  rw [pair_scalar f i j ij, joined_directions, joined_directions] at h
  simp only [coefficients_add, Pi.add_apply, coeff_partial i (coordinate f _) A,
    coeff_partial j (coordinate f _) A, if_neg outsideI, if_neg outsideJ,
    coeff_double i j _ A outsideI outsideJ (Ne.symm ij)] at h
  change C f i (insert i A) + C f i (insert j A) + C f i (insert j (insert i A)) +
    (C f j (insert i A) + C f j (insert j A) + C f j (insert j (insert i A))) = 0 at h
  have diag (l : Fin k) (T : Finset (Fin k)) (small : A ⊆ T) (inside : l ∈ T) (out : l ∉ A) :
      C f l T = 0 := by
    apply no_diagonal_coefficient f stable l T _ inside
    have card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨small, fun eq => out (eq ▸ inside)⟩)
    have positive := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr nonempty)
    omega
  rw [diag i _ (Finset.subset_insert _ _) (Finset.mem_insert_self _ _) outsideI,
    diag j _ (Finset.subset_insert _ _) (Finset.mem_insert_self _ _) outsideJ,
    diag i _ ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) outsideI,
    diag j _ ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
      (Finset.mem_insert_self _ _) outsideJ, zero_add, add_zero, add_zero, add_zero] at h
  have z : ∀ a b : Bit, a+b = 0 → a=b := by decide
  exact z _ _ h

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

private theorem diag (f : Cube k → Cube k) (stable : Stable f)
    {i : Fin k} {A T : Finset (Fin k)} (nonempty : A ≠ ∅)
    (subset : A ⊆ T) (inside : i ∈ T) (outside : i ∉ A) : C f i T = 0 := by
  apply no_diagonal_coefficient f stable i T _ inside
  have card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset,fun eq => outside (eq ▸ inside)⟩)
  have positive := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr nonempty)
  omega

private theorem one_contribution (f : Cube k → Cube k) (stable : Stable f)
    (i j l : Fin k) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (A : Finset (Fin k)) (nonempty : A ≠ ∅) (iA : i ∉ A) (jA : j ∉ A) (lA : l ∉ A) :
    coefficients (direction (indicator {i,j,l}) (coordinate f i)) A =
      C f i (insert j A) + C f i (insert l A) + C f i (insert l (insert j A)) := by
  have pairOutside : i ∉ ({j,l} : Finset (Fin k)) := by simp [ij,il]
  have singleOutside : j ∉ ({l} : Finset (Fin k)) := by simpa
  rw [indicator_insert i pairOutside, indicator_insert j singleOutside,
    joined_directions (e i) (e j + e l), joined_directions (e j) (e l),
    scalar_add_coords, scalar_add_coords]
  simp only [coefficients_add, Pi.add_apply, coeff_partial i (coordinate f i) A,
    coeff_partial j (coordinate f i) A, coeff_partial l (coordinate f i) A,
    if_neg iA, if_neg jA, if_neg lA,
    coeff_double i j _ A iA jA (Ne.symm ij),
    coeff_double i l _ A iA lA (Ne.symm il),
    coeff_double j l _ A jA lA (Ne.symm jl)]
  rw [coeff_partial l (coordinate f i) (insert j (insert i A))]
  have lOut : l ∉ insert j (insert i A) := by simp [Ne.symm jl, Ne.symm il, lA]
  rw [if_neg lOut]
  change C f i (insert i A) +
      (C f i (insert j A) + C f i (insert l A) + C f i (insert l (insert j A))) +
      (C f i (insert j (insert i A)) + C f i (insert l (insert i A)) +
        C f i (insert l (insert j (insert i A)))) = _
  have follows (T : Finset (Fin k)) (sub : A ⊆ T) (inside : i ∈ T) := diag f stable nonempty sub inside iA
  have ii : i ∈ insert i A := Finset.mem_insert_self _ _
  have sub : A ⊆ insert i A := Finset.subset_insert _ _
  rw [follows _ sub ii,
    follows _ (sub.trans (Finset.subset_insert _ _)) (Finset.mem_insert_of_mem ii),
    follows _ (sub.trans (Finset.subset_insert _ _)) (Finset.mem_insert_of_mem ii),
    follows _ ((sub.trans (Finset.subset_insert _ _)).trans (Finset.subset_insert _ _))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ii))]
  abel

theorem triple_vanish (f : Cube k → Cube k) (stable : Stable f)
    (i j l : Fin k) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (A : Finset (Fin k)) (nonempty : A ≠ ∅) (iA : i ∉ A) (jA : j ∉ A) (lA : l ∉ A) :
    C f i (insert l (insert j A)) = 0 := by
  have h := coeff_scalar_zero {i,j,l} A f stable nonempty
  have pairOutside : i ∉ ({j,l} : Finset (Fin k)) := by simp [ij,il]
  have singleOutside : j ∉ ({l} : Finset (Fin k)) := by simpa
  rw [scalar_on, Finset.sum_insert pairOutside, Finset.sum_insert singleOutside, Finset.sum_singleton] at h
  simp only [coefficients_add, Pi.add_apply] at h
  have sameJ : ({i,j,l} : Finset (Fin k)) = {j,i,l} := by ext x; simp only [Finset.mem_insert]; tauto
  have sameL : ({i,j,l} : Finset (Fin k)) = {l,i,j} := by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hj := one_contribution f stable j i l (Ne.symm ij) jl il A nonempty jA iA lA
  have hl := one_contribution f stable l i j (Ne.symm il) (Ne.symm jl) ij A nonempty lA iA jA
  rw [← sameJ] at hj
  rw [← sameL] at hl
  rw [one_contribution f stable i j l ij il jl A nonempty iA jA lA, hj, hl] at h
  have ij₁ := pair_coefficients f stable i j ij A nonempty iA jA
  have il₁ := pair_coefficients f stable i l il A nonempty iA lA
  have jl₁ := pair_coefficients f stable j l jl A nonempty jA lA
  have ij₂ := pair_coefficients f stable i j ij (insert l A) (by simp)
    (by simp [il,iA]) (by simp [jl,jA])
  have il₂ := pair_coefficients f stable i l il (insert j A) (by simp)
    (by simp [ij,iA]) (by simp [Ne.symm jl,lA])
  rw [Finset.insert_comm j l A, Finset.insert_comm i l A] at ij₂
  rw [Finset.insert_comm i j A] at il₂
  rw [← ij₁, ← il₁, ← jl₁, ← ij₂, ← il₂] at h
  have twice : ∀ x : Bit, x+x = 0 := by decide
  have reordered :
      (C f i (insert j A) + C f i (insert l A) + C f i (insert l (insert j A))) +
        ((C f i (insert j A) + C f j (insert l A) + C f i (insert l (insert j A))) +
          (C f i (insert l A) + C f j (insert l A) + C f i (insert l (insert j A)))) =
      (C f i (insert j A) + C f i (insert j A)) +
        (C f i (insert l A) + C f i (insert l A)) +
        (C f j (insert l A) + C f j (insert l A)) +
        (C f i (insert l (insert j A)) + C f i (insert l (insert j A))) +
        C f i (insert l (insert j A)) := by abel
  rw [reordered] at h
  simpa only [twice, zero_add, add_zero] using h

theorem degree_at_most_two (f : Cube k → Cube k) (stable : Stable f)
    (i : Fin k) (T : Finset (Fin k)) (large : 3 ≤ T.card) : C f i T = 0 := by
  by_cases inside : i ∈ T
  · exact no_diagonal_coefficient f stable i T (by omega) inside
  · obtain ⟨j,jT,l,lT,jl⟩ := Finset.one_lt_card.mp (show 1 < T.card by omega)
    have lT' : l ∈ T.erase j := Finset.mem_erase.mpr ⟨Ne.symm jl,lT⟩
    let A := (T.erase j).erase l
    have jA : j ∉ A := fun h => Finset.notMem_erase _ _ (Finset.mem_erase.mp h).2
    have iA : i ∉ A := fun h => inside (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
    have lA : l ∉ A := Finset.notMem_erase _ _
    have lengths := Finset.card_erase_add_one jT
    have more := Finset.card_erase_add_one lT'
    have nonempty : A ≠ ∅ := by
      intro h
      change A.card + 1 = (T.erase j).card at more
      rw [h, Finset.card_empty] at more
      omega
    have recovered : insert l (insert j A) = T := by
      rw [Finset.insert_comm, show insert l A = T.erase j from Finset.insert_erase lT', Finset.insert_erase jT]
    have ij : i ≠ j := fun h => inside (h ▸ jT)
    have il : i ≠ l := fun h => inside (h ▸ lT)
    rw [← recovered]
    exact triple_vanish f stable i j l ij il jl A nonempty iA jA lA

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

noncomputable section

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

def Cubic (c : Coefficients k) : Prop := ∀ T, T.card ≠ 3 → c T = 0

private theorem cubic_common (f : Cube k → Cube k) (stable : Stable f)
    (T : Finset (Fin k)) (size : T.card = 3) {i j : Fin k} (iT : i ∈ T) (jT : j ∈ T) :
    C f i (T.erase i) = C f j (T.erase j) := by
  by_cases eq : i = j
  · subst j
    rfl
  · let A := (T.erase i).erase j
    have jT' : j ∈ T.erase i := Finset.mem_erase.mpr ⟨Ne.symm eq,jT⟩
    have tLen := Finset.card_erase_add_one iT
    have aLen := Finset.card_erase_add_one jT'
    have aNonempty : A ≠ ∅ := by
      intro empty
      change A.card + 1 = _ at aLen
      rw [empty, Finset.card_empty] at aLen
      omega
    have iA : i ∉ A := fun h => Finset.notMem_erase _ _ (Finset.mem_erase.mp h).2
    have jA : j ∉ A := Finset.notMem_erase _ _
    have left : insert j A = T.erase i := Finset.insert_erase jT'
    have right : insert i A = T.erase j := by
      change insert i ((T.erase i).erase j) = _
      rw [Finset.erase_right_comm, Finset.insert_erase (Finset.mem_erase.mpr ⟨eq,iT⟩)]
    exact left ▸ right ▸ pair_coefficients f stable i j eq A aNonempty iA jA

def cubicCoefficients (f : Cube k → Cube k) (T : Finset (Fin k)) : Bit :=
  if h : T.card = 3 then
    let i := T.min' (Finset.card_pos.mp (by omega))
    C f i (T.erase i)
  else 0

theorem cubic_coefficients (f : Cube k → Cube k) : Cubic (cubicCoefficients f) := by
  intro T size
  simp [cubicCoefficients, size]

theorem cubic_read (f : Cube k → Cube k) (stable : Stable f)
    (T : Finset (Fin k)) (size : T.card = 3) (i : Fin k) (iT : i ∈ T) :
    cubicCoefficients f T = C f i (T.erase i) := by
  unfold cubicCoefficients
  rw [dif_pos size]
  exact cubic_common f stable T size (Finset.min'_mem _ _) iT

def affineCoefficients (f : Cube k → Cube k) (i : Fin k) (A : Finset (Fin k)) : Bit :=
  if A.card ≤ 1 then C f i A else 0

def linearPart (f : Cube k → Cube k) : Cube k →ₗ[Bit] Cube k :=
  LinearMap.pi fun i => ∑ j : Fin k, (C f i {j}) • LinearMap.proj j

def constantPart (f : Cube k → Cube k) : Cube k :=
  fun i => C f i ∅

private theorem small_sets : (Finset.univ.filter fun A : Finset (Fin k) => A.card ≤ 1) =
    insert ∅ ((Finset.univ : Finset (Fin k)).image fun j => ({j} : Finset (Fin k))) := by
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
  constructor
  · intro small
    by_cases empty : A = ∅
    · exact Or.inl empty
    · have positive := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
      obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
      exact Or.inr ⟨j,hj.symm⟩
  · rintro (rfl | ⟨j,rfl⟩) <;> simp

theorem affine_eval (f : Cube k → Cube k) (i : Fin k) (x : Cube k) :
    eval (affineCoefficients f i) x = linearPart f x i + constantPart f i := by
  classical
  simp only [eval, affineCoefficients, ite_mul, zero_mul]
  rw [← Finset.sum_filter, small_sets, Finset.sum_insert, Finset.sum_image]
  · simp [monomial, constantPart, linearPart, smul_eq_mul, add_comm]
  · intro a _ b _ eq
    simpa using eq
  · simp

theorem coefficient_decomposition (f : Cube k → Cube k) (stable : Stable f) (i : Fin k) :
    C f i = derivative i (cubicCoefficients f) + affineCoefficients f i := by
  funext A
  change C f i A = derivative i (cubicCoefficients f) A + affineCoefficients f i A
  by_cases small : A.card ≤ 1
  · have vanish : derivative i (cubicCoefficients f) A = 0 := by
      by_cases iA : i ∈ A
      · simp [derivative,iA]
      · rw [derivative, if_neg iA]
        apply cubic_coefficients
        rw [Finset.card_insert_of_notMem iA]
        omega
    rw [vanish, affineCoefficients, if_pos small, zero_add]
  · rw [affineCoefficients, if_neg small, add_zero]
    by_cases iA : i ∈ A
    · simpa [derivative,iA] using no_diagonal_coefficient f stable i A (by omega) iA
    · rw [derivative, if_neg iA]
      by_cases size : A.card = 2
      · rw [cubic_read f stable (insert i A) (by simp [Finset.card_insert_of_notMem iA,size])
          i (Finset.mem_insert_self _ _), Finset.erase_insert iA]
      · have no : (insert i A).card ≠ 3 := by rw [Finset.card_insert_of_notMem iA]; omega
        rw [cubic_coefficients f _ no]
        exact degree_at_most_two f stable i A (by omega)

theorem exists_cubic_affine (f : Cube k → Cube k) (stable : Stable f) :
    ∃ (c : Coefficients k) (A : Cube k →ₗ[Bit] Cube k) (b : Cube k), Cubic c ∧
      ∀ x, f x = gradient c x + A x + b := by
  refine ⟨cubicCoefficients f, linearPart f, constantPart f, cubic_coefficients f, ?_⟩
  intro x
  funext i
  have h := congrArg (fun cs => eval cs x) (coefficient_decomposition f stable i)
  rw [eval_add, affine_eval] at h
  have base := congrFun (eval_coefficients (coordinate f i)) x
  change eval (C f i) x = f x i at base
  rw [base] at h
  change f x i = eval (derivative i (cubicCoefficients f)) x + linearPart f x i + constantPart f i
  exact h.trans (add_assoc _ _ _).symm

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

def monomialGradient (T : Finset (Fin k)) (x : Cube k) : Cube k :=
  fun i => if i ∈ T then monomial (T.erase i) x else 0

theorem gradient_sum (c : Coefficients k) :
    gradient c = ∑ T : Finset (Fin k), c T • monomialGradient T := by
  classical
  funext x i
  rw [gradient, derivative_eval, eval_flip_formula]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monomialGradient, mul_ite, mul_zero]

def scalarLinear (a x : Cube k) : (Cube k → Cube k) →ₗ[Bit] Bit :=
  (dotLinear a).comp ((LinearMap.proj (R := Bit) (φ := fun _ : Cube k => Cube k) (x+a)) +
    LinearMap.proj x)

theorem scalarLinear_read (a x : Cube k) (f : Cube k → Cube k) :
    scalarLinear a x f = scalar a f x := by
  simp [scalarLinear, scalar, dotLinear_read]

private theorem monomial_offset (T : Finset (Fin k)) (size : T.card = 3) (a x : Cube k) :
    scalar a (monomialGradient T) x = monomial T a := by
  obtain ⟨i,j,l,ij,il,jl,rfl⟩ := Finset.card_eq_three.mp size
  have J : j ∉ ({l} : Finset (Fin k)) := by simpa
  have I : i ∉ ({j,l} : Finset (Fin k)) := by simp [ij,il]
  have eraseI : ({i,j,l} : Finset (Fin k)).erase i = {j,l} := Finset.erase_insert I
  have eraseJ : ({i,j,l} : Finset (Fin k)).erase j = {i,l} := by
    ext t
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · tauto
    · rintro (rfl | rfl)
      · exact ⟨ij,Or.inl rfl⟩
      · exact ⟨Ne.symm jl,Or.inr (Or.inr rfl)⟩
  have eraseL : ({i,j,l} : Finset (Fin k)).erase l = {i,j} := by
    ext t
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · tauto
    · rintro (rfl | rfl)
      · exact ⟨il,Or.inl rfl⟩
      · exact ⟨jl,Or.inr (Or.inl rfl)⟩
  have mi (y : Cube k) : monomialGradient {i,j,l} y i = y j * y l := by
    simp [monomialGradient, eraseI, monomial, Finset.prod_insert J]
  have notIL : i ∉ ({l} : Finset (Fin k)) := by simpa
  have notIJ : i ∉ ({j} : Finset (Fin k)) := by simpa
  have mj (y : Cube k) : monomialGradient {i,j,l} y j = y i * y l := by
    simp [monomialGradient, eraseJ, monomial, Finset.prod_insert notIL]
  have ml (y : Cube k) : monomialGradient {i,j,l} y l = y i * y j := by
    simp [monomialGradient, eraseL, monomial, Finset.prod_insert notIJ]
  unfold scalar dot
  have outside (v : Fin k) (_ : v ∈ Finset.univ) (out : v ∉ ({i,j,l} : Finset (Fin k))) :
      a v * ((monomialGradient {i,j,l} (x+a) + monomialGradient {i,j,l} x) v) = 0 := by
    simp [monomialGradient, out]
  rw [← Finset.sum_subset (Finset.subset_univ _) outside]
  rw [Finset.sum_insert I, Finset.sum_insert J, Finset.sum_singleton]
  rw [monomial, Finset.prod_insert I, Finset.prod_insert J, Finset.prod_singleton]
  simp only [Pi.add_apply, mi, mj, ml]
  calc
    _ = a i * (a j * a l) + (a i*a j*a l + a i*a j*a l) +
        (a i*a j*x l + a i*a j*x l) + (a i*a l*x j + a i*a l*x j) +
        (a j*a l*x i + a j*a l*x i) +
        (a i*x j*x l + a i*x j*x l) + (a j*x i*x l + a j*x i*x l) +
        (a l*x i*x j + a l*x i*x j) := by ring
    _ = _ := by simp only [CharTwo.add_self_eq_zero, add_zero]

theorem gradient_offset (c : Coefficients k) (homogeneous : Cubic c) (a x : Cube k) :
    scalar a (gradient c) x = eval c a := by
  rw [← scalarLinear_read, gradient_sum, map_sum, eval]
  apply Finset.sum_congr rfl
  intro T _
  rw [map_smul, smul_eq_mul, scalarLinear_read]
  by_cases size : T.card = 3
  · rw [monomial_offset T size]
  · rw [homogeneous T size, zero_mul, zero_mul]

theorem affine_offset (A : Cube k →ₗ[Bit] Cube k) (b a x : Cube k) :
    scalar a (fun y => A y + b) x = dot a (A a) := by
  simp only [scalar, map_add]
  congr 1
  have twice (v : Cube k) : v+v = 0 := by
    funext i
    exact CharTwo.add_self_eq_zero (v i)
  calc
    _ = A a + (A x + A x) + (b+b) := by abel
    _ = _ := by rw [twice, twice, add_zero, add_zero]

theorem offset_of_cubic_affine (c : Coefficients k) (homogeneous : Cubic c)
    (A : Cube k →ₗ[Bit] Cube k) (b a x : Cube k) :
    scalar a (fun y => gradient c y + A y + b) x = eval c a + dot a (A a) := by
  have eq : (fun y => gradient c y + A y + b) = gradient c + fun y => A y + b := by
    funext y
    exact add_assoc _ _ _
  rw [eq, ← scalarLinear_read, map_add, scalarLinear_read, scalarLinear_read,
    gradient_offset c homogeneous, affine_offset]

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticFirstCorrection

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticGuardRows

variable {m : ℕ}

@[simp] theorem pairing_u (i : Fin m) (x : Position m) : pairing (uAxis i) x = x.1 i := by
  change dot (e i) x.1 + dot 0 x.2.1 + 0 * x.2.2 = x.1 i
  rw [dot_single]
  simp [dot]

@[simp] theorem pairing_v (i : Fin m) (x : Position m) : pairing (vAxis i) x = x.2.1 i := by
  change dot 0 x.1 + dot (e i) x.2.1 + 0 * x.2.2 = x.2.1 i
  rw [dot_single]
  simp [dot]

@[simp] theorem pairing_w (x : Position m) : pairing (wAxis m) x = x.2.2 := by
  simp [wAxis,pairing,dot]

theorem pairing_symmetric (x y : Position m) : pairing x y = pairing y x := by
  unfold pairing
  rw [dot_swap x.1 y.1,dot_swap x.2.1 y.2.1,mul_comm x.2.2 y.2.2]

theorem pairing_add_left (x y z : Position m) : pairing (x+y) z = pairing x z+pairing y z := by
  rw [pairing_symmetric (x+y),pairing_add_right,pairing_symmetric z x,pairing_symmetric z y]

theorem alternating_symmetric (L : Position m →ₗ[Bit] Position m)
    (alternating : ∀ x, pairing x (L x) = 0) (x y : Position m) : pairing x (L y) = pairing y (L x) := by
  have pair := alternating (x+y)
  simp only [map_add,pairing_add_left,pairing_add_right,alternating x,alternating y,zero_add,add_zero] at pair
  rw [add_comm] at pair
  exact add_right_cancel (pair.trans (QuarticCayley.double (pairing y (L x))).symm)

private def uEmbed (m : ℕ) : Cube m →ₗ[Bit] Position m := LinearMap.inl _ _ _
private def vEmbed (m : ℕ) : Cube m →ₗ[Bit] Position m :=
  (LinearMap.inr Bit (Cube m) (Cube m × Bit)).comp (LinearMap.inl Bit (Cube m) Bit)

private theorem cube_sum (x : Cube m) : ∑ i, x i • e i = x := by
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp [indicator]
  · intro i _ ne
    simp [indicator,Ne.symm ne]
  · simp

theorem linear_eq_on_axes (L K : Position m →ₗ[Bit] Position m)
    (hu : ∀ i, L (uAxis i) = K (uAxis i)) (hv : ∀ i, L (vAxis i) = K (vAxis i))
    (hw : L (wAxis m) = K (wAxis m)) : L = K := by
  have uAgree (u : Cube m) : L (u,0,0) = K (u,0,0) := by
    change (L.comp (uEmbed m)) u = (K.comp (uEmbed m)) u
    rw [← cube_sum u,map_sum,map_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [map_smul,map_smul]; exact congrArg (u i • ·) (hu i))
  have vAgree (v : Cube m) : L (0,v,0) = K (0,v,0) := by
    change (L.comp (vEmbed m)) v = (K.comp (vEmbed m)) v
    rw [← cube_sum v,map_sum,map_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [map_smul,map_smul]; exact congrArg (v i • ·) (hv i))
  apply DFunLike.ext
  rintro ⟨u,v,w⟩
  have parts : ((u,0,0) : Position m) + (0,v,0) + w • wAxis m = (u,v,w) := by
    change (u+0+w•0,0+v+w•0,(0 : Bit)+0+w•1) = _
    simp [smul_eq_mul]
  rw [← parts,map_add,map_add,map_add,map_add,map_smul,map_smul,uAgree,vAgree,hw]

/-- The entries that may survive the first quadratic profile's linear guard rows. -/
structure Allowed (L : Position m →ₗ[Bit] Position m) : Prop where
  alternating : ∀ x, pairing x (L x) = 0
  uColumn : ∀ i, ∃ b c : Bit, L (uAxis i) = (0,b • e i,c)
  vColumn : ∀ i, ∃ b c : Bit, L (vAxis i) = (b • e i,0,c)
  wColumn : (L (wAxis m)).2.2 = 0
  equalPairs : ∀ i j, (L (uAxis i)).2.1 i = (L (uAxis j)).2.1 j

theorem exists_center (L : Position m →ₗ[Bit] Position m) (allowed : Allowed L) (positive : 0 < m) :
    ∃ c : Position m, ∀ x, L x = polar c x := by
  let i₀ : Fin m := ⟨0,positive⟩
  let diagonal := (L (uAxis i₀)).2.1 i₀
  let c : Position m := ((L (wAxis m)).2.1,(L (wAxis m)).1,diagonal)
  refine ⟨c,fun x => ?_⟩
  change L x = firstPolarMap c x
  suffices equal : L = firstPolarMap c from congrArg (fun E : Position m →ₗ[Bit] Position m => E x) equal
  have symmetric := alternating_symmetric L allowed.alternating
  apply linear_eq_on_axes
  · intro i
    obtain ⟨β,γ,read⟩ := allowed.uColumn i
    have beta : β = diagonal := by
      have eq := allowed.equalPairs i i₀
      rw [read] at eq
      simpa [indicator,diagonal] using eq
    have gamma := symmetric (wAxis m) (uAxis i)
    simp only [pairing_u,pairing_w] at gamma
    rw [read] at gamma
    change L (uAxis i) = polar c (uAxis i)
    rw [read,beta]
    change (0,diagonal • e i,γ) =
      (diagonal • (0 : Cube m) + (0 : Bit) • c.2.1,diagonal • e i + (0 : Bit) • c.1,
        dot c.1 0 + dot (e i) c.2.1)
    rw [dot_single]
    simpa [c,dot] using gamma
  · intro i
    obtain ⟨β,γ,read⟩ := allowed.vColumn i
    have beta := symmetric (uAxis i) (vAxis i)
    simp only [pairing_u,pairing_v] at beta
    rw [read,allowed.equalPairs i i₀] at beta
    have beta' : β = diagonal := by simpa [indicator,diagonal] using beta
    have gamma := symmetric (wAxis m) (vAxis i)
    simp only [pairing_v,pairing_w] at gamma
    rw [read] at gamma
    change L (vAxis i) = polar c (vAxis i)
    rw [read,beta']
    change (diagonal • e i,0,γ) =
      (diagonal • e i + (0 : Bit) • c.2.1,diagonal • (0 : Cube m) + (0 : Bit) • c.1,
        dot c.1 (e i) + dot 0 c.2.1)
    rw [dot_swap c.1,dot_single]
    simpa [c,dot] using gamma
  · change L (wAxis m) = polar c (wAxis m)
    change L (wAxis m) =
      (diagonal • (0 : Cube m)+(1 : Bit) • c.2.1,diagonal • (0 : Cube m)+(1 : Bit) • c.1,
        dot c.1 0+dot 0 c.2.1)
    apply Prod.ext
    · simp [c]
    · apply Prod.ext
      · simp [c]
      · simpa [dot] using allowed.wColumn

end RSGPaper.QuarticFirstCorrection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace RSGPaper.QuarticNormalizeProfile

open RSGRecognition
open QuarticDerivatives
open BooleanMonomials
open QuarticDirectionSpan
open QuarticFirstPolar

theorem center_after_polar {A B : Type} [AddCommGroup A] [Module Bit A]
    [AddCommGroup B] [Module Bit B] (f : A → B) (zero : f 0 = 0) (c x : A) :
    centered (fun p => f p + polarization f c p) c x = f x := by
  have second : c+(x+c)=x := by
    rw [add_comm x c,QuarticCayley.cancel_twice]
  have h : polarization f c c = 0 := by simp [polarization,QuarticCayley.double,zero]
  rw [centered]
  rw [h,add_zero,polarization,second]
  calc
    _ = f x + (f (x+c)+f (x+c))+(f c+f c) := by abel
    _ = _ := by simp only [QuarticCayley.double,add_zero]

variable {k : ℕ}

theorem normalize_first (M : Cube k →ₗ[Bit] Cube k) (c x : Position k) :
    centered (fun p => profile M p + polar c p) c x = profile M x := by
  have origin : profile M 0 = 0 := by
    change quadratic (0 : Position k) + crossMap M 0 = 0
    rw [map_zero,add_zero]
    simp [quadratic,CubicGauge.dot]
  simp only [← profile_polar M c]
  exact center_after_polar (profile M) origin c x

end RSGPaper.QuarticNormalizeProfile

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticFirstGuardRows

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticFirstCorrection

variable {m : ℕ}

@[simp] theorem row_u (i : Fin m) (x : Position m) : row m (.u i) x = x.1 i := rfl
@[simp] theorem row_v (i : Fin m) (x : Position m) : row m (.v i) x = x.2.1 i := rfl

theorem polar_u (i : Fin m) (x : Position m) : polar (uAxis i) x = (0,x.2.2 • e i,x.2.1 i) := by
  change ((0 : Bit) • x.2.1 + x.2.2 • 0,(0 : Bit) • x.1 + x.2.2 • e i,
    dot (e i) x.2.1 + dot x.1 0) = _
  rw [dot_single]
  simp [dot]

theorem polar_v (i : Fin m) (x : Position m) : polar (vAxis i) x = (x.2.2 • e i,0,x.1 i) := by
  change ((0 : Bit) • x.2.1 + x.2.2 • e i,(0 : Bit) • x.1 + x.2.2 • 0,
    dot 0 x.2.1 + dot x.1 (e i)) = _
  rw [dot_swap x.1,dot_single]
  simp [dot]

theorem polar_w (x : Position m) : polar (wAxis m) x = (x.2.1,x.1,0) := by
  simp [polar,wAxis,dot]

/-- The first-profile scalar, unit-coordinate, and matched-pair guard conditions. -/
structure GuardLaws (L : Position m →ₗ[Bit] Position m) : Prop where
  scalar : ∀ a, pairing a (L a) = 0
  unitRow : ∀ a ∈ unitDirections m, ∀ j, (∀ x, row m j (polar a x) = 0) → row m j (L a) = 0
  pairRow : ∀ i j : Fin m, i ≠ j →
    pairing (vAxis i + vAxis j) (L (uAxis i + uAxis j)) = 0

theorem allowed_of_guards (L : Position m →ₗ[Bit] Position m) (laws : GuardLaws L) : Allowed L := by
  have u_unit (i : Fin m) : uAxis i ∈ unitDirections m := Or.inl (Or.inl ⟨i,rfl⟩)
  have v_unit (i : Fin m) : vAxis i ∈ unitDirections m := Or.inl (Or.inr ⟨i,rfl⟩)
  have w_unit : wAxis m ∈ unitDirections m := Or.inr (Set.mem_singleton _)
  have uCol (i : Fin m) : L (uAxis i) =
      (0,(L (uAxis i)).2.1 i • e i,(L (uAxis i)).2.2) := by
    apply Prod.ext
    · funext j
      apply laws.unitRow (uAxis i) (u_unit i) (.u j)
      intro x
      rw [polar_u]
      rfl
    · apply Prod.ext
      · funext j
        by_cases eq : j = i
        · subst j
          simp [indicator]
        · change (L (uAxis i)).2.1 j = ((L (uAxis i)).2.1 i • e i) j
          simp only [Pi.smul_apply,indicator,Finset.mem_singleton,if_neg eq,smul_zero]
          apply laws.unitRow (uAxis i) (u_unit i) (.v j)
          intro x
          rw [polar_u,row_v]
          simp [indicator,eq]
      · rfl
  have vCol (i : Fin m) : L (vAxis i) =
      ((L (vAxis i)).1 i • e i,0,(L (vAxis i)).2.2) := by
    apply Prod.ext
    · funext j
      by_cases eq : j = i
      · subst j
        simp [indicator]
      · change (L (vAxis i)).1 j = ((L (vAxis i)).1 i • e i) j
        simp only [Pi.smul_apply,indicator,Finset.mem_singleton,if_neg eq,smul_zero]
        apply laws.unitRow (vAxis i) (v_unit i) (.u j)
        intro x
        rw [polar_v,row_u]
        simp [indicator,eq]
    · apply Prod.ext
      · funext j
        apply laws.unitRow (vAxis i) (v_unit i) (.v j)
        intro x
        rw [polar_v]
        rfl
      · rfl
  refine ⟨laws.scalar,fun i => ⟨_,_,uCol i⟩,fun i => ⟨_,_,vCol i⟩,?_ ,?_⟩
  · apply laws.unitRow (wAxis m) w_unit .w
    intro x
    rw [polar_w]
    rfl
  · intro i j
    by_cases eq : i = j
    · rw [eq]
    · let b := (L (uAxis i)).2.1 i
      let c := (L (uAxis j)).2.1 j
      have pair := laws.pairRow i j eq
      rw [map_add,pairing_add_left,pairing_add_right,pairing_add_right,
        pairing_v,pairing_v,pairing_v,pairing_v] at pair
      have iColumn : (L (uAxis i)).2.1 j = 0 := by
        have h := congrArg (fun x : Position m => x.2.1 j) (uCol i)
        simpa [indicator,Ne.symm eq] using h
      have jColumn : (L (uAxis j)).2.1 i = 0 := by
        have h := congrArg (fun x : Position m => x.2.1 i) (uCol j)
        simpa [indicator,eq] using h
      rw [iColumn,jColumn,add_zero,zero_add] at pair
      exact add_right_cancel (pair.trans (QuarticCayley.double c).symm)

theorem centered_from_guards (M : Cube m →ₗ[Bit] Cube m) (L : Position m →ₗ[Bit] Position m)
    (laws : GuardLaws L) (positive : 0 < m) :
    ∃ c : Position m, ∀ x,
      QuarticNormalizeProfile.centered (fun p => profile M p + L p) c x = profile M x := by
  obtain ⟨c,eq⟩ := exists_center L (allowed_of_guards L laws) positive
  refine ⟨c,fun x => ?_⟩
  have same : (fun p => profile M p + L p) = (fun p => profile M p + polar c p) :=
    funext fun p => congrArg (profile M p + ·) (eq p)
  rw [same,QuarticNormalizeProfile.normalize_first]

end RSGPaper.QuarticFirstGuardRows

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

noncomputable section

namespace RSGPaper.QuarticPotential

open BooleanMonomials
open CubicGauge

variable {k : ℕ}

theorem coeff_zero_function (A : Finset (Fin k)) : coefficients (0 : Cube k → Bit) A = 0 := by
  have zero : eval (0 : Coefficients k) = (0 : Cube k → Bit) := by
    funext x
    simp [eval]
  rw [← zero,coefficients_eval]
  rfl

end RSGPaper.QuarticPotential

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticScalarGuards

open BooleanMonomials
open CubicGauge
open QuarticDifferenceDegree
open QuarticPotential

variable {k : ℕ}

theorem diagonal_degree (L : Cube k →ₗ[Bit] Cube k) : Kills 3 (fun a => dot a (L a)) := by
  have sum : (fun a => dot a (L a)) = ∑ i : Fin k, fun a : Cube k => a i * L a i := by
    funext a
    rw [dot,Finset.sum_apply]
  rw [sum]
  refine kills_sum 3 (Finset.univ : Finset (Fin k)) _ (fun i _ => ?_)
  let coordinate : Cube k →ₗ[Bit] Bit := LinearMap.proj i
  let read : Cube k →ₗ[Bit] Bit := coordinate.comp L
  change Kills 3 ((coordinate : Cube k → Bit) * (read : Cube k → Bit))
  exact kills_product 1 1 coordinate read (kills_linear coordinate) (kills_linear read)

theorem cubic_killed_in_three (c : Coefficients k) (cubic : Cubic c) (degree : Kills 3 (eval c)) : c = 0 := by
  funext S
  by_cases size : S.card = 3
  · obtain ⟨i,j,l,ij,il,jl,rfl⟩ := Finset.card_eq_three.mp size
    have vanish : partialDirection l (partialDirection j (partialDirection i (eval c))) = 0 :=
      degree (e i) (e j) (e l)
    have value := congrArg (fun g => coefficients g (∅ : Finset (Fin k))) vanish
    rw [coeff_zero_function] at value
    have j_out : j ∉ ({l} : Finset (Fin k)) := by simpa
    have i_out : i ∉ ({j,l} : Finset (Fin k)) := by simp [ij,il]
    rw [coeff_partial,if_neg (Finset.notMem_empty l),Finset.insert_empty,coeff_partial,if_neg j_out,
      coeff_partial,if_neg i_out,coefficients_eval] at value
    exact value
  · exact cubic S size

/-- Identical scalar offsets fix the cubic coefficients and the alternating linear freedom. -/
theorem scalar_offsets (c c₀ : Coefficients k) (hc : Cubic c) (hc₀ : Cubic c₀)
    (L L₀ : Cube k →ₗ[Bit] Cube k)
    (same : ∀ a, eval c a + dot a (L a) = eval c₀ a + dot a (L₀ a)) :
    c = c₀ ∧ ∀ a, dot a ((L+L₀) a) = 0 := by
  have cubic : Cubic (c+c₀) := by
    intro S size
    change c S + c₀ S = 0
    rw [hc S size,hc₀ S size,add_zero]
  have sum_zero (a : Cube k) : eval (c+c₀) a + dot a ((L+L₀) a) = 0 := by
    simp only [eval_add,LinearMap.add_apply,QuarticFirstPolar.dot_right_add]
    calc
      _ = (eval c a+dot a (L a))+(eval c₀ a+dot a (L₀ a)) := by abel
      _ = _ := by rw [same a,QuarticCayley.double]
  have diagonal : eval (c+c₀) = fun a => dot a ((L+L₀) a) := by
    funext a
    exact add_right_cancel ((sum_zero a).trans (QuarticCayley.double _).symm)
  have vanish : c+c₀ = 0 := cubic_killed_in_three _ cubic (diagonal.symm ▸ diagonal_degree (L+L₀))
  constructor
  · funext S
    have entries : c S + c₀ S = 0 := congrFun vanish S
    exact add_right_cancel (entries.trans (QuarticCayley.double (c₀ S)).symm)
  · intro a
    have zero := sum_zero a
    rw [vanish] at zero
    simpa [eval] using zero

theorem correction_of_offsets (f base : Cube k → Cube k) (isStable : Stable f) (baseStable : Stable base)
    (origin : f 0 = base 0) (same : ∀ a, scalar a f 0 = scalar a base 0) :
    ∃ L : Cube k →ₗ[Bit] Cube k, (∀ a, dot a (L a) = 0) ∧ ∀ x, f x = base x + L x := by
  obtain ⟨c,A,b,cubic,repr⟩ := exists_cubic_affine f isStable
  obtain ⟨c₀,A₀,b₀,cubic₀,repr₀⟩ := exists_cubic_affine base baseStable
  have offsets (a : Cube k) : eval c a + dot a (A a) = eval c₀ a + dot a (A₀ a) := by
    have equal := same a
    rw [funext repr,funext repr₀,offset_of_cubic_affine c cubic,offset_of_cubic_affine c₀ cubic₀] at equal
    exact equal
  obtain ⟨sameC,alternating⟩ := scalar_offsets c c₀ cubic cubic₀ A A₀ offsets
  have constants : b = b₀ := by
    rw [repr 0,repr₀ 0,sameC] at origin
    simp only [map_zero,add_zero] at origin
    exact add_left_cancel origin
  refine ⟨A+A₀,alternating,fun x => ?_⟩
  rw [repr x,repr₀ x,sameC,constants,LinearMap.add_apply]
  calc
    _ = gradient c₀ x + A x + b₀ + 0 := by rw [add_zero]
    _ = gradient c₀ x + A x + b₀ + (A₀ x + A₀ x) := by rw [QuarticCayley.double]
    _ = _ := by abel

end RSGPaper.QuarticScalarGuards

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

noncomputable section

namespace RSGPaper.QuarticGaugeCoordinates

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar

abbrev Index (m : ℕ) := Fin m ⊕ Fin m ⊕ Unit
abbrev dimension (m : ℕ) := Fintype.card (Index m)

variable {m : ℕ}

def read (x : Position m) : Index m → Bit
  | .inl i => x.1 i
  | .inr (.inl i) => x.2.1 i
  | .inr (.inr _) => x.2.2

def address (m : ℕ) : Index m ≃ Fin (dimension m) := Fintype.equivFin _

def coordinates (m : ℕ) : Position m ≃ₗ[Bit] Cube (dimension m) where
  toFun x i := read x ((address m).symm i)
  invFun y :=
    (fun i => y (address m (.inl i)),fun i => y (address m (.inr (.inl i))),y (address m (.inr (.inr ()))))
  left_inv x := by
    apply Prod.ext
    · funext i
      change read x ((address m).symm (address m (.inl i))) = x.1 i
      rw [Equiv.symm_apply_apply]
      rfl
    · apply Prod.ext
      · funext i
        change read x ((address m).symm (address m (.inr (.inl i)))) = x.2.1 i
        rw [Equiv.symm_apply_apply]
        rfl
      · change read x ((address m).symm (address m (.inr (.inr ())))) = x.2.2
        rw [Equiv.symm_apply_apply]
        rfl
  right_inv y := by
    funext j
    let i := (address m).symm j
    rw [← (address m).apply_symm_apply j]
    change read (_,_,_) ((address m).symm (address m i)) = y (address m i)
    rw [Equiv.symm_apply_apply]
    rcases i with i | (i | i)
    · rfl
    · rfl
    · cases i
      rfl
  map_add' x y := by
    funext j
    change read (x+y) ((address m).symm j) = read x ((address m).symm j) + read y ((address m).symm j)
    rcases (address m).symm j with i | (i | i) <;> rfl
  map_smul' c x := by
    funext j
    change read (c•x) ((address m).symm j) = c * read x ((address m).symm j)
    rcases (address m).symm j with i | (i | i) <;> rfl

theorem dot_coordinates (x y : Position m) :
    dot (coordinates m x) (coordinates m y) = pairing x y := by
  change (∑ j, read x ((address m).symm j) * read y ((address m).symm j)) = pairing x y
  rw [Fintype.sum_equiv (address m).symm _ (fun i => read x i * read y i) (fun _ => rfl)]
  simp [Fintype.sum_sum_type,read,pairing,dot,add_assoc]

def scalarNative (a : Position m) (f : Position m → Position m) (x : Position m) : Bit :=
  pairing a (f (x+a)+f x)

def inCoordinates (f : Position m → Position m) (y : Cube (dimension m)) : Cube (dimension m) :=
  coordinates m (f ((coordinates m).symm y))

theorem scalar_coordinates (f : Position m → Position m) (a x : Position m) :
    scalar (coordinates m a) (inCoordinates f) (coordinates m x) = scalarNative a f x := by
  unfold scalar scalarNative inCoordinates
  rw [← (coordinates m).map_add x a,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,
    ← map_add (coordinates m),dot_coordinates]

theorem stable_coordinates (f : Position m → Position m)
    (regular : ∀ a x, scalarNative a f x = scalarNative a f 0) : Stable (inCoordinates f) := by
  intro a x
  obtain ⟨a,rfl⟩ := (coordinates m).surjective a
  obtain ⟨x,rfl⟩ := (coordinates m).surjective x
  rw [← map_zero (coordinates m),scalar_coordinates,scalar_coordinates]
  exact regular a x

end RSGPaper.QuarticGaugeCoordinates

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
open QuarticGaugeCoordinates
open QuarticScalarGuards

variable {m : ℕ}

theorem polar_annihilates (a b : Position m) : pairing a (polar a b) = 0 := by
  rcases a with ⟨u,v,s⟩
  rcases b with ⟨x,y,t⟩
  change dot u (s•y+t•v)+dot v (s•x+t•u)+s*(dot u y+dot x v)=0
  simp only [dot_right_add,dot_right_smul,mul_add,dot_swap v x,dot_swap v u]
  calc
    _ = (s*dot u y+s*dot u y)+(s*dot x v+s*dot x v)+(t*dot u v+t*dot u v) := by abel
    _ = _ := by simp only [QuarticCayley.double,add_zero]

theorem profile_origin (M : Cube m →ₗ[Bit] Cube m) : profile M 0 = 0 := by
  simp [profile,quadratic,dot]

theorem canonical_stable (M : Cube m →ₗ[Bit] Cube m) (a x : Position m) :
    scalarNative a (profile M) x = scalarNative a (profile M) 0 := by
  simp only [scalarNative,canonical_difference,pairing_add_right,polar_annihilates,add_zero]

theorem native_correction (f base : Position m → Position m)
    (f_stable : ∀ a x, scalarNative a f x = scalarNative a f 0)
    (base_stable : ∀ a x, scalarNative a base x = scalarNative a base 0)
    (origin : f 0 = base 0) (offsets : ∀ a, scalarNative a f 0 = scalarNative a base 0) :
    ∃ L : Position m →ₗ[Bit] Position m, (∀ a, pairing a (L a) = 0) ∧ ∀ x, f x = base x + L x := by
  let E := coordinates m
  have zero : inCoordinates f 0 = inCoordinates base 0 := by
    simp [inCoordinates,origin]
  have at_zero (a : Cube (dimension m)) : scalar a (inCoordinates f) 0 = scalar a (inCoordinates base) 0 := by
    obtain ⟨u,rfl⟩ := E.surjective a
    change scalar (coordinates m u) (inCoordinates f) 0 = scalar (coordinates m u) (inCoordinates base) 0
    rw [← map_zero (coordinates m),scalar_coordinates,scalar_coordinates]
    exact offsets u
  obtain ⟨C,alternating,repr⟩ := correction_of_offsets (inCoordinates f) (inCoordinates base)
    (stable_coordinates f f_stable) (stable_coordinates base base_stable) zero at_zero
  let L := E.symm.toLinearMap.comp (C.comp E.toLinearMap)
  refine ⟨L,fun a => ?_,fun x => ?_⟩
  · rw [← dot_coordinates]
    change dot (E a) (E (E.symm (C (E a)))) = 0
    rw [LinearEquiv.apply_symm_apply]
    exact alternating (E a)
  · apply E.injective
    rw [map_add]
    change E (f x) = E (base x)+E (E.symm (C (E x)))
    rw [LinearEquiv.apply_symm_apply]
    simpa only [E,inCoordinates,LinearEquiv.symm_apply_apply] using repr (E x)

theorem correction_from_first_guards (f : Position m → Position m) (M : Cube m →ₗ[Bit] Cube m)
    (f_stable : ∀ a x, scalarNative a f x = scalarNative a f 0) (origin : f 0 = 0)
    (offsets : ∀ a, scalarNative a f 0 = pairing a (profile M a)) :
    ∃ L : Position m →ₗ[Bit] Position m, (∀ a, pairing a (L a) = 0) ∧ ∀ x, f x = profile M x + L x := by
  apply native_correction f (profile M) f_stable (canonical_stable M) (origin.trans (profile_origin M).symm)
  intro a
  rw [offsets a]
  simp [scalarNative,profile_origin]

end RSGPaper.QuarticNativeCorrection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticFirstNormalization

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticFirstCorrection
open QuarticFirstGuardRows
open QuarticGaugeCoordinates
open QuarticNativeCorrection

variable {m : ℕ}

/-- The first quadratic profile of a root witness becomes the canonical profile after recentering. -/
theorem normalizes_proved (M : Cube m →ₗ[Bit] Cube m) (f : Position m → Position m)
    (origin : f 0 = 0) (guards : Constraints M f) (positive : 0 < m) :
    ∃ c : Position m, ∀ x, QuarticNormalizeProfile.centered f c x = profile M x := by
  have at_zero (a : Position m) : changeAt f a 0 = f a := by simp [changeAt,origin]
  have stable (a x : Position m) : scalarNative a f x = scalarNative a f 0 :=
    (guards.scalar a x).trans (guards.scalar a 0).symm
  obtain ⟨L,alternating,shape⟩ := correction_from_first_guards f M stable origin (fun a => guards.scalar a 0)
  have laws : GuardLaws L := by
    refine ⟨alternating,?_,?_⟩
    · intro a unit j annihilates
      have seen := guards.unit a unit j annihilates 0
      rw [at_zero,shape a,map_add] at seen
      exact add_left_cancel (seen.trans (add_zero _).symm)
    · intro i j distinct
      have seen := guards.pair i j distinct 0
      rw [at_zero,shape (uAxis i+uAxis j),pairing_add_right] at seen
      exact add_left_cancel (seen.trans (add_zero _).symm)
  have same : f = fun x => profile M x + L x := funext shape
  rw [same]
  exact centered_from_guards M L laws positive

end RSGPaper.QuarticFirstNormalization

end

theorem solution :
∀ {m : ℕ} (M : RSGPaper.BooleanMonomials.Cube m →ₗ[RSGPaper.BooleanMonomials.Bit] RSGPaper.BooleanMonomials.Cube m)
  (f : RSGPaper.QuarticDirectionSpan.Position m → RSGPaper.QuarticDirectionSpan.Position m),
  f 0 = 0 →
    RSGPaper.QuarticFirstNormalization.Constraints M f →
      0 < m →
        ∃ (c : RSGPaper.QuarticDirectionSpan.Position m),
          ∀ (x : RSGPaper.QuarticDirectionSpan.Position m),
            RSGPaper.QuarticNormalizeProfile.centered f c x = RSGPaper.QuarticFirstPolar.profile M x := by
  exact RSGPaper.QuarticFirstNormalization.normalizes_proved
#print axioms solution
