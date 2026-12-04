-- Prove2me | solution 1 for OptLocalHamSim.lcu_block_encoding
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T16:15:34.23649+00:00
-- url     : https://prove2.me/submissions/e493b4ba-e591-42b3-95ae-e881282213b4

import Mathlib
import Definitions.hex_58.hex_1e.Def_OptLocalHamSim_Site
import Definitions.hex_01.hex_dc.Def_OptLocalHamSim_IsLocalHam
import Definitions.hex_6c.hex_35.Def_OptLocalHamSim_Summand
import Definitions.hex_41.hex_ce.Def_OptLocalHamSim_suzuki
import Definitions.hex_d0.hex_3a.Def_ConstDepthUnitary_Gate
import Definitions.hex_4a.hex_07.Def_ConstDepthUnitary_Circuit
import Definitions.hex_84.hex_3a.Def_OptLocalHamSim_IsNN
import Definitions.hex_85.hex_3d.Def_OptLocalHamSim_Dph
import Definitions.hex_ad.hex_bb.Def_OptLocalHamSim_LCUData
import Theorems.hex_76.hex_28.Thm_OptLocalHamSim_eq_12
import Theorems.hex_d7.hex_dd.Thm_OptLocalHamSim_select_control

section
namespace OptLocalHamSim.Dev.Suz

open NormedSpace
open scoped Nat

variable {A : Type*} [CStarAlgebra A]

/-! ### Taylor jets -/

/-! ### Product formulas -/

variable {γ : Type*}

noncomputable def word (X : γ → A) (l : List (ℝ × γ)) (s : ℝ) : A :=
  (l.map fun g => exp ((g.1 * s) • X g.2)).prod

@[simp] theorem word_nil (X : γ → A) (s : ℝ) : word X [] s = 1 := rfl

/-! ### The Suzuki stages -/

variable {c : ℕ}

/-! ### The error generator -/

variable {γ' : Type*}

/-! ### Main estimate -/

end OptLocalHamSim.Dev.Suz
end

section
open scoped Matrix Matrix.Norms.L2Operator
open NormedSpace

namespace OptLocalHamSim.Dev.Suz

/-! ### Pauli strings -/

def pmul : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

noncomputable def ph : Fin 4 → Fin 4 → ℂ :=
  ![![1, 1, 1, 1], ![1, 1, Complex.I, -Complex.I], ![1, -Complex.I, 1, Complex.I],
    ![1, Complex.I, -Complex.I, 1]]

theorem pauliMat_mul (a b : Fin 4) : pauliMat a * pauliMat b = ph a b • pauliMat (pmul a b) := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_bool]
  fin_cases a <;> fin_cases b <;> cases x <;> cases y <;> simp [pauliMat, pmul, ph]

theorem pmul_comm (a b : Fin 4) : pmul a b = pmul b a := by
  fin_cases a <;> fin_cases b <;> rfl

theorem ph_zero_left (a : Fin 4) : ph 0 a = 1 := by fin_cases a <;> rfl
theorem ph_zero_right (a : Fin 4) : ph a 0 = 1 := by fin_cases a <;> rfl
theorem ph_self (a : Fin 4) : ph a a = 1 := by fin_cases a <;> rfl
theorem pmul_self (a : Fin 4) : pmul a a = 0 := by fin_cases a <;> rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem ps_mul (σ τ : ι → Fin 4) :
    pauliString σ * pauliString τ
      = (∏ i, ph (σ i) (τ i)) • pauliString (fun i => pmul (σ i) (τ i)) := by
  ext x y
  simp only [Matrix.mul_apply, pauliString, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => pauliMat (σ i) (x i) b * pauliMat (τ i) b (y i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have := congrFun (congrFun (pauliMat_mul (σ i) (τ i)) (x i)) (y i)
  simpa [Matrix.mul_apply] using this

theorem ps_zero : pauliString (fun _ : ι => (0 : Fin 4)) = 1 := by
  ext x y
  simp only [pauliString, Matrix.of_apply, pauliMat, if_true, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem ps_sq (σ : ι → Fin 4) : pauliString σ * pauliString σ = 1 := by
  rw [ps_mul]
  simp only [ph_self, pmul_self, Finset.prod_const_one, one_smul, ps_zero]

theorem ps_comm_of_disjoint (σ τ : ι → Fin 4) (h : ∀ i, σ i = 0 ∨ τ i = 0) :
    pauliString σ * pauliString τ = pauliString τ * pauliString σ := by
  have e : (fun i => pmul (τ i) (σ i)) = fun i => pmul (σ i) (τ i) :=
    funext fun i => pmul_comm _ _
  have e2 : (∏ i, ph (τ i) (σ i)) = ∏ i, ph (σ i) (τ i) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases h i with h | h <;> rw [h, ph_zero_left, ph_zero_right]
  rw [ps_mul, ps_mul, e, e2]

/-! ### Summands -/

variable {D : ℕ} {L : Fin D → ℕ} {q : ℕ}

variable {h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ} {R J : ℝ}

/-! ### Suzuki as a word -/

end OptLocalHamSim.Dev.Suz
end

section
open scoped Matrix Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace OptLocalHamSim.Dev.T16

open OptLocalHamSim ConstDepthUnitary

/-! ### Extending an operator on a subset of the qubits by the identity -/

section Lift

variable {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]

open Classical in
/-- `A ⊗ I`, where `A` acts on the qubits `α`, placed inside `β` by `f`. -/
noncomputable def lift (f : α → β) (A : Matrix (α → Bool) (α → Bool) ℂ) :
    Matrix (β → Bool) (β → Bool) ℂ :=
  Matrix.of fun u v => if ∀ i, i ∉ Set.range f → u i = v i then A (u ∘ f) (v ∘ f) else 0

open Classical in
lemma lift_apply (f : α → β) (A : Matrix (α → Bool) (α → Bool) ℂ) (u v : β → Bool) :
    lift f A u v = if ∀ i, i ∉ Set.range f → u i = v i then A (u ∘ f) (v ∘ f) else 0 := rfl

lemma extend_comp_self {f : α → β} (hf : Function.Injective f) (a : α → Bool) (u : β → Bool) :
    Function.extend f a u ∘ f = a := by
  funext x
  exact hf.extend_apply a u x

lemma extend_off {f : α → β} (a : α → Bool) (u : β → Bool) {i : β} (hi : i ∉ Set.range f) :
    Function.extend f a u i = u i :=
  Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using hi)

lemma extend_eq_of {f : α → β} (hf : Function.Injective f) {z u : β → Bool}
    (h : ∀ i, i ∉ Set.range f → u i = z i) : Function.extend f (z ∘ f) u = z := by
  funext i
  by_cases hi : i ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hi
    rw [hf.extend_apply]
    rfl
  · rw [extend_off _ _ hi, h i hi]

lemma lift_mul {f : α → β} (hf : Function.Injective f) (A B : Matrix (α → Bool) (α → Bool) ℂ) :
    lift f (A * B) = lift f A * lift f B := by
  classical
  ext u v
  rw [Matrix.mul_apply]
  have hinj : Function.Injective fun a : α → Bool => Function.extend f a u := by
    intro a b hab
    have := congrArg (fun w => w ∘ f) hab
    simpa only [extend_comp_self hf] using this
  have key : ∑ a : α → Bool, lift f A u (Function.extend f a u) *
      lift f B (Function.extend f a u) v = ∑ z, lift f A u z * lift f B z v := by
    refine Fintype.sum_of_injective _ hinj _ _ ?_ (fun _ => rfl)
    intro z hz
    have : ¬ ∀ i, i ∉ Set.range f → u i = z i := fun h => hz ⟨z ∘ f, extend_eq_of hf h⟩
    rw [lift_apply, if_neg this, zero_mul]
  rw [← key]
  have h1 : ∀ a : α → Bool, ∀ i, i ∉ Set.range f → u i = Function.extend f a u i :=
    fun a i hi => (extend_off a u hi).symm
  have h2 : ∀ a : α → Bool, (∀ i, i ∉ Set.range f → Function.extend f a u i = v i) ↔
      (∀ i, i ∉ Set.range f → u i = v i) := by
    intro a
    constructor <;> intro h i hi
    · rw [← extend_off a u hi]; exact h i hi
    · rw [extend_off a u hi]; exact h i hi
  simp only [lift_apply, h2, extend_comp_self hf]
  by_cases h : ∀ i, i ∉ Set.range f → u i = v i
  · rw [if_pos h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [if_pos (h1 a), if_pos h]
  · rw [if_neg h]
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [if_neg h, mul_zero]

lemma lift_one (f : α → β) : lift f 1 = 1 := by
  classical
  ext u v
  rw [lift_apply]
  by_cases h : u = v
  · subst h
    simp
  · rw [Matrix.one_apply_ne h]
    split_ifs with h1
    · refine Matrix.one_apply_ne fun h2 => h ?_
      funext i
      by_cases hi : i ∈ Set.range f
      · obtain ⟨x, rfl⟩ := hi
        exact congrFun h2 x
      · exact h1 i hi
    · rfl

lemma lift_add (f : α → β) (A B : Matrix (α → Bool) (α → Bool) ℂ) :
    lift f (A + B) = lift f A + lift f B := by
  ext u v
  simp only [Matrix.add_apply, lift_apply]
  split_ifs <;> simp

lemma lift_smul (f : α → β) (c : ℂ) (A : Matrix (α → Bool) (α → Bool) ℂ) :
    lift f (c • A) = c • lift f A := by
  ext u v
  simp only [Matrix.smul_apply, lift_apply]
  split_ifs <;> simp

lemma lift_conjTranspose (f : α → β) (A : Matrix (α → Bool) (α → Bool) ℂ) :
    lift f Aᴴ = (lift f A)ᴴ := by
  ext u v
  simp only [Matrix.conjTranspose_apply, lift_apply]
  by_cases h : ∀ i, i ∉ Set.range f → u i = v i
  · rw [if_pos h, if_pos (fun i hi => (h i hi).symm)]
  · rw [if_neg h, if_neg (fun h' => h (fun i hi => (h' i hi).symm)), star_zero]

noncomputable def liftHom (f : α → β) (hf : Function.Injective f) :
    Matrix (α → Bool) (α → Bool) ℂ →⋆ₐ[ℂ] Matrix (β → Bool) (β → Bool) ℂ where
  toFun := lift f
  map_one' := lift_one f
  map_mul' := lift_mul hf
  map_zero' := by
    have := lift_smul f 0 (0 : Matrix (α → Bool) (α → Bool) ℂ)
    rwa [zero_smul, zero_smul] at this
  map_add' := lift_add f
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, lift_smul, lift_one]
  map_star' A := by
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose]
    exact lift_conjTranspose f A

@[simp] lemma liftHom_apply (f : α → β) (hf : Function.Injective f)
    (A : Matrix (α → Bool) (α → Bool) ℂ) : liftHom f hf A = lift f A := rfl

noncomputable local instance instCStarM (n : Type) [Fintype n] [DecidableEq n] :
    CStarAlgebra (Matrix n n ℂ) where

open Classical in
lemma lift_mul_disjoint {α' : Type} [Fintype α'] [DecidableEq α'] {f : α → β} {g : α' → β}
    (hf : Function.Injective f) (hd : ∀ x y, f x ≠ g y)
    (A : Matrix (α → Bool) (α → Bool) ℂ) (B : Matrix (α' → Bool) (α' → Bool) ℂ) (x y : β → Bool) :
    (lift f A * lift g B) x y =
      if ∀ i, i ∉ Set.range f → i ∉ Set.range g → x i = y i then
        A (x ∘ f) (y ∘ f) * B (x ∘ g) (y ∘ g) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Function.extend f (y ∘ f) x)]
  · have h1 : ∀ i, i ∉ Set.range f → x i = Function.extend f (y ∘ f) x i :=
      fun i hi => (extend_off _ _ hi).symm
    have h2 : (∀ i, i ∉ Set.range g → Function.extend f (y ∘ f) x i = y i) ↔
        (∀ i, i ∉ Set.range f → i ∉ Set.range g → x i = y i) := by
      constructor
      · intro h i hif hig
        rw [h1 i hif]; exact h i hig
      · intro h i hig
        by_cases hif : i ∈ Set.range f
        · obtain ⟨a, rfl⟩ := hif
          rw [hf.extend_apply]
          rfl
        · rw [extend_off _ _ hif]; exact h i hif hig
    have h3 : Function.extend f (y ∘ f) x ∘ g = x ∘ g := by
      funext a
      exact extend_off _ _ fun ⟨b, hb⟩ => hd b a hb
    rw [lift_apply, lift_apply, if_pos h1, extend_comp_self hf, h3]
    simp only [h2]
    split_ifs <;> simp
  · intro z _ hz
    rw [lift_apply, lift_apply]
    split_ifs with h1 h2
    · refine absurd ?_ hz
      funext i
      by_cases hif : i ∈ Set.range f
      · obtain ⟨a, rfl⟩ := hif
        rw [hf.extend_apply]
        exact h2 (f a) fun ⟨b, hb⟩ => hd a b hb.symm
      · rw [extend_off _ _ hif]; exact (h1 i hif).symm
    all_goals simp
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma lift_commute {α' : Type} [Fintype α'] [DecidableEq α'] {f : α → β} {g : α' → β}
    (hf : Function.Injective f) (hg : Function.Injective g) (hd : ∀ x y, f x ≠ g y)
    (A : Matrix (α → Bool) (α → Bool) ℂ) (B : Matrix (α' → Bool) (α' → Bool) ℂ) :
    Commute (lift f A) (lift g B) := by
  classical
  ext x y
  rw [lift_mul_disjoint hf hd, lift_mul_disjoint hg (fun a b h => hd b a h.symm)]
  refine if_congr ?_ (mul_comm _ _) rfl
  exact ⟨fun h i h1 h2 => h i h2 h1, fun h i h1 h2 => h i h2 h1⟩

end Lift

/-! ### Circuits -/

section Gates

variable {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']

lemma submatrix_unitary {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) {A : Matrix n n ℂ} (hA : A ∈ unitary (Matrix n n ℂ)) :
    A.submatrix e e ∈ unitary (Matrix m m ℂ) := by
  rw [Unitary.mem_iff] at hA ⊢
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv] at hA ⊢
  rw [hA.1, hA.2]
  exact ⟨Matrix.submatrix_one_equiv e, Matrix.submatrix_one_equiv e⟩

/-- Every one- or two-qubit gate is a small unitary placed on its support. -/
lemma gate_form (g : Gate W) (hg : g.IsStandard) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (f : α → W)
      (A : Matrix (α → Bool) (α → Bool) ℂ), Function.Injective f ∧
      Set.range f = (g.support : Set W) ∧ A ∈ unitary (Matrix (α → Bool) (α → Bool) ℂ) ∧
      g.matrix = lift f A := by
  classical
  cases g with
  | one q u =>
    refine ⟨Unit, inferInstance, inferInstance, fun _ => q,
      (u : Matrix Bool Bool ℂ).submatrix (Equiv.funUnique Unit Bool) (Equiv.funUnique Unit Bool),
      fun _ _ _ => rfl, ?_, submatrix_unitary _ u.2, ?_⟩
    · simp [Gate.support]
    · ext x y
      rw [lift_apply]
      simp only [Gate.matrix, Matrix.of_apply]
      refine if_congr ?_ rfl rfl
      simp [eq_comm]
  | two p q h u =>
    let e : (Bool → Bool) ≃ Bool × Bool :=
      { toFun := fun a => (a false, a true)
        invFun := fun x b => cond b x.2 x.1
        left_inv := fun a => by funext b; cases b <;> rfl
        right_inv := fun x => rfl }
    refine ⟨Bool, inferInstance, inferInstance, fun b => cond b q p,
      (u : Matrix (Bool × Bool) (Bool × Bool) ℂ).submatrix e e, ?_, ?_,
      submatrix_unitary _ u.2, ?_⟩
    · intro a b hab
      cases a <;> cases b <;> simp_all [eq_comm]
    · ext w
      simp [Gate.support, eq_comm, or_comm]
    · ext x y
      rw [lift_apply]
      simp only [Gate.matrix, Matrix.of_apply]
      refine if_congr ?_ rfl rfl
      constructor
      · intro H i hi
        refine H i (fun hc => hi ⟨false, hc.symm⟩) (fun hc => hi ⟨true, hc.symm⟩)
      · intro H i h1 h2
        refine H i ?_
        rintro ⟨b, hb⟩
        cases b
        · exact h1 hb.symm
        · exact h2 hb.symm
  | fanout c T hc hT => exact hg.elim

lemma gate_commute (g g' : Gate W) (hg : g.IsStandard) (hg' : g'.IsStandard)
    (hd : Disjoint g.support g'.support) : Commute g.matrix g'.matrix := by
  obtain ⟨α, _, _, f, A, hf, hr, _, h⟩ := gate_form g hg
  obtain ⟨α', _, _, f', A', hf', hr', _, h'⟩ := gate_form g' hg'
  rw [h, h']
  refine lift_commute hf hf' (fun x y e => ?_) A A'
  have h1 : f x ∈ (g.support : Set W) := hr ▸ Set.mem_range_self x
  have h2 : f' y ∈ (g'.support : Set W) := hr' ▸ Set.mem_range_self y
  rw [← e] at h2
  exact Finset.disjoint_left.1 hd h1 h2

def mapGate (φ : W → W') (hφ : Function.Injective φ) : Gate W → Gate W'
  | .one q u => .one (φ q) u
  | .two p q h u => .two (φ p) (φ q) (hφ.ne h) u
  | .fanout c T hc hT => .fanout (φ c) (T.image φ)
      (by rw [hφ.mem_finset_image]; exact hc) (hT.image φ)

lemma mapGate_matrix (φ : W → W') (hφ : Function.Injective φ) (g : Gate W) (hg : g.IsStandard) :
    (mapGate φ hφ g).matrix = lift φ g.matrix := by
  classical
  cases g with
  | one q u =>
    ext x y
    rw [lift_apply]
    simp only [mapGate, Gate.matrix, Matrix.of_apply, Function.comp_apply]
    rw [← ite_and]
    refine if_congr ?_ rfl rfl
    constructor
    · intro H
      refine ⟨fun i hi => H i fun e => hi ⟨q, e.symm⟩, fun v hv => H _ (hφ.ne hv)⟩
    · rintro ⟨H1, H2⟩ v hv
      by_cases h : v ∈ Set.range φ
      · obtain ⟨w, rfl⟩ := h
        exact H2 w fun e => hv (congrArg φ e)
      · exact H1 v h
  | two p q h u =>
    ext x y
    rw [lift_apply]
    simp only [mapGate, Gate.matrix, Matrix.of_apply, Function.comp_apply]
    rw [← ite_and]
    refine if_congr ?_ rfl rfl
    constructor
    · intro H
      refine ⟨fun i hi => H i (fun e => hi ⟨p, e.symm⟩) (fun e => hi ⟨q, e.symm⟩),
        fun v hv hv' => H _ (hφ.ne hv) (hφ.ne hv')⟩
    · rintro ⟨H1, H2⟩ v hv hv'
      by_cases h : v ∈ Set.range φ
      · obtain ⟨w, rfl⟩ := h
        exact H2 w (fun e => hv (congrArg φ e)) (fun e => hv' (congrArg φ e))
      · exact H1 v h
  | fanout c T hc hT => exact hg.elim

def Std (c : Circuit W) : Prop := ∀ l ∈ c, ∀ g ∈ l.gates, g.IsStandard

lemma circ_append (a b : Circuit W) :
    Circuit.matrix (a ++ b) = Circuit.matrix b * Circuit.matrix a := by
  induction a with
  | nil => simp [Circuit.matrix]
  | cons l a ih =>
    rw [List.cons_append]
    simp only [Circuit.matrix]
    rw [ih, mul_assoc]

lemma size_append (a b : Circuit W) : Circuit.size (a ++ b) = Circuit.size a + Circuit.size b := by
  simp [Circuit.size]

lemma depth_append (a b : Circuit W) :
    Circuit.depth (a ++ b) = Circuit.depth a + Circuit.depth b := by
  simp [Circuit.depth]

end Gates

/-! ### Circuits on the lattice wires -/

section Lattice

variable {D q K : ℕ} {L : Fin D → ℕ}

lemma nn_standard {g : Gate (Wire L q K)} (h : IsNNGate g) : g.IsStandard := by
  cases g with
  | one q u => trivial
  | two p q h u => trivial
  | fanout c T hc hT => exact h.elim

end Lattice

/-! ### Norm estimates -/

section Norms

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

end Norms

/-! ### The ancilla embedding -/

section Iota

variable {D q K : ℕ} {L : Fin D → ℕ}

def zext (d : Dat L q → Bool) : Wire L q K → Bool := Sum.elim d fun _ => false

lemma iota_apply (w : Wire L q K → Bool) (d : Dat L q → Bool) :
    iota0 (L := L) (q := q) (K := K) w d = if w = zext d then 1 else 0 := by
  unfold iota0
  rw [Matrix.of_apply]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h1, h2⟩
    funext x
    cases x with
    | inl x => exact h1 x
    | inr a => exact h2 a
  · rintro rfl
    exact ⟨fun _ => rfl, fun _ => rfl⟩

end Iota

end OptLocalHamSim.Dev.T16
end

section
open scoped Matrix

set_option linter.unusedSectionVars false

namespace OptLocalHamSim.Dev.T5

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T16

/-! ### Monomial matrices on basis states -/

section Mono

variable {n : Type} [Fintype n] [DecidableEq n]

/-- `M |y⟩ = φ y |f y⟩`. -/
def Mono (M : Matrix n n ℂ) (f : n → n) (φ : n → ℂ) : Prop :=
  ∀ x y, M x y = if x = f y then φ y else 0

lemma Mono.mul_apply {M N : Matrix n n ℂ} {f : n → n} {φ : n → ℂ} (h : Mono M f φ) (x y : n) :
    (N * M) x y = N x (f y) * φ y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f y)]
  · rw [h, if_pos rfl]
  · intro z _ hz
    rw [h, if_neg hz, mul_zero]
  · simp

lemma Mono.mul {M N : Matrix n n ℂ} {f g : n → n} {φ ψ : n → ℂ} (hM : Mono M f φ)
    (hN : Mono N g ψ) : Mono (N * M) (g ∘ f) (fun y => ψ (f y) * φ y) := fun x y => by
  rw [hM.mul_apply, hN]
  simp [Function.comp]

lemma Mono.congr {M : Matrix n n ℂ} {f g : n → n} {φ ψ : n → ℂ} (h : Mono M f φ)
    (hf : ∀ y, f y = g y) (hφ : ∀ y, φ y = ψ y) : Mono M g ψ := fun x y => by
  rw [h, hf, hφ]

end Mono

/-! ### Gates -/

section Gates

variable {W : Type} [Fintype W] [DecidableEq W]

lemma one_apply' (t : W) (u : Matrix.unitaryGroup Bool ℂ) (x y : W → Bool) :
    (Gate.one t u).matrix x y =
      if ∀ v, v ≠ t → x v = y v then (u : Matrix Bool Bool ℂ) (x t) (y t) else 0 := rfl

lemma two_apply' (p t : W) (h : p ≠ t) (u : Matrix.unitaryGroup (Bool × Bool) ℂ) (x y : W → Bool) :
    (Gate.two p t h u).matrix x y =
      if ∀ v, v ≠ p → v ≠ t → x v = y v then
        (u : Matrix (Bool × Bool) (Bool × Bool) ℂ) (x p, x t) (y p, y t) else 0 := rfl

def diagU (d : Bool → ℂ) (hd : ∀ b, star (d b) * d b = 1) : Matrix.unitaryGroup Bool ℂ :=
  ⟨Matrix.diagonal d, by
    rw [Matrix.mem_unitaryGroup_iff']
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext b
    exact hd b⟩

lemma mono_diag (t : W) (d : Bool → ℂ) (hd : ∀ b, star (d b) * d b = 1) :
    Mono (Gate.one t (diagU d hd)).matrix id (fun y => d (y t)) := by
  intro x y
  rw [one_apply']
  show (if _ then Matrix.diagonal d (x t) (y t) else 0) = if x = y then d (y t) else 0
  by_cases h : x = y
  · subst h
    simp
  · rw [if_neg h]
    split_ifs with h1
    · refine Matrix.diagonal_apply_ne _ fun h2 => h ?_
      funext v
      by_cases hv : v = t
      · rw [hv]; exact h2
      · exact h1 v hv
    · rfl

def cx (c t : W) (y : W → Bool) : W → Bool := Function.update y t (xor (y t) (y c))

lemma mono_cnot (c t : W) (h : c ≠ t) :
    Mono (Gate.two c t h cnot).matrix (cx c t) (fun _ => 1) := by
  intro x y
  rw [two_apply']
  show (if _ then cnotMat (x c, x t) (y c, y t) else 0) = _
  unfold cnotMat
  rw [Matrix.of_apply, ← ite_and]
  refine if_congr ?_ rfl rfl
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    funext v
    unfold cx
    by_cases hv : v = t
    · rw [hv, Function.update_self]; exact h3
    · rw [Function.update_of_ne hv]
      by_cases hv' : v = c
      · rw [hv']; exact h2
      · exact h1 v hv' hv
  · rintro rfl
    refine ⟨fun v _ hv => ?_, ?_, ?_⟩
    · exact Function.update_of_ne hv _ _
    · exact Function.update_of_ne h _ _
    · exact Function.update_self _ _ _

/-- The circuit applying the listed gates one after another. -/
def seq (gs : List (Gate W)) : Circuit W :=
  gs.map fun g => ⟨[g], List.pairwise_singleton _ _⟩

noncomputable def gmat (gs : List (Gate W)) : Matrix (W → Bool) (W → Bool) ℂ :=
  Circuit.matrix (seq gs)

lemma gmat_nil : gmat ([] : List (Gate W)) = 1 := rfl

lemma gmat_cons (g : Gate W) (gs : List (Gate W)) : gmat (g :: gs) = gmat gs * g.matrix := by
  show Circuit.matrix (seq gs) * Layer.matrix ⟨[g], _⟩ = _
  simp [gmat, Layer.matrix]

lemma gmat_append (a b : List (Gate W)) : gmat (a ++ b) = gmat b * gmat a := by
  induction a with
  | nil => simp [gmat_nil]
  | cons g a ih => rw [List.cons_append, gmat_cons, gmat_cons, ih, mul_assoc]

lemma seq_depth (gs : List (Gate W)) : Circuit.depth (seq gs) = gs.length := by
  simp [seq, Circuit.depth]

lemma seq_size (gs : List (Gate W)) : Circuit.size (seq gs) = gs.length := by
  simp [seq, Circuit.size, Function.comp_def]

/-! #### The phase gadget `CCZ` -/

/-! #### Hadamard and Toffoli -/

noncomputable def hs : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

lemma hs_sq : hs * hs = 1 / 2 := by
  have : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  unfold hs
  rw [← Complex.ofReal_mul, this]
  norm_num

noncomputable def hmat : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a && b then -hs else hs

noncomputable def hU : Matrix.unitaryGroup Bool ℂ :=
  ⟨hmat, by
    rw [Matrix.mem_unitaryGroup_iff]
    have h := hs_sq
    have hr : star hs = hs := by rw [hs, Complex.star_def, Complex.conj_ofReal]
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_bool]
    simp only [Matrix.star_apply, hmat, Matrix.of_apply]
    cases a <;> cases b <;> simp [hr] <;> first
      | linear_combination 2 * h
      | ring⟩

noncomputable def gH (t : W) : Gate W := .one t hU

/-! ### Adjoint circuits -/

lemma cnot_inv : cnot⁻¹ = cnot := by
  refine inv_eq_of_mul_eq_one_right (Subtype.ext ?_)
  show cnotMat * cnotMat = 1
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [cnotMat, Matrix.mul_apply, Fintype.sum_prod_type]

def adjG : Gate W → Gate W
  | .one q u => .one q u⁻¹
  | .two p q h u => .two p q h u⁻¹
  | g => g

lemma adjG_support (g : Gate W) : (adjG g).support = g.support := by
  cases g <;> rfl

lemma adjG_matrix (g : Gate W) (hg : g.IsStandard) : (adjG g).matrix = g.matrixᴴ := by
  cases g with
  | one q u =>
    ext x y
    rw [Matrix.conjTranspose_apply, adjG, one_apply', one_apply']
    have hu : ((u⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ) =
        (u : Matrix Bool Bool ℂ)ᴴ := rfl
    rw [hu]
    by_cases h : ∀ v, v ≠ q → x v = y v
    · rw [if_pos h, if_pos (fun v hv => (h v hv).symm), Matrix.conjTranspose_apply]
    · rw [if_neg h, if_neg (fun h' => h fun v hv => (h' v hv).symm), star_zero]
  | two p q hpq u =>
    ext x y
    rw [Matrix.conjTranspose_apply, adjG, two_apply', two_apply']
    have hu : ((u⁻¹ : Matrix.unitaryGroup (Bool × Bool) ℂ) : Matrix (Bool × Bool) (Bool × Bool) ℂ) =
        (u : Matrix (Bool × Bool) (Bool × Bool) ℂ)ᴴ := rfl
    rw [hu]
    by_cases h : ∀ v, v ≠ p → v ≠ q → x v = y v
    · rw [if_pos h, if_pos (fun v h1 h2 => (h v h1 h2).symm), Matrix.conjTranspose_apply]
    · rw [if_neg h, if_neg (fun h' => h fun v h1 h2 => (h' v h1 h2).symm), star_zero]
  | fanout c T hc hT => exact hg.elim

def adjL (l : Layer W) : Layer W where
  gates := (l.gates.map adjG).reverse
  disjoint := by
    rw [List.pairwise_reverse, List.pairwise_map]
    refine l.disjoint.imp fun {a b} h => ?_
    rw [adjG_support, adjG_support]
    exact h.symm

def adjC (c : Circuit W) : Circuit W := (c.map adjL).reverse

lemma adjL_matrix (l : Layer W) (hl : ∀ g ∈ l.gates, g.IsStandard) :
    (adjL l).matrix = l.matrixᴴ := by
  unfold Layer.matrix adjL
  rw [Matrix.conjTranspose_list_prod, List.map_reverse, List.map_map, List.map_map]
  congr 2
  exact List.map_congr_left fun g hg => adjG_matrix g (hl g hg)

lemma adjC_matrix (c : Circuit W) (hc : Std c) :
    Circuit.matrix (adjC c) = (Circuit.matrix c)ᴴ := by
  induction c with
  | nil => simp [adjC, Circuit.matrix]
  | cons l c ih =>
    have e : adjC (l :: c) = adjC c ++ [adjL l] := by simp [adjC]
    rw [e, circ_append, ih (fun l' hl' => hc l' (List.mem_cons_of_mem _ hl'))]
    simp only [Circuit.matrix, one_mul]
    rw [Matrix.conjTranspose_mul, adjL_matrix l (hc l List.mem_cons_self)]

lemma adjC_depth (c : Circuit W) : Circuit.depth (adjC c) = Circuit.depth c := by
  simp [adjC, Circuit.depth]

lemma adjC_size (c : Circuit W) : Circuit.size (adjC c) = Circuit.size c := by
  simp [adjC, Circuit.size, List.map_reverse, Function.comp_def, adjL]

end Gates

/-! ### The reflection on the lattice -/

section Lattice

variable {D q K : ℕ} {L : Fin D → ℕ}

lemma adj_nnGate (g : Gate (Wire L q K)) (hg : IsNNGate g) : IsNNGate (adjG g) := by
  cases g with
  | one _ _ => trivial
  | two p p' h u =>
    obtain ⟨hu, hd⟩ := hg
    exact ⟨by rw [hu, cnot_inv], hd⟩
  | fanout _ _ _ _ => exact hg.elim

lemma adj_nn (c : Circuit (Wire L q K)) (hc : IsNN c) : IsNN (adjC c) := by
  intro l hl g hg
  rw [adjC, List.mem_reverse, List.mem_map] at hl
  obtain ⟨l0, hl0, rfl⟩ := hl
  simp only [adjL, List.mem_reverse, List.mem_map] at hg
  obtain ⟨g0, hg0, rfl⟩ := hg
  exact adj_nnGate g0 (hc l0 hl0 g0 hg0)

lemma nn_std (c : Circuit (Wire L q K)) (hc : IsNN c) : Std c :=
  fun l hl g hg => nn_standard (hc l hl g hg)

lemma nn_append {a b : Circuit (Wire L q K)} (ha : IsNN a) (hb : IsNN b) : IsNN (a ++ b) := by
  intro l hl
  rcases List.mem_append.1 hl with h | h
  · exact ha l h
  · exact hb l h

lemma l1dist_self' (x : Site L) : l1dist x x = 0 := by simp [l1dist]

lemma l1dist_comm' (x y : Site L) : l1dist x y = l1dist y x := by
  unfold l1dist
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Int.natAbs_neg, neg_sub]

section Refl

variable {Ks : ℕ} (sig : Fin Ks → Fin K) (scr : Fin (Ks + D + 1) → Fin K)

variable (hsc : Function.Injective scr) (hdj : ∀ k m, sig k ≠ scr m)

variable (hL : ∀ j, 0 < L j)

end Refl

end Lattice

end OptLocalHamSim.Dev.T5
end

section
/-!
Range-`R` circuits compile to nearest-neighbour circuits with constant overhead.

Main results: `parFamily` (circuits on disjoint wire sets run in parallel), `longCX`
(a CNOT at distance `n` as `≤ 4^n` nearest-neighbour CNOTs, intermediates restored), and
`compile` (any circuit whose CNOTs have range `≤ R` has an equal nearest-neighbour circuit with
depth `≤ kap D q K R * depth` and size `≤ 4^R * size`).
-/

set_option linter.unusedSectionVars false

open scoped Matrix

namespace OptLocalHamSim.Dev.Sel

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T5 OptLocalHamSim.Dev.T16

/-! ### Parallel composition over disjoint wire sets -/

section Par

variable {W : Type} [Fintype W] [DecidableEq W]

/-- Every gate of the circuit satisfies `P`. -/
def AllG (P : Gate W → Prop) (c : Circuit W) : Prop := ∀ l ∈ c, ∀ g ∈ l.gates, P g

/-- Standard gates with all wires in `S`. -/
def On (S : Set W) (c : Circuit W) : Prop :=
  AllG (fun g => g.IsStandard ∧ ∀ w ∈ g.support, w ∈ S) c

lemma allG_nil (P : Gate W → Prop) : AllG P ([] : Circuit W) := fun l hl => by simp at hl

lemma allG_append {P : Gate W → Prop} {a b : Circuit W} (ha : AllG P a) (hb : AllG P b) :
    AllG P (a ++ b) := fun l hl => by
  rcases List.mem_append.1 hl with h | h
  · exact ha l h
  · exact hb l h

lemma allG_tail {P : Gate W → Prop} {l : Layer W} {c : Circuit W} (h : AllG P (l :: c)) :
    AllG P c := fun l' hl' => h l' (List.mem_cons_of_mem _ hl')

lemma allG_head {P : Gate W → Prop} {l : Layer W} {c : Circuit W} (h : AllG P (l :: c)) :
    ∀ g ∈ l.gates, P g := h l List.mem_cons_self

lemma allG_mono {P Q : Gate W → Prop} {c : Circuit W} (h : AllG P c) (hPQ : ∀ g, P g → Q g) :
    AllG Q c := fun l hl g hg => hPQ g (h l hl g hg)

lemma allG_seq {P : Gate W → Prop} {gs : List (Gate W)} (h : ∀ g ∈ gs, P g) : AllG P (seq gs) := by
  intro l hl g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hl
  rw [List.mem_singleton.1 hg]
  exact h g0 hg0

/-- A layer commutes with a circuit on a disjoint wire set. -/
lemma commute_layer_circ {S T : Set W} (hST : Disjoint S T) (l : Layer W)
    (hl : ∀ g ∈ l.gates, g.IsStandard ∧ ∀ w ∈ g.support, w ∈ S) (b : Circuit W) (hb : On T b) :
    Commute (Circuit.matrix b) l.matrix := by
  induction b with
  | nil => exact Commute.one_left _
  | cons l' b ih =>
    have h' : Commute l'.matrix l.matrix := by
      refine Commute.list_prod_left _ _ fun M hM => ?_
      obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hM
      refine Commute.list_prod_right _ _ fun M hM => ?_
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hM
      have a' := allG_head hb g' hg'
      refine gate_commute g' g a'.1 (hl g hg).1 (Finset.disjoint_left.2 fun w hw hw' => ?_)
      exact Set.disjoint_left.1 hST ((hl g hg).2 w hw') (a'.2 w hw)
    simp only [Circuit.matrix]
    exact (ih (allG_tail hb)).mul_left h'

/-- Two circuits on disjoint wire sets run in parallel. -/
lemma parTwo {S T : Set W} (hST : Disjoint S T) {P : Gate W → Prop} (a b : Circuit W)
    (ha : On S a) (hb : On T b) (Pa : AllG P a) (Pb : AllG P b) :
    ∃ c : Circuit W, On (S ∪ T) c ∧ AllG P c ∧
      Circuit.depth c = max (Circuit.depth a) (Circuit.depth b) ∧
      Circuit.size c = Circuit.size a + Circuit.size b ∧
      Circuit.matrix c = Circuit.matrix a * Circuit.matrix b := by
  induction a generalizing b with
  | nil =>
    refine ⟨b, allG_mono hb fun g h => ⟨h.1, fun w hw => Or.inr (h.2 w hw)⟩, Pb, ?_, ?_, ?_⟩
    · simp [Circuit.depth]
    · simp [Circuit.size]
    · simp [Circuit.matrix]
  | cons l a ih =>
    cases b with
    | nil =>
      refine ⟨l :: a, allG_mono ha fun g h => ⟨h.1, fun w hw => Or.inl (h.2 w hw)⟩, Pa,
        ?_, ?_, ?_⟩
      · simp [Circuit.depth]
      · simp [Circuit.size]
      · simp [Circuit.matrix]
    | cons l' b =>
      obtain ⟨c, hc, hP, hd, hs, hm⟩ :=
        ih b (allG_tail ha) (allG_tail hb) (allG_tail Pa) (allG_tail Pb)
      have dis : ∀ g ∈ l.gates, ∀ g' ∈ l'.gates, Disjoint g.support g'.support := by
        intro g hg g' hg'
        refine Finset.disjoint_left.2 fun w hw hw' => ?_
        exact Set.disjoint_left.1 hST ((allG_head ha g hg).2 w hw) ((allG_head hb g' hg').2 w hw')
      let m : Layer W :=
        ⟨l.gates ++ l'.gates, List.pairwise_append.2 ⟨l.disjoint, l'.disjoint, dis⟩⟩
      have hmm : m.matrix = l.matrix * l'.matrix := by simp [m, Layer.matrix]
      have hcomm : Commute (Circuit.matrix b) l.matrix :=
        commute_layer_circ hST l (allG_head ha) b (allG_tail hb)
      refine ⟨m :: c, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · intro g hg
          rcases List.mem_append.1 hg with h | h
          · have := allG_head ha g h
            exact ⟨this.1, fun w hw => Or.inl (this.2 w hw)⟩
          · have := allG_head hb g h
            exact ⟨this.1, fun w hw => Or.inr (this.2 w hw)⟩
        · exact hc x hx
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · intro g hg
          rcases List.mem_append.1 hg with h | h
          · exact allG_head Pa g h
          · exact allG_head Pb g h
        · exact hP x hx
      · simp only [Circuit.depth, List.length_cons] at hd ⊢
        omega
      · simp only [Circuit.size, List.map_cons, List.sum_cons] at hs ⊢
        have : m.gates.length = l.gates.length + l'.gates.length := List.length_append
        omega
      · simp only [Circuit.matrix]
        rw [hm, hmm]
        simp only [mul_assoc]
        rw [← mul_assoc (Circuit.matrix b) l.matrix, hcomm.eq, mul_assoc]

/-- A family of circuits on pairwise disjoint wire sets runs in parallel. -/
lemma parFamily {ι : Type*} {P : Gate W → Prop} (l : List ι) (S : ι → Set W) (c : ι → Circuit W)
    (hS : l.Pairwise fun i j => Disjoint (S i) (S j)) (hc : ∀ i ∈ l, On (S i) (c i))
    (hP : ∀ i ∈ l, AllG P (c i)) (d : ℕ) (hd : ∀ i ∈ l, Circuit.depth (c i) ≤ d) :
    ∃ C : Circuit W, On (⋃ i ∈ l, S i) C ∧ AllG P C ∧ Circuit.depth C ≤ d ∧
      Circuit.size C = (l.map fun i => Circuit.size (c i)).sum ∧
      Circuit.matrix C = (l.map fun i => Circuit.matrix (c i)).prod := by
  induction l with
  | nil =>
    exact ⟨[], allG_nil _, allG_nil _, by simp [Circuit.depth], by simp [Circuit.size],
      by simp [Circuit.matrix]⟩
  | cons a l ih =>
    have hS' := List.pairwise_cons.1 hS
    obtain ⟨C, hOn, hPC, hdC, hsC, hmC⟩ := ih hS'.2 (fun i hi => hc i (List.mem_cons_of_mem _ hi))
      (fun i hi => hP i (List.mem_cons_of_mem _ hi))
      (fun i hi => hd i (List.mem_cons_of_mem _ hi))
    have hdis : Disjoint (S a) (⋃ i ∈ l, S i) := by
      rw [Set.disjoint_iUnion₂_right]
      exact fun i hi => hS'.1 i hi
    obtain ⟨E, hOE, hPE, hdE, hsE, hmE⟩ :=
      parTwo hdis (c a) C (hc a List.mem_cons_self) hOn (hP a List.mem_cons_self) hPC
    refine ⟨E, allG_mono hOE fun g h => ⟨h.1, fun w hw => ?_⟩, hPE, ?_, ?_, ?_⟩
    · rcases h.2 w hw with h1 | h1
      · exact Set.mem_biUnion (x := a) (List.mem_cons_self) h1
      · obtain ⟨i, hi, hw'⟩ := Set.mem_iUnion₂.1 h1
        exact Set.mem_biUnion (x := i) (List.mem_cons_of_mem _ hi) hw'
    · rw [hdE]; exact max_le (hd a List.mem_cons_self) hdC
    · rw [hsE, hsC]; simp
    · rw [hmE, hmC]; simp

end Par

/-! ### Lattice distance -/

section Geo

variable {D : ℕ} {L : Fin D → ℕ}

lemma l1dist_triangle (x y z : Site L) : l1dist x z ≤ l1dist x y + l1dist y z := by
  unfold l1dist
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by omega

lemma l1dist_coord (x y : Site L) (j : Fin D) :
    Int.natAbs ((x j : ℤ) - (y j : ℤ)) ≤ l1dist x y := by
  unfold l1dist
  exact Finset.single_le_sum (f := fun j => Int.natAbs ((x j : ℤ) - (y j : ℤ)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

/-- A first step of a geodesic. -/
lemma geodesic_step (x y : Site L) (h : 0 < l1dist x y) :
    ∃ s : Site L, l1dist x s = 1 ∧ l1dist s y + 1 = l1dist x y := by
  have hne : ∃ j, x j ≠ y j := by
    by_contra hc
    have hxy : x = y := funext fun j => not_not.1 fun hj => hc ⟨j, hj⟩
    subst hxy
    simp [l1dist] at h
  obtain ⟨j, hj⟩ := hne
  have hv : (x j : ℕ) ≠ (y j : ℕ) := fun e => hj (Fin.ext e)
  have hx := (x j).isLt
  have hy := (y j).isLt
  let v : Fin (L j) := ⟨if (x j : ℕ) < y j then (x j : ℕ) + 1 else (x j : ℕ) - 1, by
    split_ifs <;> omega⟩
  have hvv : (v : ℕ) = if (x j : ℕ) < y j then (x j : ℕ) + 1 else (x j : ℕ) - 1 := rfl
  refine ⟨Function.update x j v, ?_, ?_⟩
  · unfold l1dist
    rw [Finset.sum_eq_single j]
    · rw [Function.update_self, hvv]
      split_ifs <;> omega
    · intro i _ hi
      rw [Function.update_of_ne hi]; omega
    · simp
  · unfold l1dist
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
      ← Finset.sum_erase_add _ (fun i => Int.natAbs ((x i : ℤ) - (y i : ℤ))) (Finset.mem_univ j),
      Function.update_self, add_assoc]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    · rw [hvv]
      split_ifs <;> omega

end Geo

/-! ### CNOT at a distance -/

section Long

variable {D q K : ℕ} {L : Fin D → ℕ}

/-- A CNOT matrix is determined by its action. -/
lemma mono_unique {n : Type} [Fintype n] [DecidableEq n] {M N : Matrix n n ℂ} {f : n → n}
    {φ : n → ℂ} (hM : Mono M f φ) (hN : Mono N f φ) : M = N := by
  ext x y
  rw [hM, hN]

lemma cx_conj {W : Type} [Fintype W] [DecidableEq W] (a m b : W) (ham : a ≠ m) (hmb : m ≠ b)
    (hab : a ≠ b) (y : W → Bool) :
    cx a m (cx m b (cx a m (cx m b y))) = cx a b y := by
  funext w
  unfold cx
  by_cases hwm : w = m
  · subst hwm
    simp only [Function.update_self, Function.update_of_ne hmb, Function.update_of_ne hmb.symm,
      Function.update_of_ne hab, Function.update_of_ne ham,
      Function.update_of_ne ham.symm]
    cases y a <;> cases y w <;> rfl
  · by_cases hwb : w = b
    · subst hwb
      simp only [Function.update_self, Function.update_of_ne hmb, Function.update_of_ne hmb.symm,
        Function.update_of_ne ham, Function.update_of_ne hab]
      cases y a <;> cases y w <;> cases y m <;> rfl
    · simp only [Function.update_of_ne hwm, Function.update_of_ne hwb]

/-- A CNOT between wires at distance `≤ n` as `≤ 4^n` nearest-neighbour CNOTs acting within
distance `n` of the control. -/
lemma longCX (hq : 1 ≤ q) (n : ℕ) (a b : Wire L q K) (hab : a ≠ b)
    (hd : l1dist (wireSite a) (wireSite b) ≤ n) :
    ∃ gs : List (Gate (Wire L q K)), (∀ g ∈ gs, IsNNGate g) ∧
      (∀ g ∈ gs, ∀ w ∈ g.support, l1dist (wireSite a) (wireSite w) ≤ n) ∧
      gs.length ≤ 4 ^ n ∧ gmat gs = (Gate.two a b hab cnot).matrix := by
  have direct : ∀ (n : ℕ) (a b : Wire L q K) (hab : a ≠ b),
      l1dist (wireSite a) (wireSite b) ≤ 1 → l1dist (wireSite a) (wireSite b) ≤ n →
      ∃ gs : List (Gate (Wire L q K)), (∀ g ∈ gs, IsNNGate g) ∧
      (∀ g ∈ gs, ∀ w ∈ g.support, l1dist (wireSite a) (wireSite w) ≤ n) ∧
      gs.length ≤ 4 ^ n ∧ gmat gs = (Gate.two a b hab cnot).matrix := by
    intro n a b hab h1 hn
    refine ⟨[.two a b hab cnot], ?_, ?_, ?_, ?_⟩
    · intro g hg
      rw [List.mem_singleton.1 hg]
      exact ⟨rfl, h1⟩
    · intro g hg w hw
      rw [List.mem_singleton.1 hg] at hw
      simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · rw [l1dist_self']; omega
      · exact hn
    · exact Nat.one_le_pow _ _ (by norm_num)
    · rw [gmat_cons, gmat_nil, one_mul]
  induction n generalizing a b with
  | zero => exact direct 0 a b hab (by omega) hd
  | succ n ih =>
    by_cases h1 : l1dist (wireSite a) (wireSite b) ≤ 1
    · exact direct _ a b hab h1 hd
    obtain ⟨s, hs1, hs2⟩ := geodesic_step (wireSite a) (wireSite b) (by omega)
    let m : Wire L q K := Sum.inl (s, ⟨0, hq⟩)
    have hms : wireSite m = s := rfl
    have ham : a ≠ m := fun e => by
      rw [e, hms, l1dist_self'] at hs1; omega
    have hmb : m ≠ b := fun e => by
      rw [← e, hms] at hs2 h1; rw [l1dist_self'] at hs2; omega
    obtain ⟨gs, hnn, hball, hlen, hm⟩ := ih m b hmb (by rw [hms]; omega)
    have hnn1 : IsNNGate (Gate.two a m ham cnot) := ⟨rfl, by rw [hms]; omega⟩
    refine ⟨gs ++ [.two a m ham cnot] ++ gs ++ [.two a m ham cnot], ?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with ((h | h) | h) | h
      · exact hnn g h
      · rw [h]; exact hnn1
      · exact hnn g h
      · rw [h]; exact hnn1
    · intro g hg w hw
      have A : g ∈ gs → l1dist (wireSite a) (wireSite w) ≤ n + 1 := fun h => by
        have h2 := hball g h w hw
        have h3 := l1dist_triangle (wireSite a) (wireSite m) (wireSite w)
        rw [hms] at h2 h3
        omega
      have B : g = .two a m ham cnot → l1dist (wireSite a) (wireSite w) ≤ n + 1 := fun h => by
        rw [h] at hw
        simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · rw [l1dist_self']; omega
        · rw [hms]; omega
      simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with ((h | h) | h) | h
      exacts [A h, B h, A h, B h]
    · simp only [List.length_append, List.length_singleton]
      have : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_succ]
      omega
    · have key : Mono (gmat (gs ++ [.two a m ham cnot] ++ gs ++ [.two a m ham cnot]))
          (cx a b) (fun _ => 1) := by
        have e : gmat (gs ++ [.two a m ham cnot] ++ gs ++ [.two a m ham cnot]) =
            (Gate.two a m ham cnot).matrix * ((Gate.two m b hmb cnot).matrix *
              ((Gate.two a m ham cnot).matrix * (Gate.two m b hmb cnot).matrix)) := by
          simp only [gmat_append, gmat_cons, gmat_nil, one_mul, hm]
        rw [e]
        have h2 := mono_cnot m b hmb
        have h1 := mono_cnot a m ham
        refine (((h2.mul h1).mul h2).mul h1).congr (fun y => ?_) (fun _ => by simp)
        exact cx_conj a m b ham hmb hab y
      exact mono_unique key (mono_cnot a b hab)

end Long

/-! ### The compile theorem -/

section Compile

variable {D q K : ℕ} {L : Fin D → ℕ}

/-- A one-qubit gate, or a CNOT between wires at sites at distance `≤ R`. -/
def IsLoc (R : ℕ) : Gate (Wire L q K) → Prop
  | .one _ _ => True
  | .two p p' _ u => u = cnot ∧ l1dist (wireSite p) (wireSite p') ≤ R
  | .fanout _ _ _ _ => False

/-- The wire a gate is located at. -/
def rep : Gate (Wire L q K) → Option (Wire L q K)
  | .one w _ => some w
  | .two p _ _ _ => some p
  | .fanout c _ _ _ => some c

def Near (R : ℕ) (g g' : Gate (Wire L q K)) : Prop :=
  ∀ w ∈ rep g, ∀ w' ∈ rep g', l1dist (wireSite w) (wireSite w') ≤ 2 * R

/-- Number of colours. -/
def ncol (D q K R : ℕ) : ℕ := (q + K) * (4 * R + 1) ^ D + 1

/-- Depth overhead of `compile`. -/
def kap (D q K R : ℕ) : ℕ := ncol D q K R * 4 ^ R

lemma loc_std {R : ℕ} {g : Gate (Wire L q K)} (h : IsLoc R g) : g.IsStandard := by
  cases g with
  | one _ _ => trivial
  | two _ _ _ _ => trivial
  | fanout _ _ _ _ => exact h.elim

lemma rep_mem_support {R : ℕ} {g : Gate (Wire L q K)} (h : IsLoc R g) :
    ∃ w, rep g = some w ∧ w ∈ g.support := by
  cases g with
  | one w _ => exact ⟨w, rfl, Finset.mem_singleton_self _⟩
  | two p _ _ _ => exact ⟨p, rfl, Finset.mem_insert_self _ _⟩
  | fanout _ _ _ _ => exact h.elim

/-- The number of wires near a site. -/
lemma card_near (x : Site L) (R : ℕ) (S : Finset (Wire L q K))
    (hS : ∀ w ∈ S, l1dist x (wireSite w) ≤ 2 * R) : S.card ≤ (q + K) * (4 * R + 1) ^ D := by
  classical
  let idx : Wire L q K → Fin q ⊕ Fin K := Sum.map Prod.snd Prod.snd
  let off : Wire L q K → (Fin D → Fin (4 * R + 1)) := fun w j =>
    Fin.ofNat (4 * R + 1) ((wireSite w j : ℕ) + 2 * R - (x j : ℕ))
  have inj : Set.InjOn (fun w => (idx w, off w)) S := by
    intro w hw w' hw' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hsite : wireSite w = wireSite w' := by
      funext j
      have a := le_trans (l1dist_coord x (wireSite w) j) (hS w hw)
      have b := le_trans (l1dist_coord x (wireSite w') j) (hS w' hw')
      have := congrArg Fin.val (congrFun h2 j)
      simp only [off, Fin.val_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact Fin.ext (by omega)
    rcases w with ⟨s, i⟩ | ⟨s, i⟩ <;> rcases w' with ⟨s', i'⟩ | ⟨s', i'⟩ <;>
      simp only [idx, Sum.map_inl, Sum.map_inr, wireSite, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq] at h1 hsite
    · rw [hsite, h1]
    · rw [hsite, h1]
  have := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset
    ((Fin q ⊕ Fin K) × (Fin D → Fin (4 * R + 1))))) (fun w => (idx w, off w))
    (fun _ _ => Finset.mem_univ _) inj
  simpa [Fintype.card_prod, Fintype.card_sum] using this

/-- Greedy colouring of one layer: split it into `ncol` classes of pairwise far gates. -/
lemma colour (R : ℕ) (l : List (Gate (Wire L q K))) (hl : ∀ g ∈ l, IsLoc R g)
    (hdis : l.Pairwise fun g h => Disjoint g.support h.support) :
    ∃ col : List (Fin (ncol D q K R) × Gate (Wire L q K)), col.map Prod.snd = l ∧
      col.Pairwise fun a b => a.1 = b.1 → ¬ Near R a.2 b.2 := by
  classical
  induction l with
  | nil => exact ⟨[], rfl, List.Pairwise.nil⟩
  | cons g l ih =>
    have hd := List.pairwise_cons.1 hdis
    obtain ⟨col, hmap, hpw⟩ := ih (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')) hd.2
    obtain ⟨w, hw, _⟩ := rep_mem_support (hl g List.mem_cons_self)
    -- colours used near `g`
    let near : List (Fin (ncol D q K R) × Gate (Wire L q K)) :=
      col.filter fun a => decide (Near R g a.2)
    let used : Finset (Fin (ncol D q K R)) := (near.map Prod.fst).toFinset
    have hused : used.card < ncol D q K R := by
      have h1 : used.card ≤ near.length := by
        refine le_trans (List.toFinset_card_le _) ?_
        rw [List.length_map]
      let reps : List (Wire L q K) := near.filterMap fun a => rep a.2
      have hmem : ∀ a ∈ near, a.2 ∈ l ∧ Near R g a.2 := by
        intro a ha
        obtain ⟨ha1, ha2⟩ := List.mem_filter.1 ha
        exact ⟨hmap ▸ List.mem_map_of_mem (f := Prod.snd) ha1, of_decide_eq_true ha2⟩
      have hlen : reps.length = near.length := by
        have : ∀ s : List (Fin (ncol D q K R) × Gate (Wire L q K)), (∀ a ∈ s, a.2 ∈ l) →
            (s.filterMap fun a => rep a.2).length = s.length := by
          intro s hs
          induction s with
          | nil => rfl
          | cons a s ihs =>
            obtain ⟨w', hw', _⟩ := rep_mem_support
              (hl a.2 (List.mem_cons_of_mem _ (hs a List.mem_cons_self)))
            rw [List.filterMap_cons_some (f := fun a : Fin (ncol D q K R) × Gate (Wire L q K) =>
              rep a.2) (b := w') hw']
            simp [ihs fun b hb => hs b (List.mem_cons_of_mem _ hb)]
        exact this near fun a ha => (hmem a ha).1
      have hnd : reps.Nodup := by
        have hnear : near.Pairwise fun a b => Disjoint a.2.support b.2.support := by
          have : col.Pairwise fun a b => Disjoint a.2.support b.2.support := by
            have h := hd.2
            rw [← hmap, List.pairwise_map] at h
            exact h
          exact this.sublist List.filter_sublist
        refine List.Pairwise.filterMap _ (R := fun a b => Disjoint a.2.support b.2.support ∧
          a.2 ∈ l ∧ b.2 ∈ l) ?_ ?_
        · rintro a b ⟨hab, ha, hb⟩ x hx y hy e
          obtain ⟨x', hx', hxs⟩ := rep_mem_support (hl a.2 (List.mem_cons_of_mem _ ha))
          obtain ⟨y', hy', hys⟩ := rep_mem_support (hl b.2 (List.mem_cons_of_mem _ hb))
          rw [hx'] at hx
          rw [hy'] at hy
          cases hx
          cases hy
          exact Finset.disjoint_left.1 hab hxs (e ▸ hys)
        · exact hnear.imp_of_mem fun ha hb h => ⟨h, (hmem _ ha).1, (hmem _ hb).1⟩
      have h2 : reps.toFinset.card ≤ (q + K) * (4 * R + 1) ^ D := by
        refine card_near (wireSite w) R _ fun w' hw' => ?_
        rw [List.mem_toFinset] at hw'
        obtain ⟨a, ha, haw⟩ := List.mem_filterMap.1 hw'
        exact (hmem a ha).2 w hw w' haw
      rw [List.toFinset_card_of_nodup hnd, hlen] at h2
      exact lt_of_le_of_lt (le_trans h1 h2) (Nat.lt_succ_self _)
    obtain ⟨i, hi⟩ : ∃ i, i ∉ used := by
      by_contra hc
      have : used = Finset.univ :=
        Finset.eq_univ_of_forall fun i => not_not.1 fun h => hc ⟨i, h⟩
      rw [this, Finset.card_univ, Fintype.card_fin] at hused
      omega
    refine ⟨(i, g) :: col, by simp [hmap], List.pairwise_cons.2 ⟨fun a ha e hn => hi ?_, hpw⟩⟩
    refine List.mem_toFinset.2 (List.mem_map.2 ⟨a, ?_, e.symm⟩)
    exact List.mem_filter.2 ⟨ha, decide_eq_true hn⟩

/-- The nearest-neighbour gadget of one range-`R` gate. -/
lemma gadget (hq : 1 ≤ q) (R : ℕ) (g : Gate (Wire L q K)) (hg : IsLoc R g) :
    ∃ gs : List (Gate (Wire L q K)), (∀ g' ∈ gs, IsNNGate g') ∧
      (∀ g' ∈ gs, ∀ w' ∈ g'.support, ∀ w ∈ rep g, l1dist (wireSite w) (wireSite w') ≤ R) ∧
      gs.length ≤ 4 ^ R ∧ gmat gs = g.matrix := by
  cases g with
  | one w u =>
    refine ⟨[.one w u], ?_, ?_, Nat.one_le_pow _ _ (by norm_num), ?_⟩
    · intro g' hg'
      rw [List.mem_singleton.1 hg']; trivial
    · intro g' hg' w' hw' v hv
      rw [List.mem_singleton.1 hg'] at hw'
      simp only [Gate.support, Finset.mem_singleton] at hw'
      cases hv
      rw [hw', l1dist_self']; omega
    · rw [gmat_cons, gmat_nil, one_mul]
  | two a b hab u =>
    obtain ⟨hu, hd⟩ := hg
    obtain ⟨gs, h1, h2, h3, h4⟩ := longCX hq R a b hab hd
    refine ⟨gs, h1, ?_, h3, by rw [h4, hu]⟩
    intro g' hg' w' hw' v hv
    cases hv
    exact h2 g' hg' w' hw'
  | fanout _ _ _ _ => exact hg.elim

lemma nn_loc1 {g : Gate (Wire L q K)} (h : IsNNGate g) : IsLoc 1 g := by
  cases g with
  | one _ _ => trivial
  | two _ _ _ _ => exact h
  | fanout _ _ _ _ => exact h.elim

/-- One range-`R` layer as a nearest-neighbour circuit. -/
lemma compileLayer (hq : 1 ≤ q) (R : ℕ) (l : Layer (Wire L q K)) (hl : ∀ g ∈ l.gates, IsLoc R g) :
    ∃ C : Circuit (Wire L q K), IsNN C ∧ Circuit.depth C ≤ kap D q K R ∧
      Circuit.size C ≤ 4 ^ R * l.gates.length ∧ Circuit.matrix C = l.matrix := by
  classical
  obtain ⟨col, hmap, hpw⟩ := colour R l.gates hl l.disjoint
  have hmem : ∀ a ∈ col, a.2 ∈ l.gates := fun a ha =>
    hmap ▸ List.mem_map_of_mem (f := Prod.snd) ha
  have G : ∀ a : Fin (ncol D q K R) × Gate (Wire L q K), a.2 ∈ l.gates →
      ∃ gs : List (Gate (Wire L q K)), (∀ g' ∈ gs, IsNNGate g') ∧
      (∀ g' ∈ gs, ∀ w' ∈ g'.support, ∀ w ∈ rep a.2, l1dist (wireSite w) (wireSite w') ≤ R) ∧
      gs.length ≤ 4 ^ R ∧ gmat gs = a.2.matrix := fun a ha => gadget hq R a.2 (hl a.2 ha)
  choose! gs g1 g2 g3 g4 using G
  let S : Fin (ncol D q K R) × Gate (Wire L q K) → Set (Wire L q K) := fun a =>
    {w' | ∀ w ∈ rep a.2, l1dist (wireSite w) (wireSite w') ≤ R}
  -- the classes of colour in `I`
  have cls : ∀ I : List (Fin (ncol D q K R)),
      ∃ C : Circuit (Wire L q K), IsNN C ∧ Circuit.depth C ≤ I.length * 4 ^ R ∧
        Circuit.size C ≤ (I.map fun i =>
          4 ^ R * (col.filter fun a => decide (a.1 = i)).length).sum ∧
        Circuit.matrix C = (I.reverse.map fun i =>
          ((col.filter fun a => decide (a.1 = i)).map fun a => a.2.matrix).prod).prod := by
    intro I
    induction I with
    | nil => exact ⟨[], fun l hl => by simp at hl, by simp [Circuit.depth],
        by simp [Circuit.size], by simp [Circuit.matrix]⟩
    | cons i I ih =>
      obtain ⟨C, hn, hdC, hsC, hmC⟩ := ih
      let F := col.filter fun a => decide (a.1 = i)
      have hF : ∀ a ∈ F, a.2 ∈ l.gates ∧ a.1 = i := fun a ha => by
        obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
        exact ⟨hmem a h1, of_decide_eq_true h2⟩
      have hSdis : F.Pairwise fun a b => Disjoint (S a) (S b) := by
        have h1 : F.Pairwise fun a b => a.1 = b.1 → ¬ Near R a.2 b.2 :=
          hpw.sublist List.filter_sublist
        refine h1.imp_of_mem fun {a b} ha hb h => ?_
        have hfar := h (by rw [(hF a ha).2, (hF b hb).2])
        refine Set.disjoint_left.2 fun w' hwa hwb => hfar fun w hw v hv => ?_
        have e1 := hwa w hw
        have e2 := hwb v hv
        rw [l1dist_comm'] at e2
        have := l1dist_triangle (wireSite w) (wireSite w') (wireSite v)
        omega
      obtain ⟨E, _, hEn, hdE, hsE, hmE⟩ := parFamily (P := IsNNGate) F S (fun a => seq (gs a))
        hSdis
        (fun a ha => allG_seq fun g' hg' => ⟨nn_standard (g1 a (hF a ha).1 g' hg'),
          fun w' hw' => g2 a (hF a ha).1 g' hg' w' hw'⟩)
        (fun a ha => allG_seq (g1 a (hF a ha).1)) (4 ^ R)
        (fun a ha => by rw [seq_depth]; exact g3 a (hF a ha).1)
      refine ⟨E ++ C, nn_append hEn hn, ?_, ?_, ?_⟩
      · rw [depth_append, List.length_cons, add_mul, one_mul, add_comm]
        exact add_le_add hdC hdE
      · rw [size_append, List.map_cons, List.sum_cons]
        refine add_le_add ?_ hsC
        rw [hsE]
        show (F.map fun a => Circuit.size (seq (gs a))).sum ≤ 4 ^ R * F.length
        have := List.sum_le_card_nsmul (F.map fun a => Circuit.size (seq (gs a))) (4 ^ R)
          (fun x hx => by
            obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
            rw [seq_size]; exact g3 a (hF a ha).1)
        simpa [mul_comm] using this
      · rw [circ_append, hmC, hmE, List.reverse_cons, List.map_append, List.prod_append]
        congr 1
        rw [List.map_singleton, List.prod_singleton]
        exact congrArg List.prod (List.map_congr_left fun a ha => g4 a (hF a ha).1)
  obtain ⟨C, hn, hdC, hsC, hmC⟩ := cls (List.finRange (ncol D q K R))
  -- the classes are a rearrangement of the layer
  have perm : ∀ I : List (Fin (ncol D q K R)), I.Nodup →
      (I.flatMap fun i => col.filter fun a => decide (a.1 = i)).Perm
        (col.filter fun a => decide (a.1 ∈ I)) := by
    intro I
    induction I with
    | nil => intro _; simp
    | cons i I ih =>
      intro hnd
      have hi := (List.nodup_cons.1 hnd).1
      rw [List.flatMap_cons]
      refine (List.Perm.append_left _ (ih (List.nodup_cons.1 hnd).2)).trans ?_
      have h := List.filter_append_perm (fun a => decide (a.1 = i))
        (col.filter fun a => decide (a.1 ∈ i :: I))
      rw [List.filter_filter, List.filter_filter] at h
      refine List.Perm.trans (List.Perm.of_eq ?_) h
      congr 1
      · refine List.filter_congr fun a _ => ?_
        by_cases e : a.1 = i <;> simp [e]
      · refine List.filter_congr fun a _ => ?_
        by_cases e : a.1 = i
        · simp [e, hi]
        · simp [e]
  have hperm : ((List.finRange (ncol D q K R)).reverse.flatMap fun i =>
      col.filter fun a => decide (a.1 = i)).Perm col := by
    refine (perm _ (List.nodup_reverse.2 (List.nodup_finRange _))).trans (List.Perm.of_eq ?_)
    exact List.filter_eq_self.2 fun a _ => decide_eq_true (List.mem_reverse.2 (List.mem_finRange _))
  refine ⟨C, hn, ?_, ?_, ?_⟩
  · rwa [List.length_finRange] at hdC
  · refine le_trans hsC ?_
    have hlen := (perm _ (List.nodup_finRange (ncol D q K R))).length_eq
    rw [List.filter_eq_self.2 (fun a _ => decide_eq_true (List.mem_finRange _)),
      List.length_flatMap] at hlen
    rw [List.sum_map_mul_left, hlen, ← hmap, List.length_map]
  · rw [hmC]
    have e1 : ((List.finRange (ncol D q K R)).reverse.map fun i =>
        ((col.filter fun a => decide (a.1 = i)).map fun a => a.2.matrix).prod).prod =
        (((List.finRange (ncol D q K R)).reverse.flatMap fun i =>
          col.filter fun a => decide (a.1 = i)).map fun a => a.2.matrix).prod := by
      rw [List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
      rfl
    have e2 : l.matrix = (col.map fun a => a.2.matrix).prod := by
      unfold Layer.matrix
      rw [← hmap, List.map_map]
      rfl
    rw [e1, e2]
    refine List.Perm.prod_eq' (hperm.map _) ?_
    rw [List.pairwise_map]
    have hcom : ∀ a ∈ col, ∀ b ∈ col, Commute a.2.matrix b.2.matrix := by
      intro a ha b hb
      by_cases e : a.2 = b.2
      · rw [e]
      refine gate_commute _ _ (loc_std (hl _ (hmem a ha))) (loc_std (hl _ (hmem b hb))) ?_
      have : Std.Symm (fun g h : Gate (Wire L q K) => Disjoint g.support h.support) :=
        ⟨fun _ _ h => h.symm⟩
      exact List.Pairwise.forall l.disjoint (hmem a ha) (hmem b hb) e
    exact List.pairwise_of_forall_mem_list fun a ha b hb =>
      hcom a (hperm.mem_iff.1 ha) b (hperm.mem_iff.1 hb)

/-- **Compile theorem.** -/
theorem compile (hq : 1 ≤ q) (R : ℕ) (c : Circuit (Wire L q K)) (hc : AllG (IsLoc R) c) :
    ∃ C : Circuit (Wire L q K), IsNN C ∧ Circuit.depth C ≤ kap D q K R * Circuit.depth c ∧
      Circuit.size C ≤ 4 ^ R * Circuit.size c ∧ Circuit.matrix C = Circuit.matrix c := by
  induction c with
  | nil => exact ⟨[], fun l hl => by simp at hl, by simp [Circuit.depth],
      by simp [Circuit.size], rfl⟩
  | cons l c ih =>
    obtain ⟨C, hn, hd, hs, hm⟩ := ih (allG_tail hc)
    obtain ⟨E, en, ed, es, em⟩ := compileLayer hq R l (allG_head hc)
    refine ⟨E ++ C, nn_append en hn, ?_, ?_, ?_⟩
    · rw [depth_append]
      have : Circuit.depth (l :: c) = Circuit.depth c + 1 := rfl
      rw [this, mul_add, mul_one, add_comm (kap D q K R * _)]
      exact add_le_add ed hd
    · rw [size_append]
      have : Circuit.size (l :: c) = l.gates.length + Circuit.size c := by
        simp [Circuit.size]
      rw [this, mul_add]
      exact add_le_add es hs
    · rw [circ_append, hm, em]
      rfl

end Compile

end OptLocalHamSim.Dev.Sel
end

section
/-!
Operator calculus for circuits that touch the data: `Acts P M f V` says that on every ancilla basis
state `z` with `P z`, `M * emb q z = emb q (f z) * V z`.

Gadgets: `cdiag` (controlled diagonal), `cpauli` (controlled Pauli string), `cexp` (controlled
Pauli exponential, using one clean ancilla that records the eigenvalue).
-/

set_option linter.unusedSectionVars false

open scoped Matrix

namespace OptLocalHamSim.Dev.Sel

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T5 OptLocalHamSim.Dev.T16

variable {D q K : ℕ} {L : Fin D → ℕ}

abbrev Z (L : Fin D → ℕ) (K : ℕ) : Type := Anc L K → Bool

/-- The basis state with data `d` and ancillas `z`. -/
abbrev st (d : Dat L q → Bool) (z : Z L K) : Wire L q K → Bool := Sum.elim d z

/-- `|z⟩_anc ⊗ I`. -/
def emb (q : ℕ) (z : Z L K) : Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ :=
  Matrix.of fun w d => if w = st d z then 1 else 0

lemma mul_emb (M : Matrix (Wire L q K → Bool) (Wire L q K → Bool) ℂ) (z : Z L K) (w : Wire L q K → Bool) (d : Dat L q → Bool) :
    (M * emb q z : Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) w d = M w (st d z) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (st d z)]
  · simp [emb]
  · intro v _ hv
    simp [emb, hv]
  · simp

lemma emb_mul (V : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) (z : Z L K) (w : Wire L q K → Bool) (d : Dat L q → Bool) :
    (emb q z * V : Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) w d =
      if w ∘ Sum.inr = z then V (w ∘ Sum.inl) d else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : w ∘ Sum.inr = z
  · rw [if_pos h, Finset.sum_eq_single (w ∘ Sum.inl)]
    · have : w = st (w ∘ Sum.inl) z := by
        rw [← h]; exact (Sum.elim_comp_inl_inr w).symm
      rw [emb, Matrix.of_apply, if_pos this, one_mul]
    · intro v _ hv
      rw [emb, Matrix.of_apply, if_neg, zero_mul]
      intro e
      apply hv
      rw [e]; rfl
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [emb, Matrix.of_apply, if_neg, zero_mul]
    intro e
    apply h
    rw [e]; rfl

/-- `M` maps `|z⟩ ⊗ ψ` to `|f z⟩ ⊗ V z ψ` whenever `P z`. -/
def Acts (P : Z L K → Prop) (M : Matrix (Wire L q K → Bool) (Wire L q K → Bool) ℂ) (f : Z L K → Z L K) (V : Z L K → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) : Prop :=
  ∀ z, P z → (M * emb q z : Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) =
    (emb q (f z) * V z : Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ)

lemma Acts.one (P : Z L K → Prop) : Acts (q := q) P 1 id (fun _ => 1) := fun z _ => by
  rw [Matrix.one_mul, Matrix.mul_one]; rfl

lemma Acts.mul {P Q : Z L K → Prop} {M N : Matrix (Wire L q K → Bool) (Wire L q K → Bool) ℂ} {f g : Z L K → Z L K}
    {V U : Z L K → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ} (hM : Acts P M f V) (hN : Acts Q N g U) (h : ∀ z, P z → Q (f z)) :
    Acts P (N * M) (g ∘ f) (fun z => U (f z) * V z) := fun z hz => by
  rw [Matrix.mul_assoc, hM z hz, ← Matrix.mul_assoc, hN _ (h z hz), Matrix.mul_assoc]
  rfl

lemma Acts.congr {P Q : Z L K → Prop} {M N : Matrix (Wire L q K → Bool) (Wire L q K → Bool) ℂ} {f g : Z L K → Z L K}
    {V U : Z L K → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ} (h : Acts P M f V) (hQ : ∀ z, Q z → P z) (hM : N = M)
    (hf : ∀ z, Q z → g z = f z) (hV : ∀ z, Q z → U z = V z) : Acts Q N g U := fun z hz => by
  rw [hM, h z (hQ z hz), hf z hz, hV z hz]

/-- A monomial wire matrix that moves ancillas by `f` and data by a data monomial. -/
lemma Acts.of_mono {P : Z L K → Prop} {M : Matrix (Wire L q K → Bool) (Wire L q K → Bool) ℂ}
    {F : (Wire L q K → Bool) → (Wire L q K → Bool)} {φ : (Wire L q K → Bool) → ℂ}
    (hM : Mono M F φ) (f : Z L K → Z L K) (V : Z L K → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ)
    (g : Z L K → (Dat L q → Bool) → (Dat L q → Bool)) (c : Z L K → (Dat L q → Bool) → ℂ)
    (hV : ∀ z, P z → Mono (V z) (g z) (c z))
    (hF : ∀ z d, P z → F (st d z) = st (g z d) (f z))
    (hφ : ∀ z d, P z → φ (st d z) = c z d) : Acts P M f V := fun z hz => by
  ext w d
  rw [mul_emb, emb_mul, hM, hF z d hz, hφ z d hz]
  have e : (w = st (g z d) (f z)) ↔ (w ∘ Sum.inr = f z ∧ w ∘ Sum.inl = g z d) := by
    constructor
    · intro h; rw [h]; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      rw [← h1, ← h2]; exact (Sum.elim_comp_inl_inr w).symm
  rw [if_congr e rfl rfl, ite_and]
  split_ifs with h1 h2
  · rw [hV z hz, if_pos h2]
  · rw [hV z hz, if_neg h2]
  · rfl

/-- A monomial wire matrix that does not touch the data. -/
lemma Acts.of_anc {P : Z L K → Prop} {M : Matrix (Wire L q K → Bool) (Wire L q K → Bool) ℂ}
    {F : (Wire L q K → Bool) → (Wire L q K → Bool)} {φ : (Wire L q K → Bool) → ℂ}
    (hM : Mono M F φ) (f : Z L K → Z L K) (c : Z L K → ℂ)
    (hF : ∀ z d, P z → F (st d z) = st d (f z))
    (hφ : ∀ z d, P z → φ (st d z) = c z) : Acts P M f (fun z => c z • 1) := by
  refine Acts.of_mono hM f _ (fun _ => id) (fun z _ => c z) (fun z _ x y => ?_) hF hφ
  rw [Matrix.smul_apply, Matrix.one_apply]
  simp

/-- A data operator. -/
lemma Acts.data (P : Z L K → Prop) (A : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) :
    Acts (q := q) P (lift (Sum.inl : Dat L q → Wire L q K) A) id (fun _ => A) := fun z _ => by
  ext w d
  rw [mul_emb, emb_mul, lift_apply]
  have e : (∀ i, i ∉ Set.range (Sum.inl : Dat L q → Wire L q K) → w i = st d z i) ↔
      w ∘ Sum.inr = z := by
    constructor
    · intro h
      funext a
      exact h (Sum.inr a) (by simp)
    · intro h i hi
      rcases i with i | i
      · exact (hi ⟨i, rfl⟩).elim
      · exact congrFun h i
  exact if_congr e rfl rfl

/-- A one-qubit gate on a data qubit. -/
lemma Acts.dataGate (P : Z L K → Prop) (t : Dat L q) (u : Matrix.unitaryGroup Bool ℂ) :
    Acts (q := q) P (Gate.one (Sum.inl t : Wire L q K) u).matrix id
      (fun _ => (Gate.one t u).matrix) := by
  have h : (Gate.one (Sum.inl t : Wire L q K) u).matrix =
      lift (Sum.inl : Dat L q → Wire L q K) (Gate.one t u).matrix :=
    mapGate_matrix (Sum.inl : Dat L q → Wire L q K) Sum.inl_injective (.one t u) trivial
  rw [h]
  exact Acts.data P _

/-- A one-qubit gate on an ancilla produces a superposition. -/
lemma one_emb (a : Anc L K) (u : Matrix.unitaryGroup Bool ℂ) (z : Z L K) :
    ((Gate.one (Sum.inr a : Wire L q K) u).matrix * emb q z :
      Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) =
      ∑ c : Bool, (u : Matrix Bool Bool ℂ) c (z a) •
        (emb q (Function.update z a c) : Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) := by
  ext w d
  rw [mul_emb, one_apply', Matrix.sum_apply]
  have key : ∀ c : Bool, w = st d (Function.update z a c) ↔
      (c = w (Sum.inr a) ∧ ∀ v, v ≠ Sum.inr a → w v = st d z v) := by
    intro c
    unfold st
    rw [Sum.elim_update_right]
    constructor
    · intro h
      refine ⟨?_, fun v hv => ?_⟩
      · rw [h, Function.update_self]
      · rw [h, Function.update_of_ne hv]
    · rintro ⟨h1, h2⟩
      funext v
      by_cases hv : v = Sum.inr a
      · rw [hv, Function.update_self, h1]
      · rw [Function.update_of_ne hv]; exact h2 v hv
  simp only [Matrix.smul_apply, emb, Matrix.of_apply, key, smul_eq_mul, mul_ite, mul_one,
    mul_zero, ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

/-! ### Controlled diagonal gates -/

section CDiag

variable {W : Type} [Fintype W] [DecidableEq W]

noncomputable def ex (t : ℝ) : ℂ := Complex.exp (Complex.I * t)

lemma ex_add (s t : ℝ) : ex (s + t) = ex s * ex t := by
  unfold ex; rw [← Complex.exp_add]; push_cast; ring_nf

lemma ex_zero : ex 0 = 1 := by simp [ex]

lemma ex_star_mul (t : ℝ) : star (ex t) * ex t = 1 := by
  unfold ex
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  norm_num

noncomputable def gPh (t : W) (θ : Bool → ℝ) : Gate W :=
  .one t (diagU (fun b => ex (θ b)) fun b => ex_star_mul (θ b))

lemma mono_gPh (t : W) (θ : Bool → ℝ) :
    Mono (gPh t θ).matrix id (fun y => ex (θ (y t))) := mono_diag _ _ _

/-- Apply `diag(e^{iθ₀}, e^{iθ₁})` to `t` when `a` is set. -/
noncomputable def cdiag (a t : W) (h : a ≠ t) (θ : Bool → ℝ) : List (Gate W) :=
  [gPh t (fun x => if x then 0 else (θ false - θ true) / 2), .two a t h cnot,
    gPh t (fun x => if x then 0 else -((θ false - θ true) / 2)), .two a t h cnot,
    gPh a (fun x => if x then (θ false + θ true) / 2 else 0)]

lemma mono_cdiag (a t : W) (h : a ≠ t) (θ : Bool → ℝ) :
    Mono (gmat (cdiag a t h θ)) id (fun y => if y a then ex (θ (y t)) else 1) := by
  have key := ((((mono_gPh t (fun x => if x then 0 else (θ false - θ true) / 2)).mul
    (mono_cnot a t h)).mul (mono_gPh t (fun x => if x then 0 else -((θ false - θ true) / 2)))).mul
    (mono_cnot a t h)).mul (mono_gPh a (fun x => if x then (θ false + θ true) / 2 else 0))
  have e : gmat (cdiag a t h θ) =
      (gPh a (fun x => if x then (θ false + θ true) / 2 else 0)).matrix *
      ((Gate.two a t h cnot).matrix *
      ((gPh t (fun x => if x then 0 else -((θ false - θ true) / 2))).matrix *
      ((Gate.two a t h cnot).matrix *
      (gPh t (fun x => if x then 0 else (θ false - θ true) / 2)).matrix))) := by
    simp only [cdiag, gmat_cons, gmat_nil, one_mul, mul_assoc]
  rw [e]
  have cc : ∀ y : W → Bool, cx a t (cx a t y) = y := by
    intro y
    funext v
    unfold cx
    by_cases hv : v = t
    · subst hv
      rw [Function.update_self, Function.update_self, Function.update_of_ne h]
      cases y v <;> cases y a <;> rfl
    · rw [Function.update_of_ne hv, Function.update_of_ne hv]
  refine key.congr (fun y => ?_) (fun y => ?_)
  · exact cc y
  · have h1 : cx a t y t = xor (y t) (y a) := Function.update_self _ _ _
    have h2 : cx a t y a = y a := Function.update_of_ne h _ _
    simp only [Function.comp_apply, id, cc, h1, mul_one, one_mul]
    simp only [← ex_add]
    cases ha : y a <;> cases ht : y t <;>
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, if_true,
        Bool.false_eq_true, if_false] <;>
      first
      | (rw [← ex_zero]; congr 1; ring)
      | (congr 1; ring)

end CDiag

/-! ### Controlled Pauli strings -/

section CPauli

noncomputable def sU : Matrix.unitaryGroup Bool ℂ :=
  diagU (fun b => if b then Complex.I else 1) fun b => by cases b <;> simp

/-- `u_k X u_k† = σ_k`. -/
noncomputable def basisU (k : Fin 4) : Matrix.unitaryGroup Bool ℂ :=
  if k = 2 then sU else if k = 3 then hU else 1

noncomputable def pauliU (k : Fin 4) : Matrix.unitaryGroup Bool ℂ :=
  ⟨pauliMat k, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_bool]
    simp only [Matrix.star_apply, pauliMat, Matrix.of_apply]
    fin_cases k <;> cases a <;> cases b <;> simp⟩

/-- Apply `σ_k` to the data qubit `t` when the ancilla `a` is set. -/
noncomputable def cp1 (a : Anc L K) (t : Dat L q) (k : Fin 4) : List (Gate (Wire L q K)) :=
  if k = 0 then [] else
    [.one (Sum.inl t) (basisU k)⁻¹, .two (Sum.inr a) (Sum.inl t) (by simp) cnot,
      .one (Sum.inl t) (basisU k)]

/-- `X_t` when the bit is set. -/
noncomputable def xIf (b : Bool) (t : Dat L q) : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ :=
  if b then (Gate.one t (pauliU 1)).matrix else 1

lemma mono_xIf (b : Bool) (t : Dat L q) :
    Mono (xIf b t) (fun d => Function.update d t (xor (d t) b)) (fun _ => 1) := by
  intro x y
  unfold xIf
  cases b
  · simp only [Bool.false_eq_true, if_false, Bool.xor_false, Function.update_eq_self,
      Matrix.one_apply]
  · simp only [if_true, Bool.xor_true]
    rw [one_apply']
    have : (x = Function.update y t (!y t)) ↔ ((∀ v, v ≠ t → x v = y v) ∧ x t = !y t) := by
      constructor
      · intro h
        exact ⟨fun v hv => by rw [h, Function.update_of_ne hv], by rw [h, Function.update_self]⟩
      · rintro ⟨h1, h2⟩
        funext v
        by_cases hv : v = t
        · rw [hv, Function.update_self, h2]
        · rw [Function.update_of_ne hv, h1 v hv]
    rw [if_congr this rfl rfl, ite_and]
    refine if_congr Iff.rfl ?_ rfl
    show pauliMat 1 (x t) (y t) = _
    unfold pauliMat
    rw [Matrix.of_apply]
    cases x t <;> cases y t <;> simp

lemma acts_cx (P : Z L K → Prop) (a : Anc L K) (t : Dat L q) :
    Acts (q := q) P (Gate.two (Sum.inr a : Wire L q K) (Sum.inl t) (by simp) cnot).matrix id
      (fun z => xIf (z a) t) := by
  refine Acts.of_mono (mono_cnot _ _ _) id _ _ _ (fun z _ => mono_xIf (z a) t)
    (fun z d _ => ?_) (fun _ _ _ => rfl)
  unfold cx st
  rw [Sum.elim_update_left]
  rfl

lemma basis_conj (k : Fin 4) (hk : k ≠ 0) :
    (basisU k : Matrix Bool Bool ℂ) * pauliMat 1 * ((basisU k)⁻¹ : Matrix.unitaryGroup Bool ℂ) =
      pauliMat k := by
  have hi : (((basisU k)⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ) =
      (basisU k : Matrix Bool Bool ℂ)ᴴ := rfl
  rw [hi]
  have hs2 : hs * hs = 1 / 2 := hs_sq
  have hr : star hs = hs := by rw [hs, Complex.star_def, Complex.conj_ofReal]
  have h1 : ((1 : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ) = 1 := rfl
  ext a b
  simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply]
  unfold basisU
  fin_cases k
  · exact (hk rfl).elim
  · simp only [Fin.reduceFinMk, Fin.reduceEq, if_false, h1, Matrix.one_apply, pauliMat,
      Matrix.of_apply]
    cases a <;> cases b <;> simp
  · simp only [Fin.reduceFinMk, if_true, sU, diagU, Matrix.diagonal_apply, pauliMat,
      Matrix.of_apply, Fin.reduceEq, if_false]
    cases a <;> cases b <;> simp
  · simp only [Fin.reduceFinMk, Fin.reduceEq, if_false, if_true, hU, hmat, pauliMat,
      Matrix.of_apply]
    cases a <;> cases b <;> simp [hr] <;> first
      | linear_combination 2 * hs2
      | linear_combination (-2 : ℂ) * hs2
      | ring

lemma one_mul_one {W : Type} [Fintype W] [DecidableEq W] (t : W)
    (u v : Matrix.unitaryGroup Bool ℂ) :
    (Gate.one t u).matrix * (Gate.one t v).matrix = (Gate.one t (u * v)).matrix := by
  have h : ∀ w : Matrix.unitaryGroup Bool ℂ, (Gate.one t w).matrix =
      lift (fun _ : Unit => t) (Matrix.of fun x y => (w : Matrix Bool Bool ℂ) (x ()) (y ())) := by
    intro w
    ext x y
    rw [lift_apply, one_apply']
    refine if_congr ?_ rfl rfl
    constructor
    · intro H i hi
      exact H i fun e => hi ⟨(), e.symm⟩
    · intro H i hi
      exact H i (by rintro ⟨_, e⟩; exact hi e.symm)
  rw [h, h, h, ← lift_mul (fun _ _ _ => rfl)]
  congr 1

lemma one_one {W : Type} [Fintype W] [DecidableEq W] (t : W) :
    (Gate.one t (1 : Matrix.unitaryGroup Bool ℂ)).matrix = 1 := by
  ext x y
  rw [one_apply', Matrix.one_apply]
  have h1 : ((1 : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ) = 1 := rfl
  rw [h1, Matrix.one_apply, ← ite_and]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h1, h2⟩
    funext v
    by_cases hv : v = t
    · rw [hv]; exact h2
    · exact h1 v hv
  · rintro rfl
    exact ⟨fun _ _ => rfl, rfl⟩

/-- The controlled one-qubit Pauli on the data. -/
lemma acts_cp1 (P : Z L K → Prop) (a : Anc L K) (t : Dat L q) (k : Fin 4) :
    Acts (q := q) P (gmat (cp1 a t k)) id
      (fun z => if z a then (Gate.one t (pauliU k)).matrix else 1) := by
  unfold cp1
  split_ifs with hk
  · subst hk
    have : pauliU 0 = 1 := by
      refine Subtype.ext ?_
      show pauliMat 0 = 1
      ext x y
      simp [pauliMat, Matrix.one_apply]
    rw [this, one_one]
    exact (Acts.one P).congr (fun _ h => h) rfl (fun _ _ => rfl) (fun _ _ => by simp)
  · have h1 := Acts.dataGate (K := K) (q := q) P t (basisU k)⁻¹
    have h2 := acts_cx (q := q) P a t
    have h3 := Acts.dataGate (K := K) (q := q) P t (basisU k)
    have key := (h1.mul h2 (fun _ h => h)).mul h3 (fun _ h => h)
    refine key.congr (fun _ h => h) ?_ (fun _ _ => rfl) (fun z _ => ?_)
    · simp only [gmat_cons, gmat_nil, one_mul, mul_assoc]
    · show _ = (Gate.one t (basisU k)).matrix * (xIf (z a) t * (Gate.one t (basisU k)⁻¹).matrix)
      unfold xIf
      cases z a
      · simp only [Bool.false_eq_true, if_false, one_mul, one_mul_one, mul_inv_cancel, one_one]
      · simp only [if_true, one_mul_one]
        congr 2
        refine Subtype.ext ?_
        show pauliMat k = (basisU k : Matrix Bool Bool ℂ) * (pauliMat 1 *
          (((basisU k)⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ))
        rw [← Matrix.mul_assoc, basis_conj k hk]

/-- The Pauli strings with the identity outside the list `l`. -/
def restr (σ : Dat L q → Fin 4) (l : List (Dat L q)) : Dat L q → Fin 4 :=
  fun d => if d ∈ l then σ d else 0

lemma ps_one : pauliString (fun _ : Dat L q => (0 : Fin 4)) = 1 := by
  ext x y
  unfold pauliString
  rw [Matrix.of_apply, Matrix.one_apply]
  have : ∀ i, pauliMat 0 (x i) (y i) = if x i = y i then 1 else 0 := fun i => by
    simp [pauliMat]
  simp only [this]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Peeling one qubit off a Pauli string. -/
lemma ps_peel (σ : Dat L q → Fin 4) (t : Dat L q) (ht : σ t = 0) (k : Fin 4) :
    pauliString (Function.update σ t k) =
      (Gate.one t (pauliU k)).matrix * pauliString σ := by
  ext x y
  have h : (Gate.one t (pauliU k)).matrix * pauliString σ =
      (Gate.one t (pauliU k)).matrix * pauliString σ * 1 := (Matrix.mul_one _).symm
  rw [Matrix.mul_apply]
  have inj : Function.Injective fun b : Bool => Function.update x t b := by
    intro a b hab
    have := congrFun hab t
    simpa using this
  have key : ∑ w, (Gate.one t (pauliU k)).matrix x w * pauliString σ w y =
      ∑ b : Bool, (Gate.one t (pauliU k)).matrix x (Function.update x t b) *
        pauliString σ (Function.update x t b) y := by
    symm
    refine Fintype.sum_of_injective _ inj _ _ (fun w hw => ?_) (fun _ => rfl)
    rw [one_apply', if_neg, zero_mul]
    intro H
    refine hw ⟨w t, funext fun v => ?_⟩
    by_cases hv : v = t
    · subst hv; simp
    · simp only [Function.update_of_ne hv]; exact H v hv
  rw [key]
  have e1 : ∀ b : Bool, (Gate.one t (pauliU k)).matrix x (Function.update x t b) =
      pauliMat k (x t) b := by
    intro b
    rw [one_apply', if_pos (fun v hv => (Function.update_of_ne hv _ _).symm), Function.update_self]
    rfl
  have e2 : ∀ b : Bool, pauliString σ (Function.update x t b) y =
      (if b = y t then 1 else 0) *
        ∏ i ∈ Finset.univ.erase t, pauliMat (σ i) (x i) (y i) := by
    intro b
    unfold pauliString
    rw [Matrix.of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ t), Function.update_self, ht]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
    simp [pauliMat]
  simp only [e1, e2]
  unfold pauliString
  rw [Matrix.of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ t), Function.update_self]
  have e3 : ∏ i ∈ Finset.univ.erase t, pauliMat (Function.update σ t k i) (x i) (y i) =
      ∏ i ∈ Finset.univ.erase t, pauliMat (σ i) (x i) (y i) :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [e3]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

noncomputable def cpGates (a : Anc L K) (σ : Dat L q → Fin 4) (l : List (Dat L q)) :
    List (Gate (Wire L q K)) :=
  l.flatMap fun t => cp1 a t (σ t)

lemma acts_cpGates (P : Z L K → Prop) (a : Anc L K) (σ : Dat L q → Fin 4) (l : List (Dat L q))
    (hl : l.Nodup) :
    Acts (q := q) P (gmat (cpGates a σ l)) id
      (fun z => if z a then pauliString (restr σ l) else 1) := by
  induction l with
  | nil =>
    refine (Acts.one P).congr (fun _ h => h) rfl (fun _ _ => rfl) (fun z _ => ?_)
    have : restr σ [] = fun _ => 0 := by funext d; simp [restr]
    rw [this, ps_one]
    simp
  | cons t l ih =>
    have htl := (List.nodup_cons.1 hl).1
    have key := (acts_cp1 (q := q) P a t (σ t)).mul (ih (List.nodup_cons.1 hl).2) (fun _ h => h)
    refine key.congr (fun _ h => h) ?_ (fun _ _ => rfl) (fun z _ => ?_)
    · simp only [cpGates, List.flatMap_cons, gmat_append]
    · show _ = (if z a then pauliString (restr σ l) else 1) *
        (if z a then (Gate.one t (pauliU (σ t))).matrix else 1)
      have e : restr σ (t :: l) = Function.update (restr σ l) t (σ t) := by
        funext d
        by_cases hd : d = t
        · subst hd; simp [restr]
        · rw [Function.update_of_ne hd]; simp [restr, hd]
      have h0 : restr σ l t = 0 := if_neg htl
      cases z a
      · simp
      · simp only [if_true]
        rw [e, ps_peel _ _ h0]
        -- the single-qubit gate commutes with the rest of the string
        have hc : ∀ s : List (Dat L q), s.Nodup → t ∉ s →
            Commute (Gate.one t (pauliU (σ t))).matrix (pauliString (restr σ s)) := by
          intro s
          induction s with
          | nil =>
            intro _ _
            have : restr σ [] = fun _ => 0 := by funext d; simp [restr]
            rw [this, ps_one]
            exact Commute.one_right _
          | cons r s ihs =>
            intro hnd hts
            have hrs := (List.nodup_cons.1 hnd).1
            have e' : restr σ (r :: s) = Function.update (restr σ s) r (σ r) := by
              funext d
              by_cases hd : d = r
              · subst hd; simp [restr]
              · rw [Function.update_of_ne hd]; simp [restr, hd]
            rw [e', ps_peel _ _ (if_neg hrs)]
            refine Commute.mul_right ?_ (ihs (List.nodup_cons.1 hnd).2
              fun h => hts (List.mem_cons_of_mem _ h))
            refine gate_commute _ _ trivial trivial ?_
            simp only [Gate.support, Finset.disjoint_singleton]
            exact fun e => hts (e ▸ List.mem_cons_self)
        exact (hc l (List.nodup_cons.1 hl).2 htl).eq

end CPauli

/-! ### Controlled Pauli exponentials -/

section CExp

/-- `e^{-iθP}` on the data when `a` is set; `b` is a clean ancilla. -/
noncomputable def cexp (a b : Anc L K) (hab : a ≠ b) (σ : Dat L q → Fin 4) (l : List (Dat L q))
    (θ : ℝ) : List (Gate (Wire L q K)) :=
  ([gH (Sum.inr b)] ++ cpGates b σ l ++ [gH (Sum.inr b)]) ++
  cdiag (Sum.inr a) (Sum.inr b) (by simpa using hab) (fun x => if x then θ else -θ) ++
  ([gH (Sum.inr b)] ++ cpGates b σ l ++ [gH (Sum.inr b)])

/-- The operator of `H_b · C_bP · H_b` on ancilla basis states. -/
lemma hph (b : Anc L K) (σ : Dat L q → Fin 4) (l : List (Dat L q)) (hl : l.Nodup) (z : Z L K) :
    (gmat ([gH (Sum.inr b)] ++ cpGates b σ l ++ [gH (Sum.inr b)]) * emb q z :
      Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) =
      (emb q z : Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) *
          ((1 / 2 : ℂ) • (1 + pauliString (restr σ l)) : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) +
      (emb q (Function.update z b (!z b)) : Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) *
          ((1 / 2 : ℂ) • (1 - pauliString (restr σ l)) : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) := by
  set Q := pauliString (restr σ l) with hQ
  have e : gmat ([gH (Sum.inr b)] ++ cpGates b σ l ++ [gH (Sum.inr b)]) =
      (gH (Sum.inr b : Wire L q K)).matrix * (gmat (cpGates b σ l) *
        (gH (Sum.inr b : Wire L q K)).matrix) := by
    simp only [gmat_append, gmat_cons, gmat_nil, one_mul]
  have hc : ∀ y : Z L K, (gmat (cpGates (q := q) b σ l) * emb q y :
      Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) =
      emb q y * (if y b then Q else 1 : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) :=
    fun y => acts_cpGates (fun _ => True) b σ l hl y trivial
  have hz : ∀ c c' : Bool, Function.update (Function.update z b c) b c' = Function.update z b c' :=
    fun c c' => Function.update_idem _ _ _
  rw [e, gH, Matrix.mul_assoc, Matrix.mul_assoc, one_emb, Matrix.mul_sum, Matrix.mul_sum]
  simp only [Matrix.mul_smul, hc, Function.update_self]
  simp only [← Matrix.mul_assoc, one_emb, Function.update_self, hz, Matrix.sum_mul,
    Matrix.smul_mul]
  have hu : (hU : Matrix Bool Bool ℂ) = hmat := rfl
  have h0 : (emb q z : Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) =
      emb q (Function.update z b (z b)) := by rw [Function.update_eq_self]
  conv_rhs => rw [h0]
  simp only [Fintype.sum_bool, hu, hmat, Matrix.of_apply]
  have hs2 := hs_sq
  have n1 : -hs * hs = -(1 / 2) := by rw [neg_mul, hs2]
  have n2 : hs * -hs = -(1 / 2) := by rw [mul_neg, hs2]
  have n3 : -hs * -hs = 1 / 2 := by rw [neg_mul_neg, hs2]
  cases hzb : z b <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and, Bool.and_false,
      Bool.and_true, Bool.false_eq_true, if_true, if_false, Matrix.mul_one, smul_add, smul_smul,
      Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub, smul_sub, hs2, n1, n2, n3] <;>
    module

lemma acts_cexp (a b : Anc L K) (hab : a ≠ b) (σ : Dat L q → Fin 4) (l : List (Dat L q))
    (hl : l.Nodup) (θ : ℝ) :
    Acts (q := q) (fun z => z b = false) (gmat (cexp a b hab σ l θ)) id
      (fun z => if z a then
        (Real.cos θ : ℂ) • 1 - (Complex.I * (Real.sin θ : ℂ)) • pauliString (restr σ l)
        else 1) := by
  intro z hz
  set Q := pauliString (restr σ l) with hQ
  have hQ2 : Q * Q = 1 := by
    have h := acts_cpGates (K := K) (fun _ => True) b σ l hl
    ext x y
    rw [hQ]
    unfold pauliString
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (i : Dat L q) (c : Bool) =>
      pauliMat (restr σ l i) (x i) c * pauliMat (restr σ l i) c (y i))]
    have one : ∀ (k : Fin 4) (u v : Bool), ∑ c : Bool, pauliMat k u c * pauliMat k c v =
        if u = v then 1 else 0 := by
      intro k u v
      rw [Fintype.sum_bool]
      unfold pauliMat
      fin_cases k <;> cases u <;> cases v <;> simp
    simp only [one]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [if_neg hxy]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  set Wm := gmat ([gH (Sum.inr b : Wire L q K)] ++ cpGates b σ l ++ [gH (Sum.inr b)]) with hWm
  set Cm := gmat (cdiag (Sum.inr a : Wire L q K) (Sum.inr b) (by simpa using hab)
    (fun x => if x then θ else -θ)) with hCm
  have e : gmat (cexp (q := q) a b hab σ l θ) = Wm * (Cm * Wm) := by
    have h3 : ∀ x c y : List (Gate (Wire L q K)), gmat (x ++ c ++ y) =
        gmat y * (gmat c * gmat x) := fun x c y => by rw [gmat_append, gmat_append]
    exact h3 _ _ _
  have hC : ∀ y : Z L K, (Cm * emb q y : Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) =
      (if y a then ex (if y b then θ else -θ) else 1) •
        (emb q y : Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) := by
    intro y
    have h := Acts.of_anc (q := q) (P := fun _ : Z L K => True)
      (mono_cdiag (Sum.inr a : Wire L q K) (Sum.inr b) (by simpa using hab)
        (fun x => if x then θ else -θ)) id
      (fun y => if y a then ex (if y b then θ else -θ) else 1) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) y trivial
    rw [hCm, h]
    rw [Matrix.mul_smul, Matrix.mul_one]
    rfl
  have hW := fun y : Z L K => hph (q := q) b σ l hl y
  simp only [← hWm, ← hQ] at hW
  have hfl : Function.update (Function.update z b true) b false = z := by
    rw [Function.update_idem, ← hz, Function.update_eq_self]
  have hab' : (Function.update z b true) a = z a := Function.update_of_ne hab _ _
  have key : ∀ (y : Z L K) (A : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ),
      (Wm * (Cm * (emb q y * A : Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) :
          Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) :
          Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) =
        (if y a then ex (if y b then θ else -θ) else 1) •
          ((Wm * emb q y : Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) * A :
            Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) := by
    intro y A
    rw [← Matrix.mul_assoc Cm, hC, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc]
  have hz1 : Function.update z b true b = true := Function.update_self _ _ _
  have hW1 := hW (Function.update z b true)
  rw [hz1] at hW1
  simp only [Bool.not_true, hfl] at hW1
  have hW0 := hW z
  rw [hz] at hW0
  simp only [Bool.not_false] at hW0
  rw [e, Matrix.mul_assoc, Matrix.mul_assoc, hW0, Matrix.mul_add, Matrix.mul_add, key, key,
    hW0, hW1, hz, hab', hz1]
  simp only [Bool.false_eq_true, if_false, if_true, id]
  -- collect the two ancilla branches
  set P : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ := (1 / 2 : ℂ) • (1 + Q) with hP
  set N : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ := (1 / 2 : ℂ) • (1 - Q) with hN
  have p1 : (1 + Q) * (1 + Q) = (2 : ℂ) • (1 + Q) := by
    rw [add_mul, mul_add, mul_add, hQ2, one_mul, mul_one, one_mul]; module
  have p2 : (1 - Q) * (1 - Q) = (2 : ℂ) • (1 - Q) := by
    rw [sub_mul, mul_sub, mul_sub, hQ2, one_mul, mul_one, one_mul]; module
  have p3 : (1 - Q) * (1 + Q) = 0 := by
    rw [sub_mul, mul_add, mul_add, hQ2, one_mul, mul_one, one_mul]; abel
  have p4 : (1 + Q) * (1 - Q) = 0 := by
    rw [add_mul, mul_sub, mul_sub, hQ2, one_mul, mul_one, one_mul]; abel
  have PP : P * P = P := by
    rw [hP, Matrix.smul_mul, Matrix.mul_smul, p1, smul_smul, smul_smul]; norm_num
  have NN : N * N = N := by
    rw [hN, Matrix.smul_mul, Matrix.mul_smul, p2, smul_smul, smul_smul]; norm_num
  have NP : N * P = 0 := by
    rw [hN, hP, Matrix.smul_mul, Matrix.mul_smul, p3, smul_zero, smul_zero]
  have PN : P * N = 0 := by
    rw [hN, hP, Matrix.smul_mul, Matrix.mul_smul, p4, smul_zero, smul_zero]
  have R : ∀ (c0 c1 : ℂ),
      c0 • ((emb q z * P + emb q (Function.update z b true) * N :
          Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) * P :
          Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) +
        c1 • ((emb q (Function.update z b true) * P + emb q z * N :
          Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) * N :
          Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) =
      (emb q z * (c0 • P + c1 • N : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) :
        Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) := by
    intro c0 c1
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc, PP, NN, NP, PN, Matrix.mul_zero, add_zero, zero_add,
      Matrix.mul_add]
    simp only [hP, hN, Matrix.mul_smul]
  rw [R]
  congr 1
  cases hza : z a
  · simp only [Bool.false_eq_true, if_false, one_smul]
    rw [hP, hN]; module
  · simp only [if_true]
    have c1 : ex θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      unfold ex
      rw [mul_comm, Complex.exp_mul_I]
      push_cast; ring
    have c2 : ex (-θ) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
      unfold ex
      rw [mul_comm, Complex.exp_mul_I]
      push_cast
      rw [Complex.cos_neg, Complex.sin_neg]; ring
    rw [c1, c2, hP, hN]
    module

end CExp

end OptLocalHamSim.Dev.Sel
end

section
/-!
The data-facing stages of SELECT, as constant-depth range-`R` circuits:

* `formulaStage`: apply the product formula `C = suzuki (colorHam col) p s`, controlled by the
  flag ancilla `ctl` (the same value at every site).
* `tableStage`: apply the table Pauli string `P_λ` when the entry flags select `λ`.
-/

set_option linter.unusedSectionVars false

open scoped Matrix

namespace OptLocalHamSim.Dev.Sel

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T5 OptLocalHamSim.Dev.T16

variable {D q K : ℕ} {L : Fin D → ℕ}

/-! ### Composition of data-controlled circuits -/

lemma Acts.list_prod {ι : Type*} (P : Z L K → Prop) (l : List ι)
    (M : ι → Matrix (Wire L q K → Bool) (Wire L q K → Bool) ℂ)
    (V : ι → Z L K → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ)
    (h : ∀ i ∈ l, Acts P (M i) id (V i)) :
    Acts P (l.map M).prod id (fun z => (l.map fun i => V i z).prod) := by
  induction l with
  | nil => simpa using Acts.one P
  | cons a l ih =>
    have h1 := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have h2 := h a List.mem_cons_self
    refine (h1.mul h2 (fun _ h => h)).congr (fun _ h => h) ?_ (fun _ _ => rfl) (fun z _ => ?_)
    · rw [List.map_cons, List.prod_cons]
    · rw [List.map_cons, List.prod_cons]; rfl

/-- Run the circuits `F i`, the last element of the list first, so that the matrix is the product
in list order. -/
def chain {ι : Type*} {W : Type} [DecidableEq W] (l : List ι) (F : ι → Circuit W) : Circuit W :=
  l.reverse.flatMap F

lemma chain_cons {ι : Type*} {W : Type} [DecidableEq W] (a : ι) (l : List ι) (F : ι → Circuit W) :
    chain (a :: l) F = chain l F ++ F a := by
  simp [chain]

lemma chain_matrix {ι : Type*} {W : Type} [Fintype W] [DecidableEq W] (l : List ι)
    (F : ι → Circuit W) : Circuit.matrix (chain l F) = (l.map fun i => Circuit.matrix (F i)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [chain_cons, circ_append, ih, List.map_cons, List.prod_cons]

lemma chain_allG {ι : Type*} {W : Type} [Fintype W] [DecidableEq W] {P : Gate W → Prop} (l : List ι)
    (F : ι → Circuit W) (h : ∀ i ∈ l, AllG P (F i)) : AllG P (chain l F) := by
  induction l with
  | nil => exact allG_nil _
  | cons a l ih =>
    rw [chain_cons]
    exact allG_append (ih fun i hi => h i (List.mem_cons_of_mem _ hi)) (h a List.mem_cons_self)

lemma chain_depth {ι : Type*} {W : Type} [Fintype W] [DecidableEq W] (l : List ι) (F : ι → Circuit W) (d : ℕ)
    (h : ∀ i ∈ l, Circuit.depth (F i) ≤ d) : Circuit.depth (chain l F) ≤ l.length * d := by
  induction l with
  | nil => simp [chain, Circuit.depth]
  | cons a l ih =>
    rw [chain_cons, depth_append, List.length_cons, add_mul, one_mul]
    exact add_le_add (ih fun i hi => h i (List.mem_cons_of_mem _ hi)) (h a List.mem_cons_self)

lemma chain_size {ι : Type*} {W : Type} [Fintype W] [DecidableEq W] (l : List ι) (F : ι → Circuit W) (s : ℕ)
    (h : ∀ i ∈ l, Circuit.size (F i) ≤ s) : Circuit.size (chain l F) ≤ l.length * s := by
  induction l with
  | nil => simp [chain, Circuit.size]
  | cons a l ih =>
    rw [chain_cons, size_append, List.length_cons, add_mul, one_mul]
    exact add_le_add (ih fun i hi => h i (List.mem_cons_of_mem _ hi)) (h a List.mem_cons_self)

/-! ### Supports and locality of the gadgets -/

lemma cp1_mem (a : Anc L K) (t : Dat L q) (k : Fin 4) (g : Gate (Wire L q K)) (hg : g ∈ cp1 a t k)
    (R : ℕ) (h : l1dist a.1 t.1 ≤ R) :
    IsLoc R g ∧ ∀ w ∈ g.support, w = Sum.inr a ∨ w = Sum.inl t := by
  unfold cp1 at hg
  split_ifs at hg
  · simp at hg
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨trivial, fun w hw => Or.inr (Finset.mem_singleton.1 hw)⟩
    · refine ⟨⟨rfl, h⟩, fun w hw => ?_⟩
      simpa [Gate.support] using hw
    · exact ⟨trivial, fun w hw => Or.inr (Finset.mem_singleton.1 hw)⟩

lemma cpGates_mem (a : Anc L K) (σ : Dat L q → Fin 4) (l : List (Dat L q))
    (g : Gate (Wire L q K)) (hg : g ∈ cpGates a σ l) (R : ℕ) (h : ∀ t ∈ l, l1dist a.1 t.1 ≤ R) :
    IsLoc R g ∧ ∀ w ∈ g.support, w = Sum.inr a ∨ ∃ t ∈ l, w = Sum.inl t := by
  obtain ⟨t, ht, hg'⟩ := List.mem_flatMap.1 hg
  obtain ⟨h1, h2⟩ := cp1_mem a t (σ t) g hg' R (h t ht)
  exact ⟨h1, fun w hw => (h2 w hw).imp id fun e => ⟨t, ht, e⟩⟩

lemma cpGates_length (a : Anc L K) (σ : Dat L q → Fin 4) (l : List (Dat L q)) :
    (cpGates (K := K) a σ l).length ≤ 3 * l.length := by
  induction l with
  | nil => simp [cpGates]
  | cons t l ih =>
    have e : cpGates a σ (t :: l) = cp1 a t (σ t) ++ cpGates a σ l := by
      simp [cpGates]
    have h1 : (cp1 (K := K) a t (σ t)).length ≤ 3 := by
      unfold cp1; split_ifs <;> simp
    rw [e, List.length_append, List.length_cons]
    omega

lemma cexp_mem (a b : Anc L K) (hab : a ≠ b) (hsite : a.1 = b.1) (σ : Dat L q → Fin 4)
    (l : List (Dat L q)) (θ : ℝ) (g : Gate (Wire L q K)) (hg : g ∈ cexp a b hab σ l θ) (R : ℕ)
    (h : ∀ t ∈ l, l1dist b.1 t.1 ≤ R) :
    IsLoc R g ∧ ∀ w ∈ g.support, w = Sum.inr a ∨ w = Sum.inr b ∨ ∃ t ∈ l, w = Sum.inl t := by
  have H : ∀ g : Gate (Wire L q K), g ∈ [gH (Sum.inr b : Wire L q K)] ++ cpGates b σ l ++
      [gH (Sum.inr b)] →
      IsLoc R g ∧ ∀ w ∈ g.support, w = Sum.inr a ∨ w = Sum.inr b ∨ ∃ t ∈ l, w = Sum.inl t := by
    intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with (rfl | hg) | rfl
    · exact ⟨trivial, fun w hw => Or.inr (Or.inl (Finset.mem_singleton.1 hw))⟩
    · obtain ⟨h1, h2⟩ := cpGates_mem b σ l g hg R h
      exact ⟨h1, fun w hw => Or.inr (h2 w hw)⟩
    · exact ⟨trivial, fun w hw => Or.inr (Or.inl (Finset.mem_singleton.1 hw))⟩
  have C : ∀ g : Gate (Wire L q K), g ∈ cdiag (Sum.inr a : Wire L q K) (Sum.inr b)
      (by simpa using hab) (fun x => if x then θ else -θ) →
      IsLoc R g ∧ ∀ w ∈ g.support, w = Sum.inr a ∨ w = Sum.inr b ∨ ∃ t ∈ l, w = Sum.inl t := by
    intro g hg
    have hd : l1dist a.1 b.1 ≤ R := by rw [hsite, l1dist_self']; omega
    simp only [cdiag, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact ⟨trivial, fun w hw => Or.inr (Or.inl (Finset.mem_singleton.1 hw))⟩
    · refine ⟨⟨rfl, hd⟩, fun w hw => ?_⟩
      simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton] at hw
      exact hw.imp id Or.inl
    · exact ⟨trivial, fun w hw => Or.inr (Or.inl (Finset.mem_singleton.1 hw))⟩
    · refine ⟨⟨rfl, hd⟩, fun w hw => ?_⟩
      simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton] at hw
      exact hw.imp id Or.inl
    · exact ⟨trivial, fun w hw => Or.inl (Finset.mem_singleton.1 hw)⟩
  unfold cexp at hg
  rcases List.mem_append.1 hg with hg | hg
  · rcases List.mem_append.1 hg with hg | hg
    · exact H g hg
    · exact C g hg
  · exact H g hg

lemma cexp_length (a b : Anc L K) (hab : a ≠ b) (σ : Dat L q → Fin 4) (l : List (Dat L q))
    (θ : ℝ) : (cexp (K := K) a b hab σ l θ).length ≤ 6 * l.length + 9 := by
  have := cpGates_length (K := K) b σ l
  simp only [cexp, cdiag, List.length_append, List.length_cons, List.length_nil]
  omega

/-- Size of the data neighbourhood of a site. -/
def nbh (D q R : ℕ) : ℕ := q * (4 * R + 1) ^ D

lemma card_data_near (x : Site L) (R : ℕ) (S : Finset (Dat L q))
    (hS : ∀ t ∈ S, l1dist x t.1 ≤ R) : S.card ≤ nbh D q R := by
  have h := card_near (q := q) (K := 0) x R (S.map ⟨Sum.inl, Sum.inl_injective⟩) fun w hw => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hw
    have : l1dist x t.1 ≤ 2 * R := by have := hS t ht; omega
    exact this
  simpa [nbh] using h

/-! ### The product formula as a list of colour exponentials -/

section Formula

variable {n : Type} [Fintype n] [DecidableEq n] {c : ℕ}

noncomputable def fl2 (c : ℕ) (s : ℝ) : List (Fin c × ℝ) :=
  (List.finRange c).map (fun j => (j, s / 2)) ++ ((List.finRange c).map fun j => (j, s / 2)).reverse

noncomputable def flAux (c : ℕ) : ℕ → ℝ → List (Fin c × ℝ)
  | 0, s => fl2 c s
  | k + 1, s =>
    let a := suzukiCoeff (k + 2)
    flAux c k (a * s) ++ flAux c k (a * s) ++ flAux c k ((1 - 4 * a) * s) ++
      flAux c k (a * s) ++ flAux c k (a * s)

noncomputable def factor (Hc : Fin c → Matrix n n ℂ) (f : Fin c × ℝ) : Matrix n n ℂ :=
  evol (Hc f.1) f.2

lemma suzukiAux_list (Hc : Fin c → Matrix n n ℂ) (k : ℕ) (s : ℝ) :
    suzukiAux Hc k s = ((flAux c k s).map (factor Hc)).prod := by
  induction k generalizing s with
  | zero =>
    simp only [suzukiAux, suzuki2, flAux, fl2, List.map_append, List.map_reverse, List.map_map,
      List.prod_append, ← List.ofFn_eq_map, List.map_ofFn]
    rfl
  | succ k ih =>
    simp only [suzukiAux, flAux, List.map_append, List.prod_append, ← ih, pow_two, mul_assoc]

lemma flAux_length (c k : ℕ) (s : ℝ) : (flAux c k s).length = 5 ^ k * (2 * c) := by
  induction k generalizing s with
  | zero => simp [flAux, fl2]; omega
  | succ k ih =>
    simp only [flAux, List.length_append, ih, pow_succ]
    ring

end Formula

/-! ### Exponential of a scaled involution -/

section ExpInv

lemma exp_invol {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (P : 𝔸)
    (hP : P * P = 1) (θ : ℂ) : NormedSpace.exp ((-(Complex.I * θ)) • P) =
      Complex.cos θ • (1 : 𝔸) - (Complex.I * Complex.sin θ) • P := by
  have hP2 : ∀ k : ℕ, P ^ (2 * k) = 1 := fun k => by rw [pow_mul, pow_two, hP, one_pow]
  have hP3 : ∀ k : ℕ, P ^ (2 * k + 1) = P := fun k => by rw [pow_succ, hP2, one_mul]
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((-(Complex.I * θ)) • P)
  have even : HasSum (fun k : ℕ => (((2 * k).factorial : ℂ))⁻¹ •
      ((-(Complex.I * θ)) • P) ^ (2 * k)) (Complex.cos θ • (1 : 𝔸)) := by
    have := (Complex.hasSum_cos θ).smul_const (1 : 𝔸)
    refine this.congr_fun fun k => ?_
    rw [smul_pow, hP2, smul_smul]
    congr 1
    rw [neg_pow, mul_pow, pow_mul (-1 : ℂ), neg_one_sq, one_pow, one_mul, pow_mul Complex.I,
      Complex.I_sq, div_eq_inv_mul]
  have odd : HasSum (fun k : ℕ => (((2 * k + 1).factorial : ℂ))⁻¹ •
      ((-(Complex.I * θ)) • P) ^ (2 * k + 1)) ((-(Complex.I * Complex.sin θ)) • P) := by
    have := ((Complex.hasSum_sin θ).mul_left (-Complex.I)).smul_const P
    rw [neg_mul] at this
    refine this.congr_fun fun k => ?_
    rw [smul_pow, hP3, smul_smul]
    congr 1
    have : (-(Complex.I * θ)) ^ (2 * k + 1) = -Complex.I * ((-1) ^ k * θ ^ (2 * k + 1)) := by
      rw [Odd.neg_pow ⟨k, rfl⟩, mul_pow, pow_succ Complex.I, pow_mul Complex.I, Complex.I_sq]
      ring
    rw [this]
    ring
  have := hs.unique (even.even_add_odd odd)
  rw [this, neg_smul, ← sub_eq_add_neg]

end ExpInv

lemma evol_invol {n : Type} [Fintype n] [DecidableEq n] (P : Matrix n n ℂ) (hP : P * P = 1)
    (h s : ℝ) : evol ((h : ℂ) • P) s =
      (Real.cos (s * h) : ℂ) • (1 : Matrix n n ℂ) - (Complex.I * (Real.sin (s * h) : ℂ)) • P := by
  have e : (-(Complex.I * (s : ℂ))) • ((h : ℂ) • P) =
      (-(Complex.I * ((s * h : ℝ) : ℂ))) • P := by
    rw [smul_smul]
    congr 1
    push_cast; ring
  unfold evol
  rw [e, Complex.ofReal_cos, Complex.ofReal_sin]
  open scoped Matrix.Norms.L2Operator in
  exact exp_invol (𝔸 := Matrix n n ℂ) P hP _

/-! ### The formula stage -/

section Stage

variable (h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ)
variable {c : ℕ} (col : Summand h → Fin c)

noncomputable def supp (σ : Dat L q → Fin 4) : List (Dat L q) :=
  (Finset.univ.filter fun d => σ d ≠ 0).toList

lemma supp_nodup (σ : Dat L q → Fin 4) : (supp σ).Nodup := Finset.nodup_toList _

lemma mem_supp (σ : Dat L q → Fin 4) (d : Dat L q) : d ∈ supp σ ↔ σ d ≠ 0 := by
  simp [supp]

lemma restr_supp (σ : Dat L q → Fin 4) : restr σ (supp σ) = σ := by
  funext d
  unfold restr
  split_ifs with hd
  · rfl
  · rw [mem_supp, not_not] at hd
    exact hd.symm

/-- A summand's declared set is nonempty of diameter `≤ R`. -/
lemma summand_set {R : ℝ} (hh : IsLocalHam R 1 h) (a : Summand h) :
    a.1.1.Nonempty ∧ ∀ x ∈ a.1.1, ∀ y ∈ a.1.1, l1dist x y ≤ ⌊R⌋₊ := by
  have hne : h a.1.1 ≠ 0 := by
    intro e
    exact a.2.2 (by simp [pauliCoeff, e])
  obtain ⟨h1, h2⟩ := hh.2.2.1 a.1.1 hne
  refine ⟨h1, fun x hx y hy => Nat.le_floor ?_⟩
  refine le_trans (Nat.cast_le.2 ?_) h2
  exact le_trans (Finset.le_sup (f := fun x' => l1dist x x') hy)
    (Finset.le_sup (f := fun x => a.1.1.sup fun x' => l1dist x x') hx)

noncomputable def termV (s : ℝ) (a : Summand h) : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ :=
  evol (summandMat a) s

lemma summand_commute (hcol : IsProperColoring col) (a b : Summand h) (hab : col a = col b) :
    Commute (summandMat a) (summandMat b) := by
  by_cases e : a = b
  · rw [e]
  have hdis := hcol a b e hab
  have hc : Commute (pauliString a.1.2) (pauliString b.1.2) := by
    refine OptLocalHamSim.Dev.Suz.ps_comm_of_disjoint _ _ fun d => ?_
    by_cases hd : d.1 ∈ a.1.1
    · exact Or.inr (b.2.1 d (Finset.disjoint_left.1 hdis hd))
    · exact Or.inl (a.2.1 d hd)
  exact (hc.smul_left _).smul_right _

/-- The summands of one colour. -/
noncomputable def cls (j : Fin c) : List (Summand h) :=
  (Finset.univ.filter fun a => col a = j).toList

lemma evol_color (hcol : IsProperColoring col) (j : Fin c) (s : ℝ) :
    evol (colorHam col j) s = ((cls h col j).map (termV h s)).prod := by
  set T := Finset.univ.filter fun a => col a = j with hT
  have comm : (T : Set (Summand h)).Pairwise
      (Function.onFun Commute fun a => (-(Complex.I * (s : ℂ))) • summandMat a) := by
    intro a ha b hb _
    have e : col a = col b := by
      rw [(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2]
    exact ((summand_commute h col hcol a b e).smul_left _).smul_right _
  have key := Matrix.exp_sum_of_commute T (fun a => (-(Complex.I * (s : ℂ))) • summandMat a) comm
  unfold evol colorHam
  rw [← hT, Finset.smul_sum, key]
  have comm' : (T.toList.toFinset : Set (Summand h)).Pairwise
      (Function.onFun Commute fun a => NormedSpace.exp ((-(Complex.I * (s : ℂ))) • summandMat a)) := by
    rw [T.toList_toFinset]
    exact fun a ha b hb hab => (comm ha hb hab).exp
  refine (Finset.noncommProd_congr T.toList_toFinset.symm (fun _ _ => rfl) _).trans ?_
  exact Finset.noncommProd_toFinset _ _ comm' T.nodup_toList

/-- The anchor site of a summand. -/
noncomputable def anchor {R : ℝ} (hh : IsLocalHam R 1 h) (a : Summand h) : Site L :=
  (summand_set h hh a).1.choose

lemma anchor_mem {R : ℝ} (hh : IsLocalHam R 1 h) (a : Summand h) :
    anchor h hh a ∈ a.1.1 := (summand_set h hh a).1.choose_spec

/-- **One colour factor**, with an independent flag at every anchor site. -/
theorem factorStage {R : ℝ} (hh : IsLocalHam R 1 h) (hcol : IsProperColoring col)
    (ctl scr : Fin K) (hcs : ctl ≠ scr) (f : Fin c × ℝ) :
    ∃ F : Circuit (Wire L q K), AllG (IsLoc ⌊R⌋₊) F ∧
      Circuit.depth F ≤ 6 * nbh D q ⌊R⌋₊ + 9 ∧
      Circuit.size F ≤ (∏ j, L j) * (6 * nbh D q ⌊R⌋₊ + 9) ∧
      Acts (q := q) (fun z => ∀ x : Site L, z (x, scr) = false) (Circuit.matrix F) id
        (fun z => ((cls h col f.1).map fun a =>
          if z (anchor h hh a, ctl) then termV h f.2 a else 1).prod) := by
  classical
  set R' := ⌊R⌋₊ with hR'
  set anc := anchor h hh with hanc_def
  have hanc : ∀ a, anc a ∈ a.1.1 := anchor_mem h hh
  have hsupp : ∀ a : Summand h, ∀ t ∈ supp a.1.2, t.1 ∈ a.1.1 := by
    intro a t ht
    by_contra hc
    exact (mem_supp _ _).1 ht (a.2.1 t hc)
  have hnear : ∀ a : Summand h, ∀ t ∈ supp a.1.2, l1dist (anc a) t.1 ≤ R' := fun a t ht =>
    (summand_set h hh a).2 _ (hanc a) _ (hsupp a t ht)
  have hlen : ∀ a : Summand h, (supp a.1.2).length ≤ nbh D q R' := by
    intro a
    rw [supp, Finset.length_toList]
    refine card_data_near (anc a) R' _ fun t ht => hnear a t ?_
    rw [supp, Finset.mem_toList]; exact ht
  have hne : ∀ x : Site L, (x, ctl) ≠ ((x, scr) : Anc L K) := fun x e => hcs (Prod.mk.inj e).2
  let gs : ℝ → Summand h → List (Gate (Wire L q K)) := fun τ a =>
    cexp (anc a, ctl) (anc a, scr) (hne _) a.1.2 (supp a.1.2)
      (τ * pauliCoeff h a.1.1 a.1.2)
  -- one colour factor
  have one : ∃ F : Circuit (Wire L q K), AllG (IsLoc R') F ∧
      Circuit.depth F ≤ 6 * nbh D q R' + 9 ∧
      Circuit.size F ≤ (∏ j, L j) * (6 * nbh D q R' + 9) ∧
      Circuit.matrix F = ((cls h col f.1).map fun a => gmat (gs f.2 a)).prod := by
    have hmem : ∀ a ∈ cls h col f.1, col a = f.1 := fun a ha =>
      (Finset.mem_filter.1 (Finset.mem_toList.1 ha)).2
    let S : Summand h → Set (Wire L q K) := fun a =>
      {w | w = Sum.inr (anc a, ctl) ∨ w = Sum.inr (anc a, scr) ∨
        ∃ t : Dat L q, t.1 ∈ a.1.1 ∧ w = Sum.inl t}
    have hanch_ne : ∀ a ∈ cls h col f.1, ∀ b ∈ cls h col f.1, a ≠ b → anc a ≠ anc b := by
      intro a ha b hb hab e
      exact Finset.disjoint_left.1 (hcol a b hab (by rw [hmem a ha, hmem b hb])) (hanc a)
        (e ▸ hanc b)
    have hS : (cls h col f.1).Pairwise fun a b => Disjoint (S a) (S b) := by
      have hnd : (cls h col f.1).Pairwise (· ≠ ·) := Finset.nodup_toList _
      refine hnd.imp_of_mem fun {a b} ha hb hab => ?_
      have hdis := hcol a b hab (by rw [hmem a ha, hmem b hb])
      have hx := hanch_ne a ha b hb hab
      refine Set.disjoint_left.2 fun w hwa hwb => ?_
      rcases hwa with h1 | h1 | ⟨t, ht, h1⟩ <;> rcases hwb with h2 | h2 | ⟨u, hu, h2⟩ <;>
        rw [h1] at h2
      · exact hx (Prod.mk.inj (Sum.inr.inj h2)).1
      · exact hx (Prod.mk.inj (Sum.inr.inj h2)).1
      · exact Sum.inr_ne_inl h2
      · exact hx (Prod.mk.inj (Sum.inr.inj h2)).1
      · exact hx (Prod.mk.inj (Sum.inr.inj h2)).1
      · exact Sum.inr_ne_inl h2
      · exact Sum.inl_ne_inr h2
      · exact Sum.inl_ne_inr h2
      · exact Finset.disjoint_left.1 hdis ht (Sum.inl.inj h2 ▸ hu)
    have hg : ∀ a : Summand h, ∀ g ∈ gs f.2 a, IsLoc R' g ∧ ∀ w ∈ g.support, w ∈ S a := by
      intro a g hg
      obtain ⟨h1, h2⟩ := cexp_mem (anc a, ctl) (anc a, scr) (hne _) rfl _ _ _ g hg R'
        (fun t ht => hnear a t ht)
      refine ⟨h1, fun w hw => ?_⟩
      rcases h2 w hw with e | e | ⟨t, ht, e⟩
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr ⟨t, hsupp a t ht, e⟩)
    have hl : ∀ a : Summand h, (gs f.2 a).length ≤ 6 * nbh D q R' + 9 := fun a => by
      refine le_trans (cexp_length _ _ _ _ _ _) ?_
      have := hlen a
      omega
    obtain ⟨F, _, hF, hd, hs, hm⟩ := parFamily (P := IsLoc R') (cls h col f.1) S
      (fun a => seq (gs f.2 a)) hS
      (fun a _ => allG_seq fun g hg' => ⟨loc_std (hg a g hg').1, (hg a g hg').2⟩)
      (fun a _ => allG_seq fun g hg' => (hg a g hg').1) (6 * nbh D q R' + 9)
      (fun a _ => by rw [seq_depth]; exact hl a)
    refine ⟨F, hF, hd, ?_, hm⟩
    rw [hs]
    have h1 := List.sum_le_card_nsmul
      ((cls h col f.1).map fun a => Circuit.size (seq (gs f.2 a))) (6 * nbh D q R' + 9)
      (fun x hx => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
        rw [seq_size]; exact hl a)
    rw [List.length_map, smul_eq_mul] at h1
    refine le_trans h1 (Nat.mul_le_mul_right _ ?_)
    have h2 : ((cls h col f.1).map anc).Nodup :=
      (Finset.nodup_toList _).map_on fun a ha b hb e =>
        not_not.1 fun hab => hanch_ne a ha b hb hab e
    have h3 := h2.length_le_card
    rwa [List.length_map, Fintype.card_pi,
      Finset.prod_congr rfl fun j _ => Fintype.card_fin (L j)] at h3
  obtain ⟨F, F1, F2, F3, F4⟩ := one
  refine ⟨F, F1, F2, F3, ?_⟩
  set P : Z L K → Prop := fun z => ∀ x : Site L, z (x, scr) = false
  have A : ∀ a : Summand h, Acts (q := q) P (gmat (gs f.2 a)) id
      (fun z => if z (anc a, ctl) then termV h f.2 a else 1) := by
    intro a
    refine (acts_cexp (q := q) (anc a, ctl) (anc a, scr) (hne _) a.1.2 (supp a.1.2)
      (supp_nodup _) (f.2 * pauliCoeff h a.1.1 a.1.2)).congr (fun z hz => hz _) rfl
      (fun _ _ => rfl) (fun z _ => ?_)
    rw [restr_supp]
    cases z (anc a, ctl)
    · rfl
    · simp only [if_true, termV, summandMat]
      exact evol_invol _ (OptLocalHamSim.Dev.Suz.ps_sq _) _ _
  exact (Acts.list_prod P (cls h col f.1) (fun a => gmat (gs f.2 a))
    (fun a z => if z (anc a, ctl) then termV h f.2 a else 1) (fun a _ => A a)).congr
    (fun _ h => h) F4 (fun _ _ => rfl) (fun _ _ => rfl)

end Stage

/-! ### The table stage -/

lemma prod_map_single {ι M : Type*} [DecidableEq ι] [Monoid M] (l : List ι) (hl : l.Nodup)
    (a : ι) (ha : a ∈ l) (v : M) : (l.map fun i => if i = a then v else 1).prod = v := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    have hb := (List.nodup_cons.1 hl).1
    rw [List.map_cons, List.prod_cons]
    by_cases e : b = a
    · subst e
      have : (l.map fun i => if i = b then v else 1).prod = 1 :=
        List.prod_eq_one fun m hm => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
          exact if_neg fun h => hb (by rw [← h]; exact hi)
      rw [if_pos rfl, this, mul_one]
    · rw [if_neg e, one_mul]
      exact ih (List.nodup_cons.1 hl).2 ((List.mem_cons.1 ha).resolve_left (Ne.symm e))

/-- Two sites in the same residue class mod `2ρ+1` are `≥ 2ρ+1` apart. -/
lemma far_of_mod (ρ : ℕ) (x y : Site L) (hxy : x ≠ y)
    (h : ∀ j, (x j : ℕ) % (2 * ρ + 1) = (y j : ℕ) % (2 * ρ + 1)) : 2 * ρ < l1dist x y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hxy
  have hv : (x j : ℕ) ≠ (y j : ℕ) := fun e => hj (Fin.ext e)
  have key : ∀ a b : ℕ, a < b → a % (2 * ρ + 1) = b % (2 * ρ + 1) → 2 * ρ + 1 ≤ b - a := by
    intro a b hab he
    have : (2 * ρ + 1) ∣ b - a := (Nat.modEq_iff_dvd' hab.le).1 he
    exact Nat.le_of_dvd (by omega) this
  have h1 := l1dist_coord x y j
  rcases Nat.lt_or_gt_of_ne hv with h2 | h2
  · have := key _ _ h2 (h j); omega
  · have := key _ _ h2 (h j).symm; omega

/-- **Table stage.** A constant-depth range-`ρ` circuit applying `P_λ` when the flags of the table
entries (one flag ancilla `flg l` at the site `x l` of entry `l`) select exactly `λ`. -/
theorem tableStage {A : ℕ} (x : Fin A → Site L) (σ : Fin A → Dat L q → Fin 4) (ρ B : ℕ)
    (hρ : ∀ l (dq : Dat L q), σ l dq ≠ 0 → l1dist (x l) dq.1 ≤ ρ)
    (flg : Fin A → Fin K) (S : Finset (Fin K)) (hS : ∀ l, flg l ∈ S) (hSB : S.card ≤ B)
    (hflg : ∀ l l', x l = x l' → flg l = flg l' → l = l') :
    ∃ C : Circuit (Wire L q K), AllG (IsLoc ρ) C ∧
      Circuit.depth C ≤ B * (2 * ρ + 1) ^ D * (3 * nbh D q ρ) ∧
      Circuit.size C ≤ A * (3 * nbh D q ρ) ∧
      ∃ order : List (Fin A), order.Nodup ∧ (∀ l, l ∈ order) ∧
        Acts (q := q) (fun _ => True) (Circuit.matrix C) id
          (fun z => (order.map fun l => if z (x l, flg l) then pauliString (σ l) else 1).prod) := by
  classical
  have hnear : ∀ l, ∀ t ∈ supp (σ l), l1dist (x l) t.1 ≤ ρ := fun l t ht =>
    hρ l t ((mem_supp _ _).1 ht)
  have hlen : ∀ l, (supp (σ l)).length ≤ nbh D q ρ := by
    intro l
    rw [supp, Finset.length_toList]
    refine card_data_near (x l) ρ _ fun t ht => hnear l t ?_
    rw [supp, Finset.mem_toList]; exact ht
  let gs : Fin A → List (Gate (Wire L q K)) := fun l => cpGates (x l, flg l) (σ l) (supp (σ l))
  have hl : ∀ l, (gs l).length ≤ 3 * nbh D q ρ := fun l =>
    le_trans (cpGates_length _ _ _) (Nat.mul_le_mul_left _ (hlen l))
  -- colour = (flag, residues of the site)
  let key : Fin A → S × (Fin D → Fin (2 * ρ + 1)) := fun l =>
    (⟨flg l, hS l⟩, fun j => ⟨(x l j : ℕ) % (2 * ρ + 1), Nat.mod_lt _ (by omega)⟩)
  let cl : S × (Fin D → Fin (2 * ρ + 1)) → List (Fin A) := fun k =>
    (Finset.univ.filter fun l => key l = k).toList
  have one : ∀ k, ∃ F : Circuit (Wire L q K), AllG (IsLoc ρ) F ∧
      Circuit.depth F ≤ 3 * nbh D q ρ ∧ Circuit.size F ≤ (cl k).length * (3 * nbh D q ρ) ∧
      Circuit.matrix F = ((cl k).map fun l => gmat (gs l)).prod := by
    intro k
    have hmem : ∀ l ∈ cl k, key l = k := fun l hl =>
      (Finset.mem_filter.1 (Finset.mem_toList.1 hl)).2
    let T : Fin A → Set (Wire L q K) := fun l =>
      {w | w = Sum.inr (x l, flg l) ∨ ∃ t : Dat L q, l1dist (x l) t.1 ≤ ρ ∧ w = Sum.inl t}
    have hT : (cl k).Pairwise fun a b => Disjoint (T a) (T b) := by
      have hnd : (cl k).Pairwise (· ≠ ·) := Finset.nodup_toList _
      refine hnd.imp_of_mem fun {a b} ha hb hab => ?_
      have hk : key a = key b := by rw [hmem a ha, hmem b hb]
      obtain ⟨k1, k2⟩ := Prod.mk.inj hk
      have hf : flg a = flg b := congrArg Subtype.val k1
      have hx : x a ≠ x b := fun e => hab (hflg a b e hf)
      have far := far_of_mod ρ (x a) (x b) hx fun j => congrArg Fin.val (congrFun k2 j)
      refine Set.disjoint_left.2 fun w hwa hwb => ?_
      rcases hwa with h1 | ⟨t, ht, h1⟩ <;> rcases hwb with h2 | ⟨u, hu, h2⟩ <;> rw [h1] at h2
      · exact hx (Prod.mk.inj (Sum.inr.inj h2)).1
      · exact Sum.inr_ne_inl h2
      · exact Sum.inl_ne_inr h2
      · rw [← Sum.inl.inj h2] at hu
        have := l1dist_triangle (x a) t.1 (x b)
        rw [l1dist_comm' t.1 (x b)] at this
        omega
    have hg : ∀ l, ∀ g ∈ gs l, IsLoc ρ g ∧ ∀ w ∈ g.support, w ∈ T l := by
      intro l g hg
      obtain ⟨h1, h2⟩ := cpGates_mem (x l, flg l) (σ l) _ g hg ρ (hnear l)
      refine ⟨h1, fun w hw => ?_⟩
      rcases h2 w hw with e | ⟨t, ht, e⟩
      · exact Or.inl e
      · exact Or.inr ⟨t, hnear l t ht, e⟩
    obtain ⟨F, _, hF, hd, hs, hm⟩ := parFamily (P := IsLoc ρ) (cl k) T (fun l => seq (gs l)) hT
      (fun l _ => allG_seq fun g hg' => ⟨loc_std (hg l g hg').1, (hg l g hg').2⟩)
      (fun l _ => allG_seq fun g hg' => (hg l g hg').1) (3 * nbh D q ρ)
      (fun l _ => by rw [seq_depth]; exact hl l)
    refine ⟨F, hF, hd, ?_, hm⟩
    rw [hs]
    have h1 := List.sum_le_card_nsmul ((cl k).map fun l => Circuit.size (seq (gs l)))
      (3 * nbh D q ρ) (fun y hy => by
        obtain ⟨l, _, rfl⟩ := List.mem_map.1 hy
        rw [seq_size]; exact hl l)
    rwa [List.length_map, smul_eq_mul] at h1
  choose F F1 F2 F3 F4 using one
  set ks := (Finset.univ : Finset (S × (Fin D → Fin (2 * ρ + 1)))).toList with hks
  have hnd : (ks.flatMap cl).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun k _ => Finset.nodup_toList _, ?_⟩
    have : ks.Pairwise (· ≠ ·) := Finset.nodup_toList _
    refine this.imp fun {a b} hab l hla hlb => hab ?_
    rw [← (Finset.mem_filter.1 (Finset.mem_toList.1 hla)).2,
      ← (Finset.mem_filter.1 (Finset.mem_toList.1 hlb)).2]
  have hall : ∀ l, l ∈ ks.flatMap cl := fun l => by
    refine List.mem_flatMap.2 ⟨key l, Finset.mem_toList.2 (Finset.mem_univ _), ?_⟩
    exact Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
  refine ⟨chain ks F, chain_allG _ _ fun k _ => F1 k, ?_, ?_, ks.flatMap cl, hnd, hall, ?_⟩
  · refine le_trans (chain_depth _ _ _ fun k _ => F2 k) (Nat.mul_le_mul_right _ ?_)
    rw [hks, Finset.length_toList, Finset.card_univ, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hSB
  · have h1 : Circuit.size (chain ks F) ≤ (ks.map fun k => (cl k).length * (3 * nbh D q ρ)).sum := by
      have : ∀ s : List (S × (Fin D → Fin (2 * ρ + 1))),
          Circuit.size (chain s F) ≤ (s.map fun k => (cl k).length * (3 * nbh D q ρ)).sum := by
        intro s
        induction s with
        | nil => simp [chain, Circuit.size]
        | cons a s ih =>
          rw [chain_cons, size_append, List.map_cons, List.sum_cons, add_comm]
          exact add_le_add (F3 a) ih
      exact this ks
    refine le_trans h1 (le_of_eq ?_)
    rw [List.sum_map_mul_right]
    congr 1
    rw [hks, Finset.sum_map_toList]
    simp only [cl, Finset.length_toList]
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin A)))
      (t := Finset.univ) (f := key) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  · set P : Z L K → Prop := fun _ => True
    have A1 : ∀ l, Acts (q := q) P (gmat (gs l)) id
        (fun z => if z (x l, flg l) then pauliString (σ l) else 1) := by
      intro l
      refine (acts_cpGates (q := q) P (x l, flg l) (σ l) (supp (σ l)) (supp_nodup _)).congr
        (fun _ h => h) rfl (fun _ _ => rfl) (fun z _ => ?_)
      rw [restr_supp]
    have B1 : ∀ k, Acts (q := q) P (Circuit.matrix (F k)) id
        (fun z => ((cl k).map fun l => if z (x l, flg l) then pauliString (σ l) else 1).prod) := by
      intro k
      exact (Acts.list_prod P (cl k) (fun l => gmat (gs l))
        (fun l z => if z (x l, flg l) then pauliString (σ l) else 1)
        (fun l _ => A1 l)).congr (fun _ h => h) (F4 k) (fun _ _ => rfl) (fun _ _ => rfl)
    refine (Acts.list_prod P ks (fun k => Circuit.matrix (F k))
      (fun k z => ((cl k).map fun l => if z (x l, flg l) then pauliString (σ l) else 1).prod)
      (fun k _ => B1 k)).congr (fun _ h => h) (chain_matrix _ _) (fun _ _ => rfl) (fun z _ => ?_)
    rw [List.flatMap_def, List.map_flatten, List.prod_flatten, List.map_map, List.map_map]
    rfl

end OptLocalHamSim.Dev.Sel
end

section
set_option linter.unusedSectionVars false

namespace OptLocalHamSim.Dev.Lcu

/-- Two enumerations of the same items, each sorted by its own order, have the same product when
the two orders agree on every non-commuting pair. -/
lemma prod_eq_of_orders {α M : Type*} [Monoid M] (V : α → M) (r1 r2 : α → α → Prop)
    (asym2 : ∀ a b, r2 a b → ¬ r2 b a)
    (agree : ∀ a b, ¬ Commute (V a) (V b) → r1 a b → r2 a b) :
    ∀ (l1 l2 : List α), l1.Perm l2 → l1.Pairwise r1 → l2.Pairwise r2 →
      (l1.map V).prod = (l2.map V).prod := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 h _ _
    rw [h.nil_eq]
  | cons a l1 ih =>
    intro l2 h h1 h2
    have ha : a ∈ l2 := h.mem_iff.1 List.mem_cons_self
    obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
    have hperm : l1.Perm (s ++ t) := (h.trans List.perm_middle).cons_inv
    have hsub : (s ++ t).Sublist (s ++ a :: t) :=
      List.Sublist.append_left (List.sublist_cons_self a t) s
    have ih' := ih (s ++ t) hperm (List.pairwise_cons.1 h1).2 (h2.sublist hsub)
    have hcomm : Commute (V a) (s.map V).prod := by
      refine Commute.list_prod_right _ _ fun m hm => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
      by_contra hc
      have hxa : r2 x a := (List.pairwise_append.1 h2).2.2 x hx a List.mem_cons_self
      have hxl : x ∈ l1 := hperm.mem_iff.2 (List.mem_append_left _ hx)
      have hax : r1 a x := (List.pairwise_cons.1 h1).1 x hxl
      exact asym2 _ _ hxa (agree a x hc hax)
    rw [List.map_cons, List.prod_cons, ih', List.map_append, List.map_append, List.map_cons,
      List.prod_append, List.prod_append, List.prod_cons, ← mul_assoc, hcomm.eq, mul_assoc]

/-- The staggered schedule.  Event `(g, u)` (segment `g`, record `u`) is performed at time
`2u + g`.  If events of segments at distance `≥ 2` commute, and events of the same record commute,
then the product in time order equals the product record by record.  (Lists are written in matrix
order: any strict orders work as long as both are read the same way.) -/
lemma staggered {M : Type*} [Monoid M] (V : ℕ × ℕ → M)
    (far : ∀ g u g' u', g + 2 ≤ g' ∨ g' + 2 ≤ g → Commute (V (g, u)) (V (g', u')))
    (same : ∀ g g' u, Commute (V (g, u)) (V (g', u)))
    (byRecord byTime : List (ℕ × ℕ)) (hp : byRecord.Perm byTime)
    (h1 : byRecord.Pairwise fun a b => a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 < b.1))
    (h2 : byTime.Pairwise fun a b =>
      2 * a.2 + a.1 < 2 * b.2 + b.1 ∨ (2 * a.2 + a.1 = 2 * b.2 + b.1 ∧ a.1 < b.1)) :
    (byRecord.map V).prod = (byTime.map V).prod := by
  refine prod_eq_of_orders V _ _ (fun a b h h' => ?_) (fun a b hc h => ?_) _ _ hp h1 h2
  · omega
  · have n1 : ¬ (a.1 + 2 ≤ b.1 ∨ b.1 + 2 ≤ a.1) := fun hf => hc (far _ _ _ _ hf)
    have n2 : a.2 ≠ b.2 := fun e => hc (by
      have := same a.1 b.1 a.2
      rw [show (b.1, a.2) = b from by rw [e]] at this
      exact this)
    omega

end OptLocalHamSim.Dev.Lcu
end

section
/-!
The pipelined schedule of SELECT.

`pipeline`: there is a constant-depth data circuit `E` such that for any classical "flag provider"
(`load t` / `unload t`) presenting at time `t` the flags of record `(t - seg)/2` to every segment,
the circuit `∏_t (load t ++ E ++ unload t)` applies `W = G_{N-1} ⋯ G_0`, where `G_u` is a table
Pauli string, the product formula `S_p`, or the identity according to the label of slot `u`.
-/

set_option linter.unusedSectionVars false

open scoped Matrix

namespace OptLocalHamSim.Dev.Sel

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T5 OptLocalHamSim.Dev.T16

/-! ### Reordering lemmas -/

section Alg

variable {M α β : Type*} [Monoid M]

lemma prod_filter_split (v : α → M) (p : α → Bool) (l : List α)
    (h : ∀ a ∈ l, ∀ b ∈ l, p a = true → p b = false → Commute (v a) (v b)) :
    (l.map v).prod = ((l.filter p).map v).prod * ((l.filter fun a => !p a).map v).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    rw [List.map_cons, List.prod_cons, ih']
    cases hp : p a
    · have hc : Commute (v a) ((l.filter p).map v).prod := by
        refine Commute.list_prod_right _ _ fun m hm => ?_
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
        obtain ⟨hb1, hb2⟩ := List.mem_filter.1 hb
        exact (h b (List.mem_cons_of_mem _ hb1) a List.mem_cons_self hb2 hp).symm
      rw [List.filter_cons_of_neg (by simp [hp]), List.filter_cons_of_pos (by simp [hp]),
        List.map_cons, List.prod_cons, ← mul_assoc, hc.eq, mul_assoc]
    · rw [List.filter_cons_of_pos hp, List.filter_cons_of_neg (by simp [hp]), List.map_cons,
        List.prod_cons, mul_assoc]

/-- Group a product by classes when different classes commute. -/
lemma prod_by_class [DecidableEq β] (v : α → M) (c : α → β) (cs : List β) (hcs : cs.Nodup)
    (l : List α) (hl : ∀ a ∈ l, c a ∈ cs)
    (h : ∀ a ∈ l, ∀ b ∈ l, c a ≠ c b → Commute (v a) (v b)) :
    (l.map v).prod = (cs.map fun g => ((l.filter fun a => decide (c a = g)).map v).prod).prod := by
  induction cs generalizing l with
  | nil =>
    have : l = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => by simpa using hl a ha
    simp [this]
  | cons g cs ih =>
    have hg := (List.nodup_cons.1 hcs).1
    rw [List.map_cons, List.prod_cons,
      prod_filter_split v (fun a => decide (c a = g)) l (fun a ha b hb h1 h2 => by
        refine h a ha b hb fun e => ?_
        rw [← e, h1] at h2
        exact Bool.noConfusion h2)]
    congr 1
    rw [ih (List.nodup_cons.1 hcs).2 (l.filter fun a => !decide (c a = g))
      (fun a ha => by
        obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
        refine (List.mem_cons.1 (hl a h1)).resolve_left fun e => ?_
        simp [e] at h2)
      (fun a ha b hb => h a (List.mem_filter.1 ha).1 b (List.mem_filter.1 hb).1)]
    refine congrArg List.prod (List.map_congr_left fun g' hg' => ?_)
    rw [List.filter_filter]
    refine congrArg (fun s => (List.map v s).prod) (List.filter_congr fun a _ => ?_)
    by_cases e : c a = g'
    · have : c a ≠ g := fun e' => hg (by rw [← e', e]; exact hg')
      simp [e, this, e ▸ this]
    · simp [e]

lemma prod_map_mul_comm (f f' : α → M) (l : List α) (hnd : l.Nodup)
    (h : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → Commute (f' a) (f b)) :
    (l.map f).prod * (l.map f').prod = (l.map fun a => f a * f' a).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := (List.nodup_cons.1 hnd).1
    have ih' := ih (List.nodup_cons.1 hnd).2 fun x hx y hy =>
      h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    have hc : Commute (f' a) (l.map f).prod := by
      refine Commute.list_prod_right _ _ fun m hm => ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
      exact h a List.mem_cons_self b (List.mem_cons_of_mem _ hb) fun e => ha (e ▸ hb)
    simp only [List.map_cons, List.prod_cons]
    rw [← ih']
    simp only [mul_assoc]
    rw [← mul_assoc (l.map f).prod, ← hc.eq, mul_assoc]

lemma prod_swap {γ : Type*} (B : α → γ → M) (ks : List α) (gs : List γ) (hnd : gs.Nodup)
    (h : ∀ k k' g g', g ≠ g' → Commute (B k g) (B k' g')) :
    (ks.map fun k => (gs.map (B k)).prod).prod =
      (gs.map fun g => (ks.map fun k => B k g).prod).prod := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih, prod_map_mul_comm _ _ _ hnd]
    intro a _ b _ hab
    refine Commute.list_prod_left _ _ fun m hm => ?_
    obtain ⟨k', _, rfl⟩ := List.mem_map.1 hm
    exact h k' k a b hab

lemma commute_closure {S T : Set M} (h : ∀ a ∈ S, ∀ b ∈ T, Commute a b) {a b : M}
    (ha : a ∈ Submonoid.closure S) (hb : b ∈ Submonoid.closure T) : Commute a b := by
  induction ha using Submonoid.closure_induction with
  | mem a ha =>
    induction hb using Submonoid.closure_induction with
    | mem b hb => exact h a ha b hb
    | one => exact Commute.one_right _
    | mul x y _ _ hx hy => exact hx.mul_right hy
  | one => exact Commute.one_left _
  | mul x y _ _ hx hy => exact hx.mul_left hy

lemma range_blocks_prod (R : ℕ → M) (N k : ℕ) :
    ((List.range (N * k)).map R).reverse.prod =
      ((List.range N).map fun u => ((List.range k).map fun j => R (u * k + j)).reverse.prod
        ).reverse.prod := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, List.range_add, List.map_append, List.reverse_append, List.prod_append, ih,
      List.range_succ, List.map_append, List.reverse_append, List.prod_append, List.map_map]
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.prod_singleton]
    rfl

lemma prod_flatMap_rev (V : β → M) (f : α → List β) (l : List α) :
    ((l.flatMap f).map V).reverse.prod = (l.map fun a => ((f a).map V).reverse.prod).reverse.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.reverse_append, List.prod_append, ih,
      List.map_cons, List.reverse_cons, List.prod_singleton]

lemma prod_reverse_comm (l : List M) (h : ∀ a ∈ l, ∀ b ∈ l, Commute a b) :
    l.reverse.prod = l.prod :=
  List.Perm.prod_eq' l.reverse_perm
    (List.pairwise_of_forall_mem_list fun a ha b hb =>
      h a (List.mem_reverse.1 ha) b (List.mem_reverse.1 hb))

end Alg

/-! ### The staggered schedule, for any family of segment operators -/

/-- The record that segment `g` works on at time `t`. -/
def cur (Nr t g : ℕ) : Option ℕ :=
  if g ≤ t ∧ (t - g) % 2 = 0 ∧ (t - g) / 2 < Nr then some ((t - g) / 2) else none

lemma cur_eq_some {Nr t g n : ℕ} : cur Nr t g = some n ↔ n < Nr ∧ t = 2 * n + g := by
  unfold cur
  split_ifs with h
  · rw [Option.some.injEq]; omega
  · simp only [reduceCtorEq, false_iff]; omega

lemma time_product {M : Type*} [Monoid M] (V : ℕ → ℕ → M) (G Nr : ℕ)
    (far : ∀ g n g' n', g + 2 ≤ g' ∨ g' + 2 ≤ g → Commute (V g n) (V g' n'))
    (same : ∀ g g' n, Commute (V g n) (V g' n)) :
    ((List.range Nr).map fun n => ((List.range G).map fun g => V g n).prod).reverse.prod =
      ((List.range (2 * Nr + G)).map fun t =>
        ((List.range G).map fun g => (cur Nr t g).elim 1 (V g)).prod).reverse.prod := by
  set byRecord := (List.range Nr).flatMap fun n => (List.range G).map fun g => (g, n) with hR
  set ev : ℕ → List (ℕ × ℕ) := fun t =>
    (List.range G).filterMap fun g => (cur Nr t g).map fun n => (g, n) with hev
  set byTime := (List.range (2 * Nr + G)).flatMap ev with hT
  have memR : ∀ a : ℕ × ℕ, a ∈ byRecord ↔ a.1 < G ∧ a.2 < Nr := by
    intro a
    simp only [hR, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨n, hn, g, hg, rfl⟩; exact ⟨hg, hn⟩
    · rintro ⟨h1, h2⟩; exact ⟨a.2, h2, a.1, h1, rfl⟩
  have memE : ∀ t (a : ℕ × ℕ), a ∈ ev t ↔ a.1 < G ∧ a.2 < Nr ∧ t = 2 * a.2 + a.1 := by
    intro t a
    simp only [hev, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff, cur_eq_some]
    constructor
    · rintro ⟨g, hg, n, hn, rfl⟩; exact ⟨hg, hn⟩
    · rintro ⟨h1, h2⟩; exact ⟨a.1, h1, a.2, h2, rfl⟩
  have memT : ∀ a : ℕ × ℕ, a ∈ byTime ↔ a.1 < G ∧ a.2 < Nr := by
    intro a
    simp only [hT, List.mem_flatMap, List.mem_range, memE]
    constructor
    · rintro ⟨t, _, h1, h2, _⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨_, by omega, h1, h2, rfl⟩
  have pwR : byRecord.Pairwise fun a b => a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 < b.1) := by
    rw [hR, List.pairwise_flatMap]
    refine ⟨fun n _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp fun h => Or.inr ⟨rfl, h⟩
    · refine List.pairwise_lt_range.imp fun {n n'} h a ha b hb => Or.inl ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
      exact h
  have pwT : byTime.Pairwise fun a b =>
      2 * a.2 + a.1 < 2 * b.2 + b.1 ∨ (2 * a.2 + a.1 = 2 * b.2 + b.1 ∧ a.1 < b.1) := by
    rw [hT, List.pairwise_flatMap]
    refine ⟨fun t _ => ?_, ?_⟩
    · refine List.Pairwise.filterMap _ (R := fun g g' => g < g') (fun g g' hgg a ha b hb => ?_)
        List.pairwise_lt_range
      obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 ha
      obtain ⟨n', hn', rfl⟩ := Option.map_eq_some_iff.1 hb
      have e1 := (cur_eq_some.1 hn).2
      have e2 := (cur_eq_some.1 hn').2
      exact Or.inr ⟨by simp only; omega, hgg⟩
    · refine List.pairwise_lt_range.imp fun {t t'} h a ha b hb => Or.inl ?_
      have e1 := ((memE t a).1 ha).2.2
      have e2 := ((memE t' b).1 hb).2.2
      omega
  have nd : ∀ (l : List (ℕ × ℕ)) (r : ℕ × ℕ → ℕ × ℕ → Prop), (∀ a, ¬ r a a) → l.Pairwise r →
      l.Nodup := fun l r hr h => h.imp fun {a b} hab e => by
    rw [← e] at hab; exact hr a hab
  have perm : byRecord.Perm byTime := by
    refine (List.perm_ext_iff_of_nodup (nd _ _ (fun a => by omega) pwR)
      (nd _ _ (fun a => by omega) pwT)).2 fun a => ?_
    rw [memR, memT]
  have key := OptLocalHamSim.Dev.Lcu.staggered (M := Mᵐᵒᵖ)
    (fun a => MulOpposite.op (V a.1 a.2))
    (fun g u g' u' h => (far g u g' u' h).op) (fun g g' u => (same g g' u).op)
    byRecord byTime perm pwR pwT
  have unop : ∀ l : List (ℕ × ℕ), (l.map fun a => MulOpposite.op (V a.1 a.2)).prod =
      MulOpposite.op ((l.map fun a => V a.1 a.2).reverse.prod) := by
    intro l
    rw [MulOpposite.op_list_prod, List.map_reverse, List.reverse_reverse, List.map_map]
    rfl
  rw [unop, unop] at key
  have key' := MulOpposite.op_injective key
  rw [hR, hT, prod_flatMap_rev, prod_flatMap_rev] at key'
  have e1 : ((List.range Nr).map fun n =>
      (((List.range G).map fun g => (g, n)).map fun a => V a.1 a.2).reverse.prod) =
      (List.range Nr).map fun n => ((List.range G).map fun g => V g n).prod := by
    refine List.map_congr_left fun n _ => ?_
    rw [List.map_map]
    refine prod_reverse_comm _ fun a ha b hb => ?_
    obtain ⟨g, _, rfl⟩ := List.mem_map.1 ha
    obtain ⟨g', _, rfl⟩ := List.mem_map.1 hb
    exact same g g' n
  have e2 : ((List.range (2 * Nr + G)).map fun t =>
      ((ev t).map fun a => V a.1 a.2).reverse.prod) =
      (List.range (2 * Nr + G)).map fun t =>
        ((List.range G).map fun g => (cur Nr t g).elim 1 (V g)).prod := by
    refine List.map_congr_left fun t _ => ?_
    have h1 : ((ev t).map fun a => V a.1 a.2).reverse.prod =
        ((ev t).map fun a => V a.1 a.2).prod := by
      refine prod_reverse_comm _ fun a ha b hb => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
      have e1 := ((memE t x).1 hx).2.2
      have e2 := ((memE t y).1 hy).2.2
      by_cases h : x.2 = y.2
      · rw [h]; exact same _ _ _
      · exact far _ _ _ _ (by omega)
    rw [h1]
    have : ∀ s : List ℕ, ((s.filterMap fun g => (cur Nr t g).map fun n => (g, n)).map
        fun a => V a.1 a.2).prod = (s.map fun g => (cur Nr t g).elim 1 (V g)).prod := by
      intro s
      induction s with
      | nil => rfl
      | cons g s ih =>
        rw [List.filterMap_cons]
        cases h : cur Nr t g with
        | none => simp [h, ih]
        | some n => simp [h, ih]
    exact this _
  rw [e1, e2] at key'
  exact key'

/-! ### The data operators of SELECT -/

variable {D q K : ℕ} {L : Fin D → ℕ}

section Pipe

variable (h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ)
variable {c : ℕ} (col : Summand h → Fin c)
variable {A : ℕ} (x : Fin A → Site L) (σ : Fin A → Dat L q → Fin 4)

/-- The operator of slot `u`: a table Pauli string, the product formula, or nothing. -/
noncomputable def Gop (p : ℕ) (s : ℝ) (ins : ℕ → Option (Fin A)) (frm : ℕ → Bool) (u : ℕ) :
    Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ :=
  match ins u with
  | some l => pauliString (σ l)
  | none => if frm u then suzuki (colorHam col) p s else 1

noncomputable def Wop (p : ℕ) (s : ℝ) (N : ℕ) (ins : ℕ → Option (Fin A)) (frm : ℕ → Bool) :
    Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ :=
  ((List.range N).map (Gop h col σ p s ins frm)).reverse.prod

/-- Flag of table entry `l` at time `t`. Records are `n = u W + k` with `k < W`; `k = 0` is the insertion,
`1 ≤ k ≤ m` the colour factors, the rest blank. -/
def tabFlag (w0 : ℕ) (j0 : Fin D) (W N : ℕ) (ins : ℕ → Option (Fin A)) (t : ℕ) (l : Fin A) :
    Bool :=
  (cur (N * W) t ((x l j0 : ℕ) / w0)).any fun n =>
    decide (n % W = 0) && decide (ins (n / W) = some l)

/-- Flag of the `k`-th colour factor at anchor site `y` at time `t`. -/
def frmFlag (w0 : ℕ) (j0 : Fin D) (W N : ℕ) (frm : ℕ → Bool) (t k : ℕ) (y : Site L) : Bool :=
  (cur (N * W) t ((y j0 : ℕ) / w0)).any fun n =>
    decide (n % W = k + 1) && frm (n / W)

set_option maxHeartbeats 2000000 in
/-- **The pipeline.** `E` is one constant-depth data circuit; the flag provider is arbitrary. -/
theorem pipeline {R : ℝ} (hh : IsLocalHam R 1 h) (hcol : IsProperColoring col) (p : ℕ) (s : ℝ)
    (ρ B w0 : ℕ) (j0 : Fin D) (hw0 : 2 * max ρ ⌊R⌋₊ < w0)
    (hρ : ∀ l (dq : Dat L q), σ l dq ≠ 0 → l1dist (x l) dq.1 ≤ ρ)
    (flg : Fin A → Fin K) (Sf : Finset (Fin K)) (hS : ∀ l, flg l ∈ Sf) (hSB : Sf.card ≤ B)
    (hflg : ∀ l l', x l = x l' → flg l = flg l' → l = l')
    (m : ℕ) (hm : m = 5 ^ (p / 2 - 1) * (2 * c))
    (fctl : ℕ → Fin K) (scr : Fin K) (hfs : ∀ k < m, fctl k ≠ scr) :
    ∃ E : Circuit (Wire L q K), AllG (IsLoc (max ρ ⌊R⌋₊)) E ∧
      Circuit.depth E ≤ B * (2 * ρ + 1) ^ D * (3 * nbh D q ρ) +
        m * (6 * nbh D q ⌊R⌋₊ + 9) ∧
      Circuit.size E ≤ A * (3 * nbh D q ρ) + m * ((∏ j, L j) * (6 * nbh D q ⌊R⌋₊ + 9)) ∧
      ∀ (N W : ℕ) (_ : m + 1 ≤ W)
        (ins : Z L K → ℕ → Option (Fin A)) (frm : Z L K → ℕ → Bool)
        (_ : ∀ z u, ins z u ≠ none → frm z u = false)
        (P : Z L K → Prop) (S : ℕ → Z L K → Z L K)
        (Ld : ℕ → Circuit (Wire L q K)) (Fin' : Circuit (Wire L q K))
        (_ : ∀ z, P z → S 0 z = z)
        (_ : ∀ t < 2 * (N * W) + L j0, ∀ z, P z →
          (Circuit.matrix (Ld t) * emb q (S t z) :
            Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) = emb q (S (t + 1) z))
        (_ : ∀ z, P z → (Circuit.matrix Fin' * emb q (S (2 * (N * W) + L j0) z) :
            Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) = emb q z)
        (_ : ∀ t < 2 * (N * W) + L j0, ∀ z, P z →
          (∀ y : Site L, S (t + 1) z (y, scr) = false) ∧
          (∀ l, S (t + 1) z (x l, flg l) = tabFlag x w0 j0 W N (ins z) t l) ∧
          (∀ k < m, ∀ y : Site L, S (t + 1) z (y, fctl k) = frmFlag w0 j0 W N (frm z) t k y)),
        Acts (q := q) P
          (Circuit.matrix
            (((List.range (2 * (N * W) + L j0)).flatMap fun t => Ld t ++ E) ++ Fin'))
          id (fun z => Wop h col σ p s N (ins z) (frm z)) := by
  classical
  set R' := ⌊R⌋₊ with hR'
  obtain ⟨T, Tg, Td, Ts, order, hnd, hall, TA⟩ :=
    tableStage (q := q) x σ ρ B hρ flg Sf hS hSB hflg
  set fl := flAux c (p / 2 - 1) s with hfl
  have hfllen : fl.length = m := by rw [hfl, flAux_length, hm]
  set fr := fl.reverse with hfr
  have hfrlen : fr.length = m := by rw [hfr, List.length_reverse, hfllen]
  -- one stage per colour factor
  have stage : ∀ k : Fin m, ∃ F : Circuit (Wire L q K), AllG (IsLoc R') F ∧
      Circuit.depth F ≤ 6 * nbh D q R' + 9 ∧
      Circuit.size F ≤ (∏ j, L j) * (6 * nbh D q R' + 9) ∧
      Acts (q := q) (fun z => ∀ y : Site L, z (y, scr) = false) (Circuit.matrix F) id
        (fun z => ((cls h col (fr[k.val]'(by rw [hfrlen]; exact k.isLt)).1).map fun a =>
          if z (anchor h hh a, fctl k) then termV h (fr[k.val]'(by rw [hfrlen]; exact k.isLt)).2 a
          else 1).prod) := fun k =>
    factorStage h col hh hcol (fctl k) scr (hfs k k.isLt) _
  choose F Fg Fd Fs FA using stage
  set Fall := chain (List.finRange m) F with hFall
  refine ⟨T ++ Fall, allG_append (allG_mono Tg fun g hg => ?_)
    (chain_allG _ _ fun k _ => allG_mono (Fg k) fun g hg => ?_), ?_, ?_, ?_⟩
  · cases g with
    | one _ _ => trivial
    | two _ _ _ _ => exact ⟨hg.1, hg.2.trans (le_max_left _ _)⟩
    | fanout _ _ _ _ => exact hg.elim
  · cases g with
    | one _ _ => trivial
    | two _ _ _ _ => exact ⟨hg.1, hg.2.trans (le_max_right _ _)⟩
    | fanout _ _ _ _ => exact hg.elim
  · rw [depth_append]
    refine add_le_add Td (le_trans (chain_depth _ _ _ fun k _ => Fd k) ?_)
    rw [List.length_finRange]
  · rw [size_append]
    refine add_le_add Ts (le_trans (chain_size _ _ _ fun k _ => Fs k) ?_)
    rw [List.length_finRange]
  intro N W hmW ins frm hexcl P S Ld Fin' hS0 hLd hFin hspec
  set Nr := N * W with hNr
  have hWpos : 0 < W := by omega
  set G := L j0 with hG
  set seg : Site L → ℕ := fun y => (y j0 : ℕ) / w0 with hseg
  have hw0pos : 0 < w0 := by omega
  have segG : ∀ y : Site L, seg y < G := fun y =>
    lt_of_le_of_lt (Nat.div_le_self _ _) (y j0).isLt
  -- sites in segments two apart are far
  have farsite : ∀ y y' : Site L, seg y + 2 ≤ seg y' ∨ seg y' + 2 ≤ seg y →
      2 * max ρ R' < l1dist y y' := by
    intro y y' hyy
    have key : ∀ a b : ℕ, a / w0 + 2 ≤ b / w0 → w0 < b - a := by
      intro a b hab
      have h1 := Nat.div_add_mod a w0
      have h2 := Nat.div_add_mod b w0
      have h3 := Nat.mod_lt a hw0pos
      have h4 := Nat.mul_le_mul_left w0 hab
      rw [Nat.mul_add] at h4
      omega
    have h1 := l1dist_coord y y' j0
    rcases hyy with h2 | h2
    · have := key _ _ h2; omega
    · have := key _ _ h2; omega
  -- elementary operators
  set Pl : Fin A → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ := fun l => pauliString (σ l)
    with hPl
  have Ttsupp : ∀ (a : Summand h), ∀ d : Dat L q, a.1.2 d ≠ 0 →
      l1dist (anchor h hh a) d.1 ≤ R' := by
    intro a d hd
    have hm' : d.1 ∈ a.1.1 := by
      by_contra hc
      exact hd (a.2.1 d hc)
    exact (summand_set h hh a).2 _ (anchor_mem h hh a) _ hm'
  have pcomm : ∀ (σ1 σ2 : Dat L q → Fin 4) (y1 y2 : Site L),
      (∀ d, σ1 d ≠ 0 → l1dist y1 d.1 ≤ max ρ R') →
      (∀ d, σ2 d ≠ 0 → l1dist y2 d.1 ≤ max ρ R') → 2 * max ρ R' < l1dist y1 y2 →
      Commute (pauliString σ1) (pauliString σ2) := by
    intro σ1 σ2 y1 y2 h1 h2 hfar
    refine OptLocalHamSim.Dev.Suz.ps_comm_of_disjoint _ _ fun d => ?_
    by_contra hc
    rw [not_or] at hc
    have a := h1 d hc.1
    have b := h2 d hc.2
    have := l1dist_triangle y1 d.1 y2
    rw [l1dist_comm' d.1 y2] at this
    omega
  have termform : ∀ (τ : ℝ) (a : Summand h), termV h τ a =
      (Real.cos (τ * pauliCoeff h a.1.1 a.1.2) : ℂ) • 1 -
        (Complex.I * (Real.sin (τ * pauliCoeff h a.1.1 a.1.2) : ℂ)) • pauliString a.1.2 :=
    fun τ a => evol_invol _ (OptLocalHamSim.Dev.Suz.ps_sq _) _ _
  have cT : ∀ (τ : ℝ) (a : Summand h) (M : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ),
      Commute (pauliString a.1.2) M → Commute (termV h τ a) M := by
    intro τ a M hM
    rw [termform]
    exact ((Commute.one_left M).smul_left _).sub_left (hM.smul_left _)
  have hsa : ∀ (a : Summand h) d, a.1.2 d ≠ 0 → l1dist (anchor h hh a) d.1 ≤ max ρ R' :=
    fun a d hd => (Ttsupp a d hd).trans (le_max_right _ _)
  have hsl : ∀ (l : Fin A) d, σ l d ≠ 0 → l1dist (x l) d.1 ≤ max ρ R' :=
    fun l d hd => (hρ l d hd).trans (le_max_left _ _)
  have c_tt : ∀ τ τ' (a b : Summand h), 2 * max ρ R' < l1dist (anchor h hh a) (anchor h hh b) →
      Commute (termV h τ a) (termV h τ' b) := fun τ τ' a b hf =>
    cT τ a _ (cT τ' b _ (pcomm _ _ _ _ (hsa b) (hsa a)
      (by rw [l1dist_comm']; exact hf))).symm
  have c_tp : ∀ τ (a : Summand h) (l : Fin A), 2 * max ρ R' < l1dist (anchor h hh a) (x l) →
      Commute (termV h τ a) (Pl l) := fun τ a l hf =>
    cT τ a _ (pcomm _ _ _ _ (hsa a) (hsl l) hf)
  have c_pp : ∀ l l' : Fin A, 2 * max ρ R' < l1dist (x l) (x l') → Commute (Pl l) (Pl l') :=
    fun l l' hf => pcomm _ _ _ _ (hsl l) (hsl l') hf
  -- the segment operators of a record
  set V : Z L K → ℕ → ℕ → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ := fun z g n =>
    if n % W = 0 then
      (ins z (n / W)).elim 1 fun l => if seg (x l) = g then Pl l else 1
    else if frm z (n / W) then
      (fr[n % W - 1]?).elim 1 fun f =>
        (((cls h col f.1).filter fun a => decide (seg (anchor h hh a) = g)).map
          (termV h f.2)).prod
    else 1 with hV
  set Sg : ℕ → Set (Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) := fun g =>
    {M | (∃ τ a, seg (anchor h hh a) = g ∧ M = termV h τ a) ∨ ∃ l, seg (x l) = g ∧ M = Pl l}
    with hSg
  have farS : ∀ g g', g + 2 ≤ g' ∨ g' + 2 ≤ g → ∀ M1 M2, M1 ∈ Submonoid.closure (Sg g) →
      M2 ∈ Submonoid.closure (Sg g') → Commute M1 M2 := by
    intro g g' hgg M1 M2 h1 h2
    refine commute_closure (fun a ha b hb => ?_) h1 h2
    have F : ∀ y y' : Site L, seg y = g → seg y' = g' → 2 * max ρ R' < l1dist y y' :=
      fun y y' e e' => farsite y y' (by rw [e, e']; exact hgg)
    rcases ha with ⟨τ, a1, e1, rfl⟩ | ⟨l1, e1, rfl⟩ <;>
      rcases hb with ⟨τ', a2, e2, rfl⟩ | ⟨l2, e2, rfl⟩
    · exact c_tt _ _ _ _ (F _ _ e1 e2)
    · exact c_tp _ _ _ (F _ _ e1 e2)
    · exact (c_tp _ _ _ (by rw [l1dist_comm']; exact F _ _ e1 e2)).symm
    · exact c_pp _ _ (F _ _ e1 e2)
  have memP : ∀ g l, seg (x l) = g → Pl l ∈ Submonoid.closure (Sg g) := fun g l e =>
    Submonoid.subset_closure (Or.inr ⟨l, e, rfl⟩)
  have memT : ∀ g τ a, seg (anchor h hh a) = g → termV h τ a ∈ Submonoid.closure (Sg g) :=
    fun g τ a e => Submonoid.subset_closure (Or.inl ⟨τ, a, e, rfl⟩)
  have memFil : ∀ g (f : Fin c × ℝ),
      (((cls h col f.1).filter fun a => decide (seg (anchor h hh a) = g)).map
        (termV h f.2)).prod ∈ Submonoid.closure (Sg g) := by
    intro g f
    refine list_prod_mem fun M hM => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hM
    exact memT g _ a (of_decide_eq_true (List.mem_filter.1 ha).2)
  have memV : ∀ z g n, V z g n ∈ Submonoid.closure (Sg g) := by
    intro z g n
    simp only [hV]
    split_ifs
    · cases ins z (n / W) with
      | none => exact one_mem _
      | some l =>
        simp only [Option.elim]
        split_ifs with e
        · exact memP g l e
        · exact one_mem _
    · cases fr[n % W - 1]? with
      | none => exact one_mem _
      | some f => exact memFil g f
    · exact one_mem _
  have colcomm : ∀ (f : Fin c × ℝ), ∀ a ∈ cls h col f.1, ∀ b ∈ cls h col f.1,
      Commute (termV h f.2 a) (termV h f.2 b) := by
    intro f a ha b hb
    have e : col a = col b := by
      rw [(Finset.mem_filter.1 (Finset.mem_toList.1 ha)).2,
        (Finset.mem_filter.1 (Finset.mem_toList.1 hb)).2]
    have := summand_commute h col hcol a b e
    exact ((this.smul_left (-(Complex.I * (f.2 : ℂ)))).smul_right
      (-(Complex.I * (f.2 : ℂ)))).exp
  have far : ∀ z g n g' n', g + 2 ≤ g' ∨ g' + 2 ≤ g → Commute (V z g n) (V z g' n') :=
    fun z g n g' n' hgg => farS g g' hgg _ _ (memV z g n) (memV z g' n')
  have same : ∀ z g g' n, Commute (V z g n) (V z g' n) := by
    intro z g g' n
    by_cases hgg : g = g'
    · rw [hgg]
    simp only [hV]
    split_ifs
    · cases ins z (n / W) with
      | none => exact Commute.one_left _
      | some l =>
        simp only [Option.elim]
        split_ifs with e e'
        · exact (hgg (e.symm.trans e')).elim
        all_goals first | exact Commute.one_left _ | exact Commute.one_right _
    · cases fr[n % W - 1]? with
      | none => exact Commute.one_left _
      | some f =>
        simp only [Option.elim]
        refine Commute.list_prod_left _ _ fun M1 h1 => Commute.list_prod_right _ _ fun M2 h2 => ?_
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h1
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h2
        exact colcomm f a (List.mem_filter.1 ha).1 b (List.mem_filter.1 hb).1
    · exact Commute.one_left _
  -- the records multiply to `W`
  have recs : ∀ z, ((List.range Nr).map fun n => ((List.range G).map fun g => V z g n).prod
      ).reverse.prod = Wop h col σ p s N (ins z) (frm z) := by
    intro z
    rw [hNr, range_blocks_prod]
    unfold Wop
    refine congrArg (fun l => (List.reverse l).prod) (List.map_congr_left fun u _ => ?_)
    have hdiv : ∀ j < W, (u * W + j) / W = u := fun j hj => by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hWpos, Nat.div_eq_of_lt hj, Nat.zero_add]
    have hmod : ∀ j < W, (u * W + j) % W = j := fun j hj => by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    have R0 : ((List.range G).map fun g => V z g (u * W + 0)).prod =
        (ins z u).elim 1 Pl := by
      simp only [hV, hmod 0 hWpos, hdiv 0 hWpos, if_true]
      cases ins z u with
      | none =>
        refine List.prod_eq_one fun M hM => ?_
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hM
        rfl
      | some l =>
        simp only [Option.elim]
        have : ∀ g : ℕ, (if seg (x l) = g then Pl l else 1) =
            (if g = seg (x l) then Pl l else 1) := fun g => if_congr eq_comm rfl rfl
        simp only [this]
        exact prod_map_single _ List.nodup_range _ (List.mem_range.2 (segG _)) _
    have Rj : ∀ (j : ℕ) (hj : j < m), ((List.range G).map fun g =>
        V z g (u * W + (j + 1))).prod =
        if frm z u then factor (colorHam col) (fr[j]'(by rw [hfrlen]; exact hj)) else 1 := by
      intro j hj
      have hj' : j + 1 < W := by omega
      have hjl : j < fr.length := by rw [hfrlen]; exact hj
      simp only [hV, hmod _ hj', hdiv _ hj', Nat.succ_ne_zero, if_false, Nat.add_sub_cancel,
        List.getElem?_eq_getElem hjl, Option.elim]
      split_ifs with hf
      · unfold factor
        rw [evol_color h col hcol]
        exact (prod_by_class (termV h fr[j].2) (fun a => seg (anchor h hh a)) (List.range G)
          List.nodup_range (cls h col fr[j].1) (fun a _ => List.mem_range.2 (segG _))
          (fun a ha b hb _ => colcomm _ a ha b hb)).symm
      · exact List.prod_eq_one fun M hM => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.1 hM; rfl
    have blank : ((List.range (W - (m + 1))).map fun i => ((List.range G).map fun g =>
        V z g (u * W + (m + 1 + i))).prod).reverse.prod = 1 := by
      refine List.prod_eq_one fun M hM => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hM)
      have hlt : m + 1 + i < W := by have := List.mem_range.1 hi; omega
      refine List.prod_eq_one fun M hM => ?_
      obtain ⟨g, _, rfl⟩ := List.mem_map.1 hM
      have hnone : fr[m + 1 + i - 1]? = none := List.getElem?_eq_none (by omega)
      simp only [hV, hmod _ hlt, hdiv _ hlt, if_neg (show m + 1 + i ≠ 0 by omega), hnone,
        Option.elim, ite_self]
    have split : (List.range W).map (fun j => ((List.range G).map fun g => V z g (u * W + j)).prod)
        = (List.range (m + 1)).map (fun j => ((List.range G).map fun g => V z g (u * W + j)).prod)
          ++ (List.range (W - (m + 1))).map (fun i => ((List.range G).map fun g =>
            V z g (u * W + (m + 1 + i))).prod) := by
      have e : List.range W = List.range (m + 1) ++
          (List.range (W - (m + 1))).map (m + 1 + ·) := by
        rw [← List.range_add, Nat.add_sub_cancel' hmW]
      conv_lhs => rw [e]
      rw [List.map_append, List.map_map]
      rfl
    rw [split, List.reverse_append, List.prod_append, blank, one_mul]
    rw [List.range_succ_eq_map, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_singleton, List.map_map, R0]
    have rest : (List.range m).map ((fun j => ((List.range G).map fun g =>
        V z g (u * W + j)).prod) ∘ Nat.succ) =
        fr.map fun f => if frm z u then factor (colorHam col) f else 1 := by
      refine List.ext_getElem (by simp [hfrlen]) fun j h1 h2 => ?_
      rw [List.getElem_map, List.getElem_map, List.getElem_range]
      exact Rj j (by simpa using h1)
    rw [rest]
    unfold Gop
    cases hi : ins z u with
    | some l =>
      have hf : frm z u = false := hexcl z u (by rw [hi]; simp)
      have : (fr.map fun f => if frm z u then factor (colorHam col) f else 1).reverse.prod = 1 := by
        refine List.prod_eq_one fun M hM => ?_
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hM)
        rw [hf]; rfl
      rw [this, one_mul]
      rfl
    | none =>
      simp only [Option.elim, mul_one]
      cases frm z u
      · refine List.prod_eq_one fun M hM => ?_
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hM)
        rfl
      · simp only [if_true]
        rw [hfr, List.map_reverse, List.reverse_reverse, hfl]
        exact (suzukiAux_list _ _ _).symm
  -- one time step
  have step : ∀ t < 2 * Nr + G, ∀ z, P z →
      (Circuit.matrix (T ++ Fall) * emb q (S (t + 1) z) :
        Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) =
      (emb q (S (t + 1) z) * ((List.range G).map fun g => (cur Nr t g).elim 1 (V z g)).prod :
        Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) := by
    intro t ht z hz
    obtain ⟨hscr, htab, hfrm⟩ := hspec t ht z hz
    have FallA : Acts (q := q) (fun z => ∀ y : Site L, z (y, scr) = false)
        (Circuit.matrix Fall) id (fun z => ((List.finRange m).map fun k : Fin m =>
          ((cls h col (fr[k.val]'(by rw [hfrlen]; exact k.isLt)).1).map fun a =>
            if z (anchor h hh a, fctl k) then
              termV h (fr[k.val]'(by rw [hfrlen]; exact k.isLt)).2 a else 1).prod).prod) := by
      refine (Acts.list_prod _ (List.finRange m) (fun k => Circuit.matrix (F k))
        (fun (k : Fin m) z => ((cls h col (fr[k.val]'(by rw [hfrlen]; exact k.isLt)).1).map
          fun a => if z (anchor h hh a, fctl k) then
            termV h (fr[k.val]'(by rw [hfrlen]; exact k.isLt)).2 a else 1).prod)
        (fun k _ => FA k)).congr (fun _ h => h) (chain_matrix _ _) (fun _ _ => rfl)
        (fun _ _ => rfl)
    have TAQ : Acts (q := q) (fun z => ∀ y : Site L, z (y, scr) = false) (Circuit.matrix T) id
        (fun z => (order.map fun l => if z (x l, flg l) then pauliString (σ l) else 1).prod) :=
      TA.congr (fun _ _ => trivial) rfl (fun _ _ => rfl) (fun _ _ => rfl)
    have EA := TAQ.mul FallA (fun _ h => h) (S (t + 1) z) hscr
    rw [circ_append, EA]
    refine congrArg (fun M => (emb q (S (t + 1) z) * M :
      Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ)) ?_
    simp only [id]
    set z' := S (t + 1) z with hz'
    -- the active operators, by segment and colour factor
    set Fk : Fin m → Fin c × ℝ := fun k => fr[k.val]'(by rw [hfrlen]; exact k.isLt) with hFk
    set Cg : Fin m → ℕ → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ := fun k g =>
      (((cls h col (Fk k).1).filter fun a => decide (seg (anchor h hh a) = g)).map fun a =>
        if frmFlag w0 j0 W N (frm z) t k (anchor h hh a) then termV h (Fk k).2 a else 1).prod
      with hCg
    set Tg' : ℕ → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ := fun g =>
      ((order.filter fun l => decide (seg (x l) = g)).map fun l =>
        if tabFlag x w0 j0 W N (ins z) t l then Pl l else 1).prod with hTg'
    have act : ∀ g g' n n', cur Nr t g = some n → cur Nr t g' = some n' → g ≠ g' →
        g + 2 ≤ g' ∨ g' + 2 ≤ g := by
      intro g g' n n' h1 h2 hne
      have a := (cur_eq_some.1 h1).2
      have b := (cur_eq_some.1 h2).2
      omega
    have tabnone : ∀ l, cur Nr t (seg (x l)) = none →
        tabFlag x w0 j0 W N (ins z) t l = false := by
      intro l hl
      show (cur (N * W) t (seg (x l))).any _ = false
      rw [← hNr, hl]; rfl
    have frmnone : ∀ k (y : Site L), cur Nr t (seg y) = none →
        frmFlag w0 j0 W N (frm z) t k y = false := by
      intro k y hl
      show (cur (N * W) t (seg y)).any _ = false
      rw [← hNr, hl]; rfl
    have Cnone : ∀ k g, cur Nr t g = none → Cg k g = 1 := by
      intro k g hg
      refine List.prod_eq_one fun M hM => ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hM
      have e := of_decide_eq_true (List.mem_filter.1 ha).2
      rw [frmnone _ _ (by rw [e]; exact hg)]; rfl
    have Tnone : ∀ g, cur Nr t g = none → Tg' g = 1 := by
      intro g hg
      refine List.prod_eq_one fun M hM => ?_
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hM
      have e := of_decide_eq_true (List.mem_filter.1 hl).2
      rw [tabnone _ (by rw [e]; exact hg)]; rfl
    have Cmem : ∀ k g, Cg k g ∈ Submonoid.closure (Sg g) := by
      intro k g
      refine list_prod_mem fun M hM => ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hM
      split_ifs
      · exact memT g _ a (of_decide_eq_true (List.mem_filter.1 ha).2)
      · exact one_mem _
    have Tmem : ∀ g, Tg' g ∈ Submonoid.closure (Sg g) := by
      intro g
      refine list_prod_mem fun M hM => ?_
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hM
      split_ifs
      · exact memP g l (of_decide_eq_true (List.mem_filter.1 hl).2)
      · exact one_mem _
    have cross : ∀ g g' (M1 M2 : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ), g ≠ g' →
        M1 ∈ Submonoid.closure (Sg g) → M2 ∈ Submonoid.closure (Sg g') →
        (cur Nr t g = none → M1 = 1) → (cur Nr t g' = none → M2 = 1) → Commute M1 M2 := by
      intro g g' M1 M2 hne m1 m2 n1 n2
      cases h1 : cur Nr t g with
      | none => rw [n1 h1]; exact Commute.one_left _
      | some n =>
        cases h2 : cur Nr t g' with
        | none => rw [n2 h2]; exact Commute.one_right _
        | some n' => exact farS g g' (act g g' n n' h1 h2 hne) _ _ m1 m2
    have hT : (order.map fun l => if z' (x l, flg l) then pauliString (σ l) else 1).prod =
        ((List.range G).map Tg').prod := by
      have e : (order.map fun l => if z' (x l, flg l) then pauliString (σ l) else 1) =
          order.map fun l => if tabFlag x w0 j0 W N (ins z) t l then Pl l else 1 :=
        List.map_congr_left fun l _ => by rw [htab l]
      rw [e]
      refine prod_by_class _ (fun l => seg (x l)) (List.range G) List.nodup_range order
        (fun l _ => List.mem_range.2 (segG _)) (fun a _ b _ hab => ?_)
      refine cross _ _ _ _ hab ?_ ?_ (fun h1 => by rw [tabnone a h1]; rfl)
        (fun h1 => by rw [tabnone b h1]; rfl)
      · split_ifs
        · exact memP _ _ rfl
        · exact one_mem _
      · split_ifs
        · exact memP _ _ rfl
        · exact one_mem _
    have hC : ∀ k : Fin m, ((cls h col (Fk k).1).map fun a =>
        if z' (anchor h hh a, fctl k) then termV h (Fk k).2 a else 1).prod =
        ((List.range G).map (Cg k)).prod := by
      intro k
      have e : ((cls h col (Fk k).1).map fun a =>
          if z' (anchor h hh a, fctl k) then termV h (Fk k).2 a else 1) =
          (cls h col (Fk k).1).map fun a =>
            if frmFlag w0 j0 W N (frm z) t k (anchor h hh a) then termV h (Fk k).2 a else 1 :=
        List.map_congr_left fun a _ => by rw [hfrm k k.isLt]
      rw [e]
      refine prod_by_class _ (fun a => seg (anchor h hh a)) (List.range G) List.nodup_range _
        (fun a _ => List.mem_range.2 (segG _)) (fun a _ b _ hab => ?_)
      refine cross _ _ _ _ hab ?_ ?_ (fun h1 => by rw [frmnone _ _ h1]; rfl)
        (fun h1 => by rw [frmnone _ _ h1]; rfl)
      · split_ifs
        · exact memT _ _ _ rfl
        · exact one_mem _
      · split_ifs
        · exact memT _ _ _ rfl
        · exact one_mem _
    show ((List.finRange m).map fun k : Fin m => ((cls h col (Fk k).1).map fun a =>
        if z' (anchor h hh a, fctl k) then termV h (Fk k).2 a else 1).prod).prod *
      (order.map fun l => if z' (x l, flg l) then pauliString (σ l) else 1).prod = _
    rw [hT]
    simp only [hC]
    rw [prod_swap Cg (List.finRange m) (List.range G) List.nodup_range
      (fun k k' g g' hne => cross g g' _ _ hne (Cmem k g) (Cmem k' g') (Cnone k g)
        (Cnone k' g')),
      prod_map_mul_comm _ Tg' (List.range G) List.nodup_range (fun a _ b _ hab => by
        refine cross a b _ _ hab (Tmem a) (list_prod_mem fun M hM => ?_) (Tnone a)
          (fun hb => List.prod_eq_one fun M hM => ?_)
        · obtain ⟨k, _, rfl⟩ := List.mem_map.1 hM
          exact Cmem k b
        · obtain ⟨k, _, rfl⟩ := List.mem_map.1 hM
          exact Cnone k b hb)]
    refine congrArg List.prod (List.map_congr_left fun g _ => ?_)
    cases hg : cur Nr t g with
    | none =>
      rw [Tnone g hg, mul_one]
      exact List.prod_eq_one fun M hM => by
        obtain ⟨k, _, rfl⟩ := List.mem_map.1 hM
        exact Cnone k g hg
    | some n =>
      simp only [Option.elim]
      have tabv : ∀ l, seg (x l) = g → tabFlag x w0 j0 W N (ins z) t l =
          (decide (n % W = 0) && decide (ins z (n / W) = some l)) := by
        intro l e
        show (cur (N * W) t (seg (x l))).any _ = _
        rw [← hNr, e, hg]; rfl
      have frmv : ∀ k (y : Site L), seg y = g → frmFlag w0 j0 W N (frm z) t k y =
          (decide (n % W = k + 1) && frm z (n / W)) := by
        intro k y e
        show (cur (N * W) t (seg y)).any _ = _
        rw [← hNr, e, hg]; rfl
      have Cv : ∀ k : Fin m, Cg k g =
          if n % W = k.val + 1 ∧ frm z (n / W) = true then
            (((cls h col (Fk k).1).filter fun a => decide (seg (anchor h hh a) = g)).map
              (termV h (Fk k).2)).prod else 1 := by
        intro k
        split_ifs with hc'
        · refine congrArg List.prod (List.map_congr_left fun a ha => ?_)
          rw [frmv _ _ (of_decide_eq_true (List.mem_filter.1 ha).2), hc'.2]
          simp [hc'.1]
        · refine List.prod_eq_one fun M hM => ?_
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hM
          rw [frmv _ _ (of_decide_eq_true (List.mem_filter.1 ha).2), if_neg]
          simpa using hc'
      by_cases h0 : n % W = 0
      · have hC1 : ((List.finRange m).map fun k => Cg k g).prod = 1 :=
          List.prod_eq_one fun M hM => by
            obtain ⟨k, _, rfl⟩ := List.mem_map.1 hM
            rw [Cv, if_neg]; omega
        rw [hC1, one_mul]
        simp only [hV, h0, if_true]
        cases hi : ins z (n / W) with
        | none =>
          refine List.prod_eq_one fun M hM => ?_
          obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hM
          rw [tabv l (of_decide_eq_true (List.mem_filter.1 hl).2), hi]
          simp
        | some l0 =>
          simp only [Option.elim]
          have e : ((order.filter fun l => decide (seg (x l) = g)).map fun l =>
              if tabFlag x w0 j0 W N (ins z) t l then Pl l else 1) =
              (order.filter fun l => decide (seg (x l) = g)).map fun l =>
                if l = l0 then Pl l0 else 1 := by
            refine List.map_congr_left fun l hl => ?_
            rw [tabv l (of_decide_eq_true (List.mem_filter.1 hl).2), hi]
            by_cases e : l = l0
            · subst e; simp [h0]
            · simp [e, Ne.symm e]
          show ((order.filter fun l => decide (seg (x l) = g)).map fun l =>
            if tabFlag x w0 j0 W N (ins z) t l then Pl l else 1).prod = _
          rw [e]
          split_ifs with hs
          · exact prod_map_single _ (hnd.filter _) l0
              (List.mem_filter.2 ⟨hall l0, decide_eq_true hs⟩) _
          · refine List.prod_eq_one fun M hM => ?_
            obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hM
            refine if_neg fun e' => hs ?_
            rw [← e']
            exact of_decide_eq_true (List.mem_filter.1 hl).2
      · have hT1 : Tg' g = 1 := List.prod_eq_one fun M hM => by
          obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hM
          rw [tabv l (of_decide_eq_true (List.mem_filter.1 hl).2)]
          simp [h0]
        rw [hT1, mul_one]
        simp only [hV, h0, if_false]
        by_cases hlt : n % W < m + 1
        swap
        · have hnone : fr[n % W - 1]? = none := List.getElem?_eq_none (by omega)
          rw [hnone]
          simp only [Option.elim, ite_self]
          refine List.prod_eq_one fun M hM => ?_
          obtain ⟨k, _, rfl⟩ := List.mem_map.1 hM
          have := k.isLt
          rw [Cv, if_neg]
          rintro ⟨e, _⟩
          omega
        let k1 : Fin m := ⟨n % W - 1, by omega⟩
        have hk1 : n % W = k1.val + 1 := by simp only [k1]; omega
        have hk1l : n % W - 1 < fr.length := by rw [hfrlen]; exact k1.isLt
        rw [List.getElem?_eq_getElem hk1l]
        simp only [Option.elim]
        split_ifs with hf
        · have e : ((List.finRange m).map fun k => Cg k g) =
              (List.finRange m).map fun k => if k = k1 then Cg k1 g else 1 := by
            refine List.map_congr_left fun k _ => ?_
            by_cases e : k = k1
            · rw [if_pos e, e]
            · rw [if_neg e, Cv, if_neg]
              rintro ⟨hc', _⟩
              exact e (Fin.ext (by omega))
          rw [e, prod_map_single _ (List.nodup_finRange _) k1 (List.mem_finRange _), Cv,
            if_pos ⟨hk1, hf⟩]
        · refine List.prod_eq_one fun M hM => ?_
          obtain ⟨k, _, rfl⟩ := List.mem_map.1 hM
          rw [Cv, if_neg]
          exact fun hc' => hf hc'.2
  -- all time steps
  have total : ∀ τ ≤ 2 * Nr + G, ∀ z, P z →
      (Circuit.matrix ((List.range τ).flatMap fun t => Ld t ++ (T ++ Fall)) * emb q z :
        Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) =
      (emb q (S τ z) * ((List.range τ).map fun t =>
        ((List.range G).map fun g => (cur Nr t g).elim 1 (V z g)).prod).reverse.prod :
        Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) := by
    intro τ
    induction τ with
    | zero =>
      intro _ z hz
      rw [hS0 z hz]
      simp [Circuit.matrix]
    | succ τ ih =>
      intro hτ z hz
      rw [List.range_succ, List.flatMap_append, List.map_append, List.reverse_append,
        List.prod_append, circ_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Matrix.mul_assoc, ih (by omega) z hz, circ_append, ← Matrix.mul_assoc,
        Matrix.mul_assoc (Circuit.matrix (T ++ Fall)), hLd τ (by omega) z hz,
        step τ (by omega) z hz, Matrix.mul_assoc]
      simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.prod_singleton]
  intro z hz
  rw [circ_append, Matrix.mul_assoc, total _ le_rfl z hz, ← Matrix.mul_assoc, hFin z hz]
  refine congrArg (fun M => (emb q z * M : Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ)) ?_
  beta_reduce
  rw [← recs z, time_product (V z) G Nr (far z) (same z)]

end Pipe

end OptLocalHamSim.Dev.Sel
end

section
/-! The statement of the classical-control leaf, as a `Prop`. -/

open scoped Matrix

namespace OptLocalHamSim.Dev.Sel

open OptLocalHamSim ConstDepthUnitary

def ControlStatement : Prop :=
  ∀ (D q : ℕ) (hD : 1 ≤ D) (_ : 1 ≤ q) (B m wmin : ℕ) (Ctab cm cp Cpar : ℝ) (_ : 0 < cm)
    (_ : cm ≤ cp),
    ∃ M₀ C : ℝ, 0 < C ∧ ∃ Ks Kw : ℕ,
      ∀ M : ℝ, M₀ ≤ M → ∀ (L : Fin D → ℕ), (∀ j, cm * M ≤ (L j : ℝ) ∧ (L j : ℝ) ≤ cp * M) →
      ∀ a : ℕ, ((2 ^ a : ℕ) : ℝ) ≤ Ctab * ((∏ j, L j : ℕ) : ℝ) →
      ∀ d : LCUData (Dat L q → Bool), d.A = 2 ^ a → 1 ≤ d.r → d.p + 1 ≤ d.Q →
        (d.r : ℝ) * Real.log M ≤ Cpar * M → (d.Q : ℝ) * Real.log M ≤ Cpar * M →
        (∀ l, ‖d.χ l‖ ≤ 1) → (∀ l, ∀ β < d.m, ‖d.zfac l β‖ ≤ 1) →
      ∀ x : Fin d.A → Site L, (∀ y : Site L, (Finset.univ.filter fun l => x l = y).card ≤ B) →
      ∃ (e : (Fin a → Bool) ≃ Fin d.A)
        (pos : Fin d.N × (Unit ⊕ Fin a ⊕ Fin d.m ⊕ Fin (d.m + 3)) → Site L × Fin Ks)
        (w₀ : ℕ) (flg : Fin d.A → Fin Kw) (fctl : Fin m → Fin Kw) (scr : Fin Kw)
        (Ph Fin' : Circuit (Wire L q (Ks + Kw))) (Ld : ℕ → Circuit (Wire L q (Ks + Kw))),
        Function.Injective pos ∧ wmin < w₀ ∧
        (∀ l l', x l = x l' → flg l = flg l' → l = l') ∧ (∀ k, fctl k ≠ scr) ∧
        IsNN Ph ∧ IsNN Fin' ∧ (∀ t, IsNN (Ld t)) ∧
        ((Circuit.depth Ph + Circuit.depth Fin' +
            ∑ t ∈ Finset.range (2 * (d.N * (m + 1)) + L ⟨0, hD⟩), Circuit.depth (Ld t) : ℕ) : ℝ)
          ≤ C * M ∧
        ((Circuit.size Ph + Circuit.size Fin' +
            ∑ t ∈ Finset.range (2 * (d.N * (m + 1)) + L ⟨0, hD⟩), Circuit.size (Ld t) : ℕ) : ℝ)
          ≤ C * ((∏ j, L j : ℕ) : ℝ) * M ∧
        -- every setting `y` of the signal ancillas, with the work ancillas zero
        ∀ (y : Site L × Fin Ks → Bool) (z₀ : Anc L (Ks + Kw) → Bool),
          (∀ (s : Site L) (k : Fin Ks), z₀ (s, Fin.castAdd Kw k) = y (s, k)) →
          (∀ (s : Site L) (k : Fin Kw), z₀ (s, Fin.natAdd Ks k) = false) →
          ∀ z : d.Label,
            (∀ u, (z u).1 = y (pos (u, .inl ())) ∧
              (z u).2.1 = e (fun i => y (pos (u, .inr (.inl i)))) ∧
              ∀ β : Fin d.m, ((z u).2.2 : ℕ).testBit β = y (pos (u, .inr (.inr (.inl β))))) →
          ∃ S : ℕ → (Anc L (Ks + Kw) → Bool),
            S 0 = z₀ ∧
            -- `Ph` is diagonal with the SELECT phase
            (∀ (u : Wire L q (Ks + Kw) → Bool) (dq : Dat L q → Bool),
              Circuit.matrix Ph u (Sum.elim dq z₀) =
                if u = Sum.elim dq z₀ then
                  ∏ v : Fin d.N, ∏ k : Fin (d.m + 3),
                    if d.IsActive z v ∧ (z v).1 = true then
                      Dph (if k.val = 0 then (d.fJ (z v).2.2 : ℂ)
                          else if k.val = 1 then (d.gam (d.btil z v) : ℂ)
                          else if k.val = 2 then d.χ (z v).2.1
                          else if ((z v).2.2 : ℕ).testBit (k.val - 3) then
                            d.zfac (z v).2.1 (k.val - 3) else 1)
                        (y (pos (v, .inr (.inr (.inr k))))) (y (pos (v, .inr (.inr (.inr k)))))
                    else 1
                else 0) ∧
            -- the loading circuits are basis permutations of the ancillas, data untouched
            (∀ t < 2 * (d.N * (m + 1)) + L ⟨0, hD⟩,
              ∀ (u : Wire L q (Ks + Kw) → Bool) (dq : Dat L q → Bool),
                Circuit.matrix (Ld t) u (Sum.elim dq (S t)) =
                  if u = Sum.elim dq (S (t + 1)) then 1 else 0) ∧
            (∀ (u : Wire L q (Ks + Kw) → Bool) (dq : Dat L q → Bool),
              Circuit.matrix Fin' u (Sum.elim dq (S (2 * (d.N * (m + 1)) + L ⟨0, hD⟩))) =
                if u = Sum.elim dq z₀ then 1 else 0) ∧
            -- the flags presented at time `t`
            ∀ t < 2 * (d.N * (m + 1)) + L ⟨0, hD⟩,
              (∀ s : Site L, S (t + 1) (s, Fin.natAdd Ks scr) = false) ∧
              (∀ l : Fin d.A, S (t + 1) (x l, Fin.natAdd Ks (flg l)) = true ↔
                ∃ v : Fin d.N, t = 2 * (v.val * (m + 1)) + (x l ⟨0, hD⟩ : ℕ) / w₀ ∧
                  d.IsActive z v ∧ (z v).1 = true ∧ (z v).2.1 = l) ∧
              (∀ (s : Site L) (k : Fin m), S (t + 1) (s, Fin.natAdd Ks (fctl k)) = true ↔
                ∃ v : Fin d.N, t = 2 * (v.val * (m + 1) + (k.val + 1)) + (s ⟨0, hD⟩ : ℕ) / w₀ ∧
                  d.IsActive z v ∧ (z v).1 = false)

end OptLocalHamSim.Dev.Sel
end

section
open scoped Matrix

set_option linter.unusedSectionVars false

namespace OptLocalHamSim.Dev.Lcu

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T5 OptLocalHamSim.Dev.T16

/-! ### Real rotations -/

noncomputable def rotMat (p : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun x y =>
    if x = y then ((Real.sqrt (1 - p) : ℝ) : ℂ)
    else if x then ((Real.sqrt p : ℝ) : ℂ) else -((Real.sqrt p : ℝ) : ℂ)

lemma rotMat_mem (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    rotMat p ∈ Matrix.unitaryGroup Bool ℂ := by
  have a : ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0]
  have b : ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) = 1 - (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    push_cast; ring
  rw [Matrix.mem_unitaryGroup_iff]
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_bool]
  simp only [Matrix.star_apply, rotMat, Matrix.of_apply]
  cases x <;> cases y <;> simp [Complex.conj_ofReal] <;> first
    | linear_combination a + b
    | ring

noncomputable def rot (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : Matrix.unitaryGroup Bool ℂ :=
  ⟨rotMat p, rotMat_mem p h0 h1⟩

lemma rot_weight (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) :
    star ((rot p h0 h1 : Matrix Bool Bool ℂ) b false) *
        (rot p h0 h1 : Matrix Bool Bool ℂ) b false = ((if b then p else 1 - p : ℝ) : ℂ) := by
  show star (rotMat p b false) * rotMat p b false = _
  cases b <;> simp only [rotMat, Matrix.of_apply, Bool.false_eq_true, if_true, if_false,
    Bool.true_eq_false] <;>
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt]
  · linarith
  · exact h0

/-! ### The preparation layer and the block it cuts out -/

section Layer

variable {D q Ks Kw : ℕ} {L : Fin D → ℕ}

/-- The wire of signal ancilla `s`. -/
abbrev sigWire (s : Site L × Fin Ks) : Wire L q (Ks + Kw) := Sum.inr (s.1, Fin.castAdd Kw s.2)

/-- Data basis state `d`, signal ancillas `y`, work ancillas zero. -/
def basis (y : Site L × Fin Ks → Bool) (d : Dat L q → Bool) : Wire L q (Ks + Kw) → Bool :=
  Sum.elim d fun a => Fin.addCases (fun k => y (a.1, k)) (fun _ => false) a.2

/-- `|y⟩_sig |0⟩_work ⊗ I`. -/
def emb (y : Site L × Fin Ks → Bool) :
    Matrix (Wire L q (Ks + Kw) → Bool) (Dat L q → Bool) ℂ :=
  Matrix.of fun w d => if w = basis y d then 1 else 0

lemma basis_sig (y : Site L × Fin Ks → Bool) (d : Dat L q → Bool) (s : Site L × Fin Ks) :
    basis (Kw := Kw) y d (sigWire s) = y s := by
  simp [basis, sigWire]

lemma basis_inj {y y' : Site L × Fin Ks → Bool} {d d' : Dat L q → Bool}
    (h : basis (Kw := Kw) y d = basis y' d') : y = y' ∧ d = d' := by
  constructor
  · funext s
    have := congrFun h (sigWire s)
    rwa [basis_sig, basis_sig] at this
  · funext x
    exact congrFun h (Sum.inl x)

lemma basis_update (y : Site L × Fin Ks → Bool) (d : Dat L q → Bool) (s : Site L × Fin Ks)
    (c : Bool) :
    Function.update (basis (Kw := Kw) y d) (sigWire s) c = basis (Function.update y s c) d := by
  funext w
  rcases w with x | ⟨x, k⟩
  · rw [Function.update_of_ne (by simp [sigWire])]
    rfl
  · induction k using Fin.addCases with
    | left k =>
      by_cases h : (x, k) = s
      · subst h
        rw [show (Sum.inr (x, Fin.castAdd Kw k) : Wire L q (Ks + Kw)) = sigWire (x, k) from rfl,
          Function.update_self, basis_sig, Function.update_self]
      · rw [Function.update_of_ne]
        · simp [basis, Function.update_of_ne h]
        · intro e
          apply h
          obtain ⟨e1, e2⟩ := Prod.mk.inj (Sum.inr.inj e)
          exact Prod.ext e1 (Fin.castAdd_injective _ _ e2)
    | right k =>
      rw [Function.update_of_ne]
      · simp [basis]
      · intro e
        have := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj e)).2
        simp [Fin.val_natAdd] at this
        omega

lemma emb_orth (y y' : Site L × Fin Ks → Bool) :
    (((emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) y)ᴴ * (emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) y' :
      Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) = if y = y' then 1 else 0 := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, emb, Matrix.of_apply]
  rw [Finset.sum_eq_single (basis y a)]
  · rw [if_pos rfl, star_one, one_mul]
    by_cases h : y = y'
    · subst h
      rw [if_pos rfl, Matrix.one_apply]
      refine if_congr ?_ rfl rfl
      exact ⟨fun e => (basis_inj e).2, fun e => by rw [e]⟩
    · rw [if_neg h, if_neg (fun e => h (basis_inj e).1)]
      rfl
  · intro w _ hw
    rw [if_neg hw, star_zero, zero_mul]
  · simp

lemma sum_form {β : Type*} [Fintype β] (c : β → ℂ) (f : β → Site L × Fin Ks → Bool) :
    ∃ c' : (Site L × Fin Ks → Bool) → ℂ,
      ∑ b, c b • (emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) (f b) =
        ∑ z, c' z • (emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) z := by
  classical
  refine ⟨fun z => ∑ b, if f b = z then c b else 0, ?_⟩
  simp only [Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

/-- Product of one-qubit gates on distinct signal wires, applied to `|y⟩`. -/
lemma gates_emb {ι : Type} [DecidableEq ι] (pos : ι → Site L × Fin Ks)
    (hpos : Function.Injective pos) (u : ι → Matrix.unitaryGroup Bool ℂ) (l : List ι)
    (hl : l.Nodup) (y : Site L × Fin Ks → Bool) :
    ((l.map fun i => (Gate.one (sigWire (q := q) (Kw := Kw) (pos i)) (u i)).matrix).prod * (emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) y :
      Matrix (Wire L q (Ks + Kw) → Bool) (Dat L q → Bool) ℂ) =
      ∑ b : {i // i ∈ l} → Bool,
        (∏ i, (u i.1 : Matrix Bool Bool ℂ) (b i) (y (pos i.1))) •
          (emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) (fun s => if h : ∃ i : {i // i ∈ l}, pos i.1 = s then b h.choose else y s) := by
  classical
  -- entrywise form of the product
  have one_emb : ∀ (i : ι) (z : Site L × Fin Ks → Bool),
      ((Gate.one (sigWire (q := q) (Kw := Kw) (pos i)) (u i)).matrix * (emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) z : Matrix (Wire L q (Ks + Kw) → Bool) (Dat L q → Bool) ℂ) =
        ∑ c : Bool, (u i : Matrix Bool Bool ℂ) c (z (pos i)) •
          (emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) (Function.update z (pos i) c) := by
    intro i z
    ext w d
    rw [Matrix.mul_apply]
    simp only [emb, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [one_apply', basis_sig]
    simp only [← basis_update]
    by_cases h : ∀ v, v ≠ sigWire (pos i) → w v = basis z d v
    · rw [if_pos h]
      have hw : w = Function.update (basis z d) (sigWire (pos i)) (w (sigWire (pos i))) := by
        funext v
        by_cases hv : v = sigWire (pos i)
        · rw [hv, Function.update_self]
        · rw [Function.update_of_ne hv]; exact h v hv
      rw [Finset.sum_eq_single (w (sigWire (pos i)))]
      · rw [if_pos hw]
      · intro c _ hc
        rw [if_neg]
        intro e
        apply hc
        rw [e, Function.update_self]
      · simp
    · rw [if_neg h]
      refine (Finset.sum_eq_zero fun c _ => ?_).symm
      rw [if_neg]
      intro e
      exact h fun v hv => by rw [e, Function.update_of_ne hv]
  -- the whole list, as a sum over output basis states
  have main : ∀ (l : List ι), l.Nodup → ∀ y : Site L × Fin Ks → Bool,
      ((l.map fun i => (Gate.one (sigWire (q := q) (Kw := Kw) (pos i)) (u i)).matrix).prod * (emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) y :
        Matrix (Wire L q (Ks + Kw) → Bool) (Dat L q → Bool) ℂ) =
        ∑ z : Site L × Fin Ks → Bool,
          (if ∀ s, (∀ i ∈ l, pos i ≠ s) → z s = y s then
            (l.map fun i => (u i : Matrix Bool Bool ℂ) (z (pos i)) (y (pos i))).prod else 0) •
          (emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) z := by
    intro l
    induction l with
    | nil =>
      intro _ y
      rw [List.map_nil, List.prod_nil, Matrix.one_mul, Finset.sum_eq_single y]
      · simp
      · intro z _ hz
        rw [if_neg, zero_smul]
        intro h
        exact hz (funext fun s => h s (by simp))
      · simp
    | cons a l ih =>
      intro hnd y
      have hal : a ∉ l := (List.nodup_cons.1 hnd).1
      have hnd' := (List.nodup_cons.1 hnd).2
      -- apply gate `a` last in the matrix product, i.e. first factor; commute it to act on `y`
      have comm : ∀ i ∈ l, Commute
          (Gate.one (sigWire (q := q) (Kw := Kw) (pos a)) (u a)).matrix
          (Gate.one (sigWire (q := q) (Kw := Kw) (pos i)) (u i)).matrix := by
        intro i hi
        refine gate_commute _ _ trivial trivial ?_
        simp only [Gate.support, Finset.disjoint_singleton]
        intro e
        have : pos a = pos i := by
          obtain ⟨e1, e2⟩ := Prod.mk.inj (Sum.inr.inj e)
          exact Prod.ext e1 (Fin.castAdd_injective _ _ e2)
        exact hal (hpos this ▸ hi)
      have hc : Commute (Gate.one (sigWire (q := q) (Kw := Kw) (pos a)) (u a)).matrix
          (l.map fun i => (Gate.one (sigWire (q := q) (Kw := Kw) (pos i)) (u i)).matrix).prod := by
        refine Commute.list_prod_right _ _ fun m hm => ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
        exact comm i hi
      rw [List.map_cons, List.prod_cons, hc.eq, Matrix.mul_assoc, one_emb, Matrix.mul_sum]
      simp only [Matrix.mul_smul, ih hnd', Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      have hpa : ∀ i ∈ l, pos i ≠ pos a := fun i hi e => hal (hpos e ▸ hi)
      rw [Finset.sum_eq_single (z (pos a))]
      · have e1 : (l.map fun i => (u i : Matrix Bool Bool ℂ) (z (pos i))
            (Function.update y (pos a) (z (pos a)) (pos i))) =
            l.map fun i => (u i : Matrix Bool Bool ℂ) (z (pos i)) (y (pos i)) :=
          List.map_congr_left fun i hi => by rw [Function.update_of_ne (hpa i hi)]
        rw [e1, List.map_cons, List.prod_cons]
        have hiff : (∀ s, (∀ i ∈ l, pos i ≠ s) → z s = Function.update y (pos a) (z (pos a)) s) ↔
            (∀ s, (∀ i ∈ a :: l, pos i ≠ s) → z s = y s) := by
          constructor
          · intro h s hs
            have h1 := h s fun i hi => hs i (List.mem_cons_of_mem _ hi)
            rwa [Function.update_of_ne (hs a List.mem_cons_self).symm] at h1
          · intro h s hs
            by_cases e : s = pos a
            · rw [e, Function.update_self]
            · rw [Function.update_of_ne e]
              refine h s fun i hi => ?_
              rcases List.mem_cons.1 hi with rfl | hi
              · exact Ne.symm e
              · exact hs i hi
        simp only [hiff, mul_ite, mul_zero]
      · intro c _ hcne
        rw [if_neg, mul_zero]
        intro h
        have := h (pos a) hpa
        rw [Function.update_self] at this
        exact hcne this.symm
      · simp
  rw [main l hl y]
  set ext : ({i // i ∈ l} → Bool) → (Site L × Fin Ks → Bool) :=
    fun b s => if h : ∃ i : {i // i ∈ l}, pos i.1 = s then b h.choose else y s with hext
  have ext_pos : ∀ (b : {i // i ∈ l} → Bool) (i : {i // i ∈ l}), ext b (pos i.1) = b i := by
    intro b i
    have h : ∃ j : {i // i ∈ l}, pos j.1 = pos i.1 := ⟨i, rfl⟩
    simp only [hext, dif_pos h]
    congr 1
    exact Subtype.ext (hpos h.choose_spec)
  have inj : Function.Injective ext := fun b b' h => funext fun i => by
    rw [← ext_pos b i, ← ext_pos b' i, h]
  symm
  refine Fintype.sum_of_injective ext inj _ _ (fun z hz => ?_) (fun b => ?_)
  · rw [if_neg, zero_smul]
    intro h
    refine hz ⟨fun i => z (pos i.1), funext fun s => ?_⟩
    by_cases e : ∃ i : {i // i ∈ l}, pos i.1 = s
    · simp only [hext, dif_pos e]
      rw [e.choose_spec]
    · simp only [hext, dif_neg e]
      exact (h s fun i hi he => e ⟨⟨i, hi⟩, he⟩).symm
  · have hc : ∀ s, (∀ i ∈ l, pos i ≠ s) → ext b s = y s := by
      intro s hs
      have e : ¬ ∃ i : {i // i ∈ l}, pos i.1 = s := fun ⟨i, hi⟩ => hs i.1 i.2 hi
      simp only [hext, dif_neg e]
    rw [if_pos hc]
    congr 1
    have : (∏ i : {i // i ∈ l}, (u i.1 : Matrix Bool Bool ℂ) (b i) (y (pos i.1))) =
        ∏ i : {i // i ∈ l}, (fun j => (u j : Matrix Bool Bool ℂ) (ext b (pos j)) (y (pos j))) i.1 :=
      Finset.prod_congr rfl fun i _ => by simp only [ext_pos]
    rw [this, ← List.prod_toFinset _ hl]
    exact Finset.prod_subtype l.toFinset (fun i => List.mem_toFinset)
      (fun j => (u j : Matrix Bool Bool ℂ) (ext b (pos j)) (y (pos j))) |>.symm ▸ rfl

lemma gates_span {ι : Type} [DecidableEq ι] (pos : ι → Site L × Fin Ks)
    (hpos : Function.Injective pos) (u : ι → Matrix.unitaryGroup Bool ℂ) (l : List ι)
    (hl : l.Nodup) (y : Site L × Fin Ks → Bool) :
    ∃ c' : (Site L × Fin Ks → Bool) → ℂ,
      ((l.map fun i => (Gate.one (sigWire (q := q) (Kw := Kw) (pos i)) (u i)).matrix).prod *
        (emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) y :
        Matrix (Wire L q (Ks + Kw) → Bool) (Dat L q → Bool) ℂ) =
        ∑ z, c' z • (emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) z := by
  rw [gates_emb pos hpos u l hl]
  exact sum_form _ _

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Extend a signal assignment of the used bits by zero. -/
noncomputable def extz (pos : ι → Site L × Fin Ks) (b : ι → Bool) : Site L × Fin Ks → Bool :=
  Function.extend pos b fun _ => false

noncomputable def prepLayer (pos : ι → Site L × Fin Ks) (hpos : Function.Injective pos)
    (u : ι → Matrix.unitaryGroup Bool ℂ) : Layer (Wire L q (Ks + Kw)) where
  gates := Finset.univ.toList.map fun i => Gate.one (sigWire (pos i)) (u i)
  disjoint := by
    rw [List.pairwise_map]
    refine (Finset.nodup_toList _).imp fun {a b} h => ?_
    simp only [Gate.support, Finset.disjoint_singleton]
    intro e
    refine h (hpos ?_)
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Sum.inr.inj e)
    exact Prod.ext e1 (Fin.castAdd_injective _ _ e2)

/-- The preparation layer on `|0⟩`. -/
lemma prep_emb (pos : ι → Site L × Fin Ks) (hpos : Function.Injective pos)
    (u : ι → Matrix.unitaryGroup Bool ℂ) :
    ((prepLayer (q := q) (Kw := Kw) pos hpos u).matrix * (emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) (fun _ => false) :
      Matrix (Wire L q (Ks + Kw) → Bool) (Dat L q → Bool) ℂ) =
      ∑ b : ι → Bool, (∏ i, (u i : Matrix Bool Bool ℂ) (b i) false) • (emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) (extz pos b) := by
  have h := gates_emb (q := q) (Kw := Kw) pos hpos u Finset.univ.toList (Finset.nodup_toList _)
    (fun _ => false)
  have e : (prepLayer (q := q) (Kw := Kw) pos hpos u).matrix =
      (Finset.univ.toList.map fun i =>
        (Gate.one (sigWire (q := q) (Kw := Kw) (pos i)) (u i)).matrix).prod := by
    show (List.map Gate.matrix (List.map _ _)).prod = _
    rw [List.map_map]
    rfl
  rw [e, h]
  let σ : {i // i ∈ (Finset.univ : Finset ι).toList} ≃ ι :=
    Equiv.subtypeUnivEquiv fun i => Finset.mem_toList.2 (Finset.mem_univ i)
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl Bool)) _ _ fun b => ?_
  have hb : ∀ j, (Equiv.arrowCongr σ (Equiv.refl Bool)) b (σ j) = b j := fun j => by
    simp [Equiv.arrowCongr]
  congr 1
  · refine Fintype.prod_equiv σ _ _ fun j => ?_
    rw [hb]
    rfl
  · congr 1
    funext s
    unfold extz
    by_cases hs : ∃ j : {i // i ∈ (Finset.univ : Finset ι).toList}, pos j.1 = s
    · rw [dif_pos hs]
      conv_rhs => rw [← hs.choose_spec]
      rw [hpos.extend_apply]
      exact (hb _).symm
    · rw [dif_neg hs, Function.extend_apply']
      rintro ⟨i, hi⟩
      exact hs ⟨σ.symm i, hi⟩

/-- `PREPARE† · SEL · PREPARE` cuts out the weighted average of the branches of `SEL`. -/
lemma sandwich_block (pos : ι → Site L × Fin Ks) (hpos : Function.Injective pos)
    (u : ι → Matrix.unitaryGroup Bool ℂ)
    (S : Matrix (Wire L q (Ks + Kw) → Bool) (Wire L q (Ks + Kw) → Bool) ℂ)
    (V : (Site L × Fin Ks → Bool) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ)
    (hS : ∀ y, (S * (emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) y : Matrix (Wire L q (Ks + Kw) → Bool) (Dat L q → Bool) ℂ) = ((emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) y * V y : Matrix (Wire L q (Ks + Kw) → Bool) (Dat L q → Bool) ℂ)) :
    ((((emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) (fun _ => false))ᴴ *
        ((prepLayer pos hpos u).matrixᴴ * S * (prepLayer pos hpos u).matrix) :
          Matrix (Dat L q → Bool) (Wire L q (Ks + Kw) → Bool) ℂ) *
        (emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) (fun _ => false) : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) =
      ∑ b : ι → Bool, (∏ i, star ((u i : Matrix Bool Bool ℂ) (b i) false) *
        (u i : Matrix Bool Bool ℂ) (b i) false) • V (extz pos b) := by
  set P := (prepLayer (q := q) (Kw := Kw) pos hpos u).matrix with hP
  set E := (emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) (fun _ => false) with hE
  have e1 : ((Eᴴ * (Pᴴ * S * P) : Matrix (Dat L q → Bool) (Wire L q (Ks + Kw) → Bool) ℂ) * E :
        Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) =
      ((P * E : Matrix (Wire L q (Ks + Kw) → Bool) (Dat L q → Bool) ℂ)ᴴ * (S * (P * E : Matrix (Wire L q (Ks + Kw) → Bool) (Dat L q → Bool) ℂ) : Matrix (Wire L q (Ks + Kw) → Bool) (Dat L q → Bool) ℂ) :
        Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have ext_inj : Function.Injective (extz (L := L) (Ks := Ks) pos) := by
    intro b b' h
    funext i
    have := congrFun h (pos i)
    unfold extz at this
    rwa [hpos.extend_apply, hpos.extend_apply] at this
  rw [e1, hP, hE, prep_emb pos hpos u, Matrix.conjTranspose_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_sum]
  rw [Finset.sum_eq_single b]
  · rw [Matrix.mul_smul, hS, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← Matrix.mul_assoc, emb_orth, if_pos rfl, Matrix.one_mul,
      Finset.prod_mul_distrib, star_prod]
  · intro b' _ hb'
    rw [Matrix.mul_smul, hS, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← Matrix.mul_assoc, emb_orth, if_neg (fun h => hb' (ext_inj h).symm),
      Matrix.zero_mul, smul_zero]
  · simp

end Layer

/-! ### The signal bits and the amplitude identity -/

section Amp

variable {n : Type} [Fintype n] [DecidableEq n] (d : LCUData n)

/-- Fields of one slot: `X`, the `a` address bits, the `m` offset bits, the `m+3` phase qubits. -/
abbrev Field (a m : ℕ) : Type := Unit ⊕ Fin a ⊕ Fin m ⊕ Fin (m + 3)

abbrev Bit (a : ℕ) : Type := Fin d.N × Field a d.m

def jdec (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

variable {a : ℕ} (e : (Fin a → Bool) ≃ Fin d.A)

/-- The label encoded by the signal bits. -/
def label (b : Bit d a → Bool) : d.Label := fun u =>
  (b (u, .inl ()), e (fun k => b (u, .inr (.inl k))),
    jdec d.m (fun β => b (u, .inr (.inr (.inl β)))))

/-- The scalar carried by phase qubit `k` of an active insertion slot. -/
noncomputable def pc (z : d.Label) (u : Fin d.N) (k : Fin (d.m + 3)) : ℂ :=
  if k.val = 0 then (d.fJ (z u).2.2 : ℂ)
  else if k.val = 1 then (d.gam (d.btil z u) : ℂ)
  else if k.val = 2 then d.χ (z u).2.1
  else if ((z u).2.2 : ℕ).testBit (k.val - 3) then d.zfac (z u).2.1 (k.val - 3) else 1

/-- The branch phase of phase qubit `k` in state `t`. -/
noncomputable def ph (z : d.Label) (u : Fin d.N) (k : Fin (d.m + 3)) (t : Bool) : ℂ :=
  if d.IsActive z u ∧ (z u).1 = true then Dph (pc d z u k) t t else 1

/-- The total scalar phase of SELECT on the signal basis state `b`. -/
noncomputable def selPhase (b : Bit d a → Bool) : ℂ :=
  ∏ u, ∏ k : Fin (d.m + 3), ph d (label d e b) u k (b (u, .inr (.inr (.inr k))))

/-- The branch operator SELECT has to implement. -/
noncomputable def selOp (b : Bit d a → Bool) : Matrix n n ℂ :=
  selPhase d e b • d.Wz (label d e b)

noncomputable def tJ (β : ℕ) : ℝ := (1 / 2 : ℝ) ^ (2 ^ β)

noncomputable def bias : Field a d.m → ℝ
  | .inl _ => d.a
  | .inr (.inl _) => 1 / 2
  | .inr (.inr (.inl β)) => tJ β / (1 + tJ β)
  | .inr (.inr (.inr _)) => 1 / 2

lemma a_mem (hr : 1 ≤ d.r) : 0 ≤ d.a ∧ d.a ≤ 1 := by
  unfold LCUData.a
  have h1 : (2 : ℝ) ^ (-(1 / (d.r : ℝ))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (neg_nonpos.2 (div_nonneg zero_le_one (Nat.cast_nonneg _)))
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(1 / (d.r : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
  exact ⟨by linarith, by linarith⟩

lemma tJ_pos (β : ℕ) : 0 < tJ β := by unfold tJ; positivity

lemma bias_mem (hr : 1 ≤ d.r) (f : Field a d.m) : 0 ≤ bias d f ∧ bias d f ≤ 1 := by
  rcases f with _ | _ | β | _
  · exact a_mem d hr
  · exact ⟨by norm_num [bias], by norm_num [bias]⟩
  · have := tJ_pos β.val
    refine ⟨div_nonneg this.le (by linarith), ?_⟩
    show tJ β / (1 + tJ β) ≤ 1
    rw [div_le_one (by linarith)]; linarith
  · exact ⟨by norm_num [bias], by norm_num [bias]⟩

/-- Probability of signal bit `i` being `t`. -/
noncomputable def wt (i : Bit d a) (t : Bool) : ℝ := if t then bias d i.2 else 1 - bias d i.2

lemma jdec_val (m : ℕ) (b : Fin m → Bool) :
    (jdec m b : ℕ) = ∑ β : Fin m, (if b β then 1 else 0) * 2 ^ (β : ℕ) := by
  unfold jdec
  rw [Equiv.trans_apply, finFunctionFinEquiv_apply]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Function.comp_apply, id]
  cases b β <;> rfl

lemma prod_tJ (m : ℕ) (b : Fin m → Bool) :
    (∏ β : Fin m, (if b β then tJ β else 1)) = (1 / 2 : ℝ) ^ (jdec m b : ℕ) := by
  rw [jdec_val, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun β _ => ?_
  cases b β <;> simp [tJ]

lemma Z0_prod : d.Z0 = ∏ β : Fin d.m, (1 + tJ β) := by
  have h1 : d.Z0 = ∑ b : Fin d.m → Bool, (1 / 2 : ℝ) ^ (jdec d.m b : ℕ) :=
    (Equiv.sum_comp (jdec d.m) (fun J : Fin (2 ^ d.m) => (1 / 2 : ℝ) ^ (J : ℕ))).symm
  have h2 : ∀ β : Fin d.m, (1 + tJ β) = ∑ t : Bool, if t then tJ β else 1 := fun β => by
    rw [Fintype.sum_bool, add_comm]; rfl
  rw [h1]
  simp only [h2, ← prod_tJ]
  exact (Fintype.prod_sum fun (β : Fin d.m) (t : Bool) => if t then tJ β else (1 : ℝ)).symm

lemma J_weight (b : Fin d.m → Bool) :
    (∏ β : Fin d.m, if b β then tJ β / (1 + tJ β) else 1 - tJ β / (1 + tJ β)) =
      (1 / 2 : ℝ) ^ (jdec d.m b : ℕ) / d.Z0 := by
  have : ∀ β : Fin d.m, (if b β then tJ β / (1 + tJ β) else 1 - tJ β / (1 + tJ β)) =
      (if b β then tJ β else 1) / (1 + tJ β) := fun β => by
    have h := tJ_pos β.val
    split_ifs
    · rfl
    · field_simp
      ring
  simp only [this]
  rw [Finset.prod_div_distrib, prod_tJ, Z0_prod]

/-- Signal bit strings = labels and phase strings. -/
def split (a : ℕ) : (Bit d a → Bool) ≃
    (Fin d.N → (Bool × (Fin a → Bool) × (Fin d.m → Bool))) × (Fin d.N → Fin (d.m + 3) → Bool) :=
  (Equiv.curry _ _ _).trans <|
    (Equiv.arrowCongr (Equiv.refl _)
      (show (Field a d.m → Bool) ≃
          (Bool × (Fin a → Bool) × (Fin d.m → Bool)) × (Fin (d.m + 3) → Bool) from
        { toFun := fun f => ((f (.inl ()), fun k => f (.inr (.inl k)),
              fun β => f (.inr (.inr (.inl β)))), fun k => f (.inr (.inr (.inr k))))
          invFun := fun p => Sum.elim (fun _ => p.1.1)
            (Sum.elim p.1.2.1 (Sum.elim p.1.2.2 p.2))
          left_inv := fun f => by
            funext x
            rcases x with _ | _ | _ | _ <;> rfl
          right_inv := fun _ => rfl })).trans (Equiv.arrowProdEquivProdArrow _ _ _)

def slotEquiv : (Bool × (Fin a → Bool) × (Fin d.m → Bool)) ≃ Bool × Fin d.A × Fin d.B0 :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr e (jdec d.m))

lemma label_split (z : Fin d.N → (Bool × (Fin a → Bool) × (Fin d.m → Bool)))
    (s : Fin d.N → Fin (d.m + 3) → Bool) :
    label d e ((split d a).symm (z, s)) = fun u => slotEquiv d e (z u) := rfl

lemma Dph_avg (c : ℂ) (hc : ‖c‖ ≤ 1) : ∑ t : Bool, (1 / 2 : ℂ) * Dph c t t = c := by
  have h := (OptLocalHamSim.eq_12 c hc).2
  have hs : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
    have := hs_sq
    unfold OptLocalHamSim.Dev.T5.hs at this
    rwa [one_div]
  have hr : star ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have off : ∀ x y : Bool, x ≠ y → Dph c x y = 0 := fun x y hxy => by
    unfold Dph; exact Matrix.diagonal_apply_ne _ hxy
  conv_rhs => rw [← h]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_bool, plusVec, Pi.star_apply, hr,
    off true false (by decide), off false true (by decide), zero_mul, add_zero, zero_add]
  linear_combination (-(Dph c true true + Dph c false false)) * hs

lemma pc_norm (z : d.Label) (u : Fin d.N) (k : Fin (d.m + 3))
    (hχ : ∀ l, ‖d.χ l‖ ≤ 1) (hz : ∀ l, ∀ β < d.m, ‖d.zfac l β‖ ≤ 1) : ‖pc d z u k‖ ≤ 1 := by
  unfold pc
  split_ifs with h0 h1 h2 h3
  · rw [Complex.norm_real, Real.norm_eq_abs]
    unfold LCUData.fJ
    have : (d.p.factorial : ℝ) ≤ ((d.p + (z u).2.2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right _ _)
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
    exact this
  · rw [Complex.norm_real, Real.norm_eq_abs]
    unfold LCUData.gam
    split_ifs with h
    · have : (1 : ℝ) ≤ (d.btil z u : ℝ) := by exact_mod_cast h.1
      rw [abs_of_nonneg (by positivity), div_le_one (by linarith)]
      exact this
    · simp
  · exact hχ _
  · exact hz _ _ (by have := k.isLt; omega)
  · simp

/-- The phase-qubit product of one slot averages to `ζ_u`. -/
lemma prod_pc (z : d.Label) (u : Fin d.N) (h : d.IsActive z u ∧ (z u).1 = true) :
    ∏ k, pc d z u k = d.ζ z u := by
  unfold LCUData.ζ
  rw [if_pos h, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [pc, Fin.val_zero, Fin.val_succ, if_true]
  simp [mul_assoc]

lemma avg_slot (z : d.Label) (u : Fin d.N)
    (hχ : ∀ l, ‖d.χ l‖ ≤ 1) (hz : ∀ l, ∀ β < d.m, ‖d.zfac l β‖ ≤ 1) :
    ∑ s : Fin (d.m + 3) → Bool, ∏ k, (1 / 2 : ℂ) * ph d z u k (s k) = d.ζ z u := by
  rw [← Fintype.prod_sum (fun (k : Fin (d.m + 3)) (t : Bool) => (1 / 2 : ℂ) * ph d z u k t)]
  by_cases h : d.IsActive z u ∧ (z u).1 = true
  · rw [← prod_pc d z u h]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [ph, if_pos h]
    exact Dph_avg _ (pc_norm d z u k hχ hz)
  · unfold LCUData.ζ
    rw [if_neg h]
    refine Finset.prod_eq_one fun k _ => ?_
    simp only [ph, if_neg h, Fintype.sum_bool]
    norm_num

/-- The amplitude identity (eq. (84)). -/
theorem amp (e : (Fin a → Bool) ≃ Fin d.A)
    (hχ : ∀ l, ‖d.χ l‖ ≤ 1) (hz : ∀ l, ∀ β < d.m, ‖d.zfac l β‖ ≤ 1) :
    ∑ b : Bit d a → Bool, ((∏ i, wt d i (b i) : ℝ) : ℂ) • selOp d e b = (1 / 2 : ℂ) • d.AhatQ := by
  -- the weight of a label and phase string
  have hA : d.A = 2 ^ a := by
    have := Fintype.card_congr e
    simpa using this.symm
  have weight : ∀ (z : Fin d.N → (Bool × (Fin a → Bool) × (Fin d.m → Bool)))
      (s : Fin d.N → Fin (d.m + 3) → Bool),
      (∏ i, wt d i ((split d a).symm (z, s) i)) =
        d.prob (fun u => slotEquiv d e (z u)) * ∏ _u : Fin d.N, ∏ _k : Fin (d.m + 3), (1 / 2 : ℝ) := by
    intro z s
    unfold LCUData.prob
    rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type]
    have h1 : (∏ x : Unit, wt d (a := a) (u, .inl x) ((split d a).symm (z, s) (u, .inl x))) =
        (if (z u).1 then d.a else 1 - d.a) := by
      rw [Fintype.prod_unique]; rfl
    have h2 : (∏ k : Fin a, wt d (a := a) (u, .inr (.inl k))
        ((split d a).symm (z, s) (u, .inr (.inl k)))) = 1 / (d.A : ℝ) := by
      have : ∀ k : Fin a, wt d (a := a) (u, .inr (.inl k))
          ((split d a).symm (z, s) (u, .inr (.inl k))) = 1 / 2 := fun k => by
        unfold wt bias
        split_ifs <;> norm_num
      simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hA, div_pow, one_pow]
      norm_num
    have h3 : (∏ β : Fin d.m, wt d (a := a) (u, .inr (.inr (.inl β)))
        ((split d a).symm (z, s) (u, .inr (.inr (.inl β))))) =
        (1 / 2 : ℝ) ^ (jdec d.m (z u).2.2 : ℕ) / d.Z0 := by
      rw [← J_weight]
      rfl
    have h4 : (∏ k : Fin (d.m + 3), wt d (a := a) (u, .inr (.inr (.inr k)))
        ((split d a).symm (z, s) (u, .inr (.inr (.inr k))))) = ∏ _k : Fin (d.m + 3), (1 / 2 : ℝ) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      unfold wt bias
      split_ifs <;> norm_num
    rw [h1, h2, h3, h4]
    have k1 : (slotEquiv d e (z u)).1 = (z u).1 := rfl
    have k2 : (slotEquiv d e (z u)).2.2 = jdec d.m (z u).2.2 := rfl
    rw [k1, k2]
    ring
  rw [← Equiv.sum_comp (split d a).symm, Fintype.sum_prod_type]
  have term : ∀ (z : Fin d.N → (Bool × (Fin a → Bool) × (Fin d.m → Bool))),
      ∑ s, ((∏ i, wt d i ((split d a).symm (z, s) i) : ℝ) : ℂ) • selOp d e ((split d a).symm (z, s)) =
        ((d.prob (fun u => slotEquiv d e (z u)) : ℂ) *
          ∏ u, d.ζ (fun u => slotEquiv d e (z u)) u) • d.Wz (fun u => slotEquiv d e (z u)) := by
    intro z
    set Z : d.Label := fun u => slotEquiv d e (z u) with hZ
    have : ∀ s : Fin d.N → Fin (d.m + 3) → Bool,
        ((∏ i, wt d i ((split d a).symm (z, s) i) : ℝ) : ℂ) • selOp d e ((split d a).symm (z, s)) =
          ((d.prob Z : ℂ) * ∏ u, ∏ k, (1 / 2 : ℂ) * ph d Z u k (s u k)) • d.Wz Z := by
      intro s
      rw [weight, selOp, smul_smul]
      have hl : label d e ((split d a).symm (z, s)) = Z := label_split d e z s
      have hp : selPhase d e ((split d a).symm (z, s)) = ∏ u, ∏ k, ph d Z u k (s u k) := by
        unfold selPhase
        rw [hl]
        rfl
      rw [hl, hp]
      congr 1
      simp only [Finset.prod_mul_distrib]
      push_cast
      ring
    simp only [this]
    rw [← Finset.sum_smul, ← Finset.mul_sum]
    congr 2
    rw [← Fintype.prod_sum (fun (u : Fin d.N) (t : Fin (d.m + 3) → Bool) =>
      ∏ k, (1 / 2 : ℂ) * ph d Z u k (t k))]
    exact Finset.prod_congr rfl fun u _ => avg_slot d Z u hχ hz
  simp only [term]
  unfold LCUData.AhatQ
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) (slotEquiv d e)) _ _ fun z => ?_
  rw [smul_smul]
  have : (Equiv.arrowCongr (Equiv.refl (Fin d.N)) (slotEquiv d e)) z =
      fun u => slotEquiv d e (z u) := rfl
  rw [this]
  congr 1
  push_cast
  ring

end Amp

/-! ### The reduction to SELECT -/

/-- The remaining circuit statement: a nearest-neighbour SELECT with the published resource bounds,
acting on signal basis state `y` (work zero) by a data operator `V y`, equal to `selOp` on the
encoded bit strings.  The SELECT may choose where the bits sit (`pos`) and how the address bits
number the table (`e`). -/
def SelectStatement : Prop :=
  ∀ (D q : ℕ) (_ : 1 ≤ D) (_ : 1 ≤ q) (R : ℝ) (p : ℕ) (_ : Even p)
    (_ : 2 ≤ p) (c B ρ : ℕ) (Ctab cm cp Cpar : ℝ) (_ : 0 < cm) (_ : cm ≤ cp),
    ∃ M₀ C : ℝ, 0 < C ∧ ∃ Ks Kw : ℕ,
      ∀ M : ℝ, M₀ ≤ M → ∀ (L : Fin D → ℕ), (∀ j, cm * M ≤ (L j : ℝ) ∧ (L j : ℝ) ≤ cp * M) →
      ∀ h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ, IsLocalHam R 1 h →
      ∀ col : Summand h → Fin c, IsProperColoring col →
      ∀ a : ℕ, ((2 ^ a : ℕ) : ℝ) ≤ Ctab * ((∏ j, L j : ℕ) : ℝ) →
      ∀ (x : Fin (2 ^ a) → Site L) (σ : Fin (2 ^ a) → Dat L q → Fin 4)
        (cc : Fin (2 ^ a) → ℂ) (ω : Fin (2 ^ a) → ℝ),
        (∀ y : Site L, (Finset.univ.filter fun l => x l = y).card ≤ B) →
        (∀ l (dq : Dat L q), σ l dq ≠ 0 → l1dist (x l) dq.1 ≤ ρ) →
      ∀ (s cs ωs : ℝ), 0 < s → s ≤ 1 → 1 ≤ cs → 1 ≤ ωs →
      ∀ r Q : ℕ, 1 ≤ r → p + 1 ≤ Q → (r : ℝ) * Real.log M ≤ Cpar * M →
        (Q : ℝ) * Real.log M ≤ Cpar * M →
      ∀ d : LCUData (Dat L q → Bool),
        d = ⟨2 ^ a, cc, ω, fun l => pauliString (σ l), suzuki (colorHam col) p s, p, r, Q, s, cs, ωs⟩ →
        (∀ l, ‖d.χ l‖ ≤ 1) → (∀ l, ∀ β < d.m, ‖d.zfac l β‖ ≤ 1) →
        ∃ U : ConstDepthUnitary.Circuit (Wire L q (Ks + Kw)), IsNN U ∧
          (U.depth : ℝ) ≤ C * M ∧
          (U.size : ℝ) ≤ C * ((∏ j, L j : ℕ) : ℝ) * M ∧
          ∃ (e : (Fin a → Bool) ≃ Fin d.A) (pos : Bit d a → Site L × Fin Ks),
            Function.Injective pos ∧
            ∃ V : (Site L × Fin Ks → Bool) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ,
              (∀ y, (U.matrix * (emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) y : Matrix (Wire L q (Ks + Kw) → Bool) (Dat L q → Bool) ℂ) =
                ((emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) y * V y : Matrix (Wire L q (Ks + Kw) → Bool) (Dat L q → Bool) ℂ)) ∧
              (∀ b, V (extz pos b) = selOp d e b)

lemma iota_eq_emb {D q Ks Kw : ℕ} {L : Fin D → ℕ} :
    iota0 (L := L) (q := q) (K := Ks + Kw) = (emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) (fun _ => false) := by
  ext w d
  rw [iota_apply]
  unfold emb
  rw [Matrix.of_apply]
  have : zext (K := Ks + Kw) d = basis (L := L) (Kw := Kw) (fun _ : Site L × Fin Ks => false) d := by
    funext x
    rcases x with x | ⟨x, k⟩
    · rfl
    · induction k using Fin.addCases <;> simp [zext, basis]
  rw [this]

/-- The published statement follows from SELECT. -/
theorem lcu_of_select (H : SelectStatement) :
    ∀ (D q : ℕ) (_ : 1 ≤ D) (_ : 1 ≤ q) (R : ℝ) (p : ℕ) (_ : Even p)
    (_ : 2 ≤ p) (c B ρ : ℕ) (Ctab cm cp Cpar : ℝ) (_ : 0 < cm) (_ : cm ≤ cp),
    ∃ M₀ C : ℝ, 0 < C ∧ ∃ Ks Kw : ℕ,
      ∀ M : ℝ, M₀ ≤ M → ∀ (L : Fin D → ℕ), (∀ j, cm * M ≤ (L j : ℝ) ∧ (L j : ℝ) ≤ cp * M) →
      ∀ h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ, IsLocalHam R 1 h →
      ∀ col : Summand h → Fin c, IsProperColoring col →
      ∀ a : ℕ, ((2 ^ a : ℕ) : ℝ) ≤ Ctab * ((∏ j, L j : ℕ) : ℝ) →
      ∀ (x : Fin (2 ^ a) → Site L) (σ : Fin (2 ^ a) → Dat L q → Fin 4)
        (cc : Fin (2 ^ a) → ℂ) (ω : Fin (2 ^ a) → ℝ),
        (∀ y : Site L, (Finset.univ.filter fun l => x l = y).card ≤ B) →
        (∀ l (dq : Dat L q), σ l dq ≠ 0 → l1dist (x l) dq.1 ≤ ρ) →
      ∀ (s cs ωs : ℝ), 0 < s → s ≤ 1 → 1 ≤ cs → 1 ≤ ωs →
      ∀ r Q : ℕ, 1 ≤ r → p + 1 ≤ Q → (r : ℝ) * Real.log M ≤ Cpar * M →
        (Q : ℝ) * Real.log M ≤ Cpar * M →
      ∀ d : LCUData (Dat L q → Bool),
        d = ⟨2 ^ a, cc, ω, fun l => pauliString (σ l), suzuki (colorHam col) p s, p, r, Q, s, cs, ωs⟩ →
        (∀ l, ‖d.χ l‖ ≤ 1) → (∀ l, ∀ β < d.m, ‖d.zfac l β‖ ≤ 1) →
        ∃ U : ConstDepthUnitary.Circuit (Wire L q (Ks + Kw)), IsNN U ∧
          (U.depth : ℝ) ≤ C * M ∧
          (U.size : ℝ) ≤ C * ((∏ j, L j : ℕ) : ℝ) * M ∧
          (∀ u v : Wire L q (Ks + Kw) → Bool,
            (∀ (site : Site L) (k : Fin Kw), v (Sum.inr (site, Fin.natAdd Ks k)) = false) →
            (∃ (site : Site L) (k : Fin Kw), u (Sum.inr (site, Fin.natAdd Ks k)) = true) →
            U.matrix u v = 0) ∧
          (iota0 (L := L) (q := q) (K := Ks + Kw))ᴴ * U.matrix *
              iota0 (L := L) (q := q) (K := Ks + Kw) = (1 / 2 : ℂ) • d.AhatQ := by
  classical
  intro D q hD hq R p hp hp2 c B ρ Ctab cm cp Cpar hcm hcmp
  obtain ⟨M₀, C, hC, Ks, Kw, H⟩ := H D q hD hq R p hp hp2 c B ρ Ctab cm cp Cpar hcm hcmp
  refine ⟨max M₀ 1, C + 2 * Ks + 2, by positivity, Ks, Kw, ?_⟩
  intro M hM L hL h hh col hcol a hA x σ cc ω hB hρ s cs ωs hs hs1 hcs hωs r Q hr hQ hrM hQM d hd
    hχ hz
  have hM0 : M₀ ≤ M := le_trans (le_max_left _ _) hM
  have hM1 : (1 : ℝ) ≤ M := le_trans (le_max_right _ _) hM
  obtain ⟨S, hnn, hdep, hsize, e, pos, hpos, V, hSV, hV⟩ :=
    H M hM0 L hL h hh col hcol a hA x σ cc ω hB hρ s cs ωs hs hs1 hcs hωs r Q hr hQ hrM hQM d hd
      hχ hz
  have hr' : 1 ≤ d.r := by rw [hd]; exact hr
  let u : Bit d a → Matrix.unitaryGroup Bool ℂ := fun i =>
    rot (bias d i.2) (bias_mem d hr' i.2).1 (bias_mem d hr' i.2).2
  let P : Layer (Wire L q (Ks + Kw)) := prepLayer pos hpos u
  let U : Circuit (Wire L q (Ks + Kw)) := [P] ++ S ++ adjC [P]
  have hPnn : IsNN ([P] : Circuit (Wire L q (Ks + Kw))) := by
    intro l hl g hg
    rw [List.mem_singleton.1 hl] at hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hg
    trivial
  have hUm : U.matrix = P.matrixᴴ * S.matrix * P.matrix := by
    show Circuit.matrix ([P] ++ S ++ adjC [P]) = _
    rw [circ_append, circ_append, adjC_matrix _ (nn_std _ hPnn)]
    simp only [Circuit.matrix, one_mul, Matrix.mul_assoc]
  have hcard : Fintype.card (Bit d a) ≤ Ks * ∏ j, L j := by
    have := Fintype.card_le_of_injective pos hpos
    simpa [Fintype.card_prod, mul_comm] using this
  have hPsize : Circuit.size ([P] : Circuit (Wire L q (Ks + Kw))) = Fintype.card (Bit d a) := by
    simp [Circuit.size, P, prepLayer]
  refine ⟨U, nn_append (nn_append hPnn hnn) (adj_nn _ hPnn), ?_, ?_, ?_, ?_⟩
  · have : Circuit.depth U = Circuit.depth S + 2 := by
      show Circuit.depth ([P] ++ S ++ adjC [P]) = _
      rw [depth_append, depth_append, adjC_depth]
      simp [Circuit.depth]
      omega
    rw [this]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) Ks]
  · have : Circuit.size U = Circuit.size S + 2 * Fintype.card (Bit d a) := by
      show Circuit.size ([P] ++ S ++ adjC [P]) = _
      rw [size_append, size_append, adjC_size, hPsize]
      omega
    rw [this]
    have hb : (Fintype.card (Bit d a) : ℝ) ≤ (Ks : ℝ) * ((∏ j, L j : ℕ) : ℝ) := by
      exact_mod_cast hcard
    have hv : (0 : ℝ) ≤ ((∏ j, L j : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at hb hv hsize ⊢
    have h1 : (Ks : ℝ) * (∏ j, (L j : ℝ)) ≤ (Ks : ℝ) * (∏ j, (L j : ℝ)) * M :=
      le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) hv) hM1
    have h2 : 0 ≤ (∏ j, (L j : ℝ)) * M := mul_nonneg hv (by linarith)
    nlinarith
  · -- work ancillas return to zero
    intro w v hv ⟨site, k, hk⟩
    let y : Site L × Fin Ks → Bool := fun s => v (sigWire s)
    let dd : Dat L q → Bool := fun x => v (Sum.inl x)
    have hvb : v = basis y dd := by
      funext z
      rcases z with z | ⟨z, j⟩
      · rfl
      · induction j using Fin.addCases with
        | left j => simp [basis, y, sigWire]
        | right j => simp [basis, hv z j]
    have hwb : ∀ y' d', w ≠ basis (Kw := Kw) y' d' := by
      intro y' d' hcontra
      rw [hcontra] at hk
      simp [basis] at hk
    have zero : ∀ (y' : Site L × Fin Ks → Bool) d', (emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) y' w d' = 0 := by
      intro y' d'
      unfold emb
      rw [Matrix.of_apply, if_neg (hwb y' d')]
    have col : ∀ M' : Matrix (Wire L q (Ks + Kw) → Bool) (Wire L q (Ks + Kw) → Bool) ℂ,
        M' w v = (M' * (emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) y : Matrix (Wire L q (Ks + Kw) → Bool) (Dat L q → Bool) ℂ) w dd := by
      intro M'
      rw [Matrix.mul_apply, Finset.sum_eq_single v]
      · unfold emb; rw [Matrix.of_apply, if_pos hvb, mul_one]
      · intro z _ hzv
        unfold emb
        rw [Matrix.of_apply, if_neg (fun hh => hzv (hh.trans hvb.symm)), mul_zero]
      · simp
    -- every operator of the sandwich preserves the zero-work subspace
    have hP1 : ∀ y' : Site L × Fin Ks → Bool, ∃ c' : (Site L × Fin Ks → Bool) → ℂ,
        (P.matrix * (emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) y' : Matrix (Wire L q (Ks + Kw) → Bool) (Dat L q → Bool) ℂ) = ∑ z, c' z • (emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) z := by
      intro y'
      have e1 : P.matrix = (Finset.univ.toList.map fun i =>
          (Gate.one (sigWire (q := q) (Kw := Kw) (pos i)) (u i)).matrix).prod := by
        show (List.map Gate.matrix (List.map _ _)).prod = _
        rw [List.map_map]
        rfl
      rw [e1]
      exact gates_span pos hpos u _ (Finset.nodup_toList _) y'
    -- the same for the adjoint, by orthogonality and unitarity
    have hP2 : ∀ y' : Site L × Fin Ks → Bool, ∃ c' : (Site L × Fin Ks → Bool) → ℂ,
        (P.matrixᴴ * (emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) y' : Matrix (Wire L q (Ks + Kw) → Bool) (Dat L q → Bool) ℂ) = ∑ z, c' z • (emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) z := by
      intro y'
      have hPadj : P.matrixᴴ = (adjL P).matrix :=
        (adjL_matrix P (fun g hg => nn_std _ hPnn P List.mem_cons_self g hg)).symm
      have e2 : (adjL P).matrix = ((Finset.univ.toList.reverse).map fun i =>
          (Gate.one (sigWire (q := q) (Kw := Kw) (pos i)) ((u i)⁻¹)).matrix).prod := by
        show (List.map Gate.matrix (List.map adjG (List.map _ _)).reverse).prod = _
        rw [List.map_map, ← List.map_reverse, List.map_map]
        rfl
      rw [hPadj, e2]
      exact gates_span pos hpos (fun i => (u i)⁻¹) _
        (List.nodup_reverse.2 (Finset.nodup_toList _)) y'
    have total : (U.matrix * (emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) y : Matrix (Wire L q (Ks + Kw) → Bool) (Dat L q → Bool) ℂ) w dd = 0 := by
      obtain ⟨c1, h1⟩ := hP1 y
      have e3 : (U.matrix * (emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) y : Matrix (Wire L q (Ks + Kw) → Bool) (Dat L q → Bool) ℂ) =
          ∑ z, c1 z • (P.matrixᴴ * ((emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) z * V z : Matrix (Wire L q (Ks + Kw) → Bool) (Dat L q → Bool) ℂ) : Matrix (Wire L q (Ks + Kw) → Bool) (Dat L q → Bool) ℂ) := by
        rw [hUm, Matrix.mul_assoc, h1, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Matrix.mul_smul, Matrix.mul_assoc, hSV]
      rw [e3, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun z _ => ?_
      obtain ⟨c2, h2⟩ := hP2 z
      have : (P.matrixᴴ * ((emb (L := L) (q := q) (Ks := Ks) (Kw := Kw)) z * V z : Matrix (Wire L q (Ks + Kw) → Bool) (Dat L q → Bool) ℂ) : Matrix (Wire L q (Ks + Kw) → Bool) (Dat L q → Bool) ℂ) w dd = 0 := by
        rw [← Matrix.mul_assoc, h2, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun d' _ => ?_
        rw [Matrix.sum_apply, Finset.sum_eq_zero, zero_mul]
        intro z' _
        rw [Matrix.smul_apply, zero, smul_zero]
      rw [Matrix.smul_apply, this, smul_zero]
    rw [col U.matrix, total]
  · rw [iota_eq_emb, hUm, sandwich_block pos hpos u S.matrix V hSV, ← amp d e hχ hz]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hV]
    congr 1
    push_cast
    refine Finset.prod_congr rfl fun i _ => ?_
    show star ((rot _ _ _ : Matrix Bool Bool ℂ) (b i) false) * _ = _
    rw [rot_weight]
    unfold wt
    push_cast
    rfl

end OptLocalHamSim.Dev.Lcu
end

section
/-! SELECT from the classical-control statement. -/

set_option linter.unusedSectionVars false

open scoped Matrix

namespace OptLocalHamSim.Dev.Sel

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T5 OptLocalHamSim.Dev.T16
  OptLocalHamSim.Dev.Lcu

lemma depth_flatMap {W : Type} [Fintype W] [DecidableEq W] (F : ℕ → Circuit W) (n : ℕ) :
    Circuit.depth ((List.range n).flatMap F) = ∑ t ∈ Finset.range n, Circuit.depth (F t) := by
  induction n with
  | zero => simp [Circuit.depth]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, depth_append, ih, Finset.sum_range_succ]
    simp

lemma size_flatMap {W : Type} [Fintype W] [DecidableEq W] (F : ℕ → Circuit W) (n : ℕ) :
    Circuit.size ((List.range n).flatMap F) = ∑ t ∈ Finset.range n, Circuit.size (F t) := by
  induction n with
  | zero => simp [Circuit.size]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, size_append, ih, Finset.sum_range_succ]
    simp

lemma allG_flatMap {W : Type} [Fintype W] [DecidableEq W] {P : Gate W → Prop}
    (F : ℕ → Circuit W) (n : ℕ) (h : ∀ t, AllG P (F t)) : AllG P ((List.range n).flatMap F) := by
  intro l hl g hg
  obtain ⟨t, _, ht⟩ := List.mem_flatMap.1 hl
  exact h t l ht g hg

lemma allG_of_nn {D q K : ℕ} {L : Fin D → ℕ} {R : ℕ} (hR : 1 ≤ R) {c : Circuit (Wire L q K)}
    (h : IsNN c) : AllG (IsLoc R) c := by
  intro l hl g hg
  have := nn_loc1 (h l hl g hg)
  cases g with
  | one _ _ => trivial
  | two _ _ _ _ => exact ⟨this.1, this.2.trans hR⟩
  | fanout _ _ _ _ => exact this.elim

lemma allG_loc_mono {D q K : ℕ} {L : Fin D → ℕ} {R R' : ℕ} (hR : R ≤ R')
    {c : Circuit (Wire L q K)} (h : AllG (IsLoc R) c) : AllG (IsLoc R') c := by
  refine allG_mono h fun g hg => ?_
  cases g with
  | one _ _ => trivial
  | two _ _ _ _ => exact ⟨hg.1, hg.2.trans hR⟩
  | fanout _ _ _ _ => exact hg.elim

lemma testBit_jdec (m : ℕ) (b : Fin m → Bool) (β : Fin m) :
    ((jdec m b : Fin (2 ^ m)) : ℕ).testBit β = b β := by
  have h : finFunctionFinEquiv.symm (jdec m b) β = finTwoEquiv.symm (b β) := by
    unfold jdec
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have h2 : ((jdec m b : Fin (2 ^ m)) : ℕ) / 2 ^ (β : ℕ) % 2 = (finTwoEquiv.symm (b β)).val := by
    rw [← h, finFunctionFinEquiv_symm_apply_val]
  rw [Nat.testBit_eq_decide_div_mod_eq, h2]
  cases b β <;> rfl

theorem select_of_control (H : ControlStatement) : SelectStatement := by
  intro D q hD hq R p hp hp2 c B ρ Ctab cm cp Cpar hcm hcmp
  classical
  set m := 5 ^ (p / 2 - 1) * (2 * c) with hm
  set R2 := max (max ρ ⌊R⌋₊) 1 with hR2
  obtain ⟨M₀, Cl, hCl, Ks, Kw, H⟩ :=
    H D q hD hq B m (2 * max ρ ⌊R⌋₊) Ctab cm cp Cpar hcm hcmp
  set K := Ks + Kw with hK
  set dE := K * (2 * ρ + 1) ^ D * (3 * nbh D q ρ) + m * (6 * nbh D q ⌊R⌋₊ + 9) with hdE
  set sE : ℝ := max Ctab 0 * (3 * nbh D q ρ : ℕ) + (m * (6 * nbh D q ⌊R⌋₊ + 9) : ℕ) with hsE
  set Tc : ℝ := 4 * |Cpar| * (m + 1) + |cp| with hTc
  have hsE0 : 0 ≤ sE := by
    have : 0 ≤ max Ctab 0 := le_max_right _ _
    rw [hsE]; positivity
  have hTc0 : 0 ≤ Tc := by rw [hTc]; positivity
  set C1 : ℝ := Cl + Tc * dE with hC1
  set C2 : ℝ := Cl + Tc * sE with hC2
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  have hC20 : 0 ≤ C2 := by
    have := mul_nonneg hTc0 hsE0
    rw [hC2]; linarith
  refine ⟨max M₀ 3, (kap D q K R2 : ℝ) * C1 + (4 ^ R2 : ℕ) * C2 + 1, by positivity, Ks, Kw, ?_⟩
  intro M hM L hL h hh col hcol a hA x σ cc ω hB hρ s cs ωs hs hs1 hcs hωs r Q hr hQ hrM hQM d hd
    hχ hz
  have hM0 : M₀ ≤ M := le_trans (le_max_left _ _) hM
  have hM3 : (3 : ℝ) ≤ M := le_trans (le_max_right _ _) hM
  have hMpos : (0 : ℝ) < M := by linarith
  have hlog : 1 ≤ Real.log M := by
    rw [Real.le_log_iff_exp_le hMpos]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hM3
  subst hd
  set d : LCUData (Dat L q → Bool) :=
    ⟨2 ^ a, cc, ω, fun l => pauliString (σ l), suzuki (colorHam col) p s, p, r, Q, s, cs, ωs⟩ with hd
  obtain ⟨e, pos, w0, flg, fctl, scr, Ph, Fin', Ld, hpos, hw0, hflg, hfs, hPh, hFin, hLd, hdep,
      hsize, spec⟩ :=
    H M hM0 L hL a hA d rfl hr hQ hrM hQM hχ hz x hB
  set j0 : Fin D := ⟨0, hD⟩ with hj0
  -- the data circuit
  let flg' : Fin (2 ^ a) → Fin K := fun l => Fin.natAdd Ks (flg l)
  let fctl' : ℕ → Fin K := fun k =>
    if hk : k < m then Fin.natAdd Ks (fctl ⟨k, hk⟩) else Fin.natAdd Ks scr
  have hfs' : ∀ k < m, fctl' k ≠ Fin.natAdd Ks scr := by
    intro k hk e'
    simp only [fctl', dif_pos hk] at e'
    exact hfs _ (Fin.natAdd_injective _ _ e')
  have hSB : (Finset.univ.image flg').card ≤ K := by
    exact (Finset.card_le_univ _).trans (by simp)
  obtain ⟨E, hE, hEd, hEs, pipe⟩ :=
    pipeline (q := q) (K := K) (h := h) (col := col) (x := x) (σ := σ) (R := R) hh hcol p s ρ K w0
      j0 hw0 hρ flg' (Finset.univ.image flg')
      (fun l => Finset.mem_image_of_mem _ (Finset.mem_univ l)) hSB
      (fun l l' h1 h2 => hflg l l' h1 (Fin.natAdd_injective _ _ h2)) m hm fctl' (Fin.natAdd Ks scr)
      hfs'
  -- signal settings
  let z0 : (Site L × Fin Ks → Bool) → Z L K := fun y w =>
    Fin.addCases (motive := fun _ => Bool) (fun j => y (w.1, j)) (fun _ => false) w.2
  let yof : Z L K → (Site L × Fin Ks → Bool) := fun z sk => z (sk.1, Fin.castAdd Kw sk.2)
  have hyz : ∀ y, yof (z0 y) = y := fun y => by
    funext sk; simp [yof, z0]
  let lab : (Site L × Fin Ks → Bool) → d.Label := fun y => label d e (y ∘ pos)
  have labspec : ∀ y u, (lab y u).1 = y (pos (u, .inl ())) ∧
      (lab y u).2.1 = e (fun i => y (pos (u, .inr (.inl i)))) ∧
      ∀ β : Fin d.m, ((lab y u).2.2 : ℕ).testBit β = y (pos (u, .inr (.inr (.inl β)))) := by
    intro y u
    refine ⟨rfl, rfl, fun β => ?_⟩
    show ((jdec d.m (fun β => y (pos (u, .inr (.inr (.inl β)))))) : ℕ).testBit β = _
    exact testBit_jdec _ _ _
  have run : ∀ y, ∃ S : ℕ → Z L K, _ := fun y =>
    spec y (z0 y) (fun s k => by simp [z0]) (fun s k => by simp [z0]) (lab y) (labspec y)
  choose Sy hS0 hPhm hLdm hFinm hflags using run
  let P : Z L K → Prop := fun z => ∃ y, z = z0 y
  let S : ℕ → Z L K → Z L K := fun t z => Sy (yof z) t
  let ins : Z L K → ℕ → Option (Fin (2 ^ a)) := fun z u =>
    if hu : u < d.N then
      if d.IsActive (lab (yof z)) ⟨u, hu⟩ ∧ (lab (yof z) ⟨u, hu⟩).1 = true then
        some (lab (yof z) ⟨u, hu⟩).2.1 else none
    else none
  let frm : Z L K → ℕ → Bool := fun z u =>
    if hu : u < d.N then
      decide (d.IsActive (lab (yof z)) ⟨u, hu⟩ ∧ (lab (yof z) ⟨u, hu⟩).1 = false)
    else false
  have hexcl : ∀ z u, ins z u ≠ none → frm z u = false := by
    intro z u hi
    simp only [ins, frm] at hi ⊢
    split_ifs at hi ⊢ with hu hc
    · rw [decide_eq_false_iff_not, hc.2]; simp
    all_goals exact absurd rfl hi
  have key := pipe d.N (m + 1) le_rfl ins frm hexcl P S Ld Fin'
    (by
      rintro _ ⟨y, rfl⟩
      show Sy (yof (z0 y)) 0 = z0 y
      rw [hyz, hS0])
    (by
      rintro t ht _ ⟨y, rfl⟩
      show (Circuit.matrix (Ld t) * emb q (Sy (yof (z0 y)) t) :
        Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) = emb q (Sy (yof (z0 y)) (t + 1))
      rw [hyz]
      ext u dq
      rw [mul_emb]
      exact hLdm y t ht u dq)
    (by
      rintro _ ⟨y, rfl⟩
      show (Circuit.matrix Fin' * emb q (Sy (yof (z0 y)) _) :
        Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) = emb q (z0 y)
      rw [hyz]
      ext u dq
      rw [mul_emb]
      exact hFinm y u dq)
    (by
      rintro t ht _ ⟨y, rfl⟩
      have F := hflags y t ht
      refine ⟨fun s => ?_, fun l => ?_, fun k hk s => ?_⟩
      · show Sy (yof (z0 y)) (t + 1) _ = false
        rw [hyz]; exact F.1 s
      · show Sy (yof (z0 y)) (t + 1) _ = _
        rw [Bool.eq_iff_iff]
        have F2 := F.2.1 l
        rw [hyz]
        refine F2.trans ?_
        unfold tabFlag
        rw [Option.any_eq_true]
        constructor
        · rintro ⟨v, hv, hact, hX, hl⟩
          refine ⟨v.val * (m + 1), cur_eq_some.2 ⟨Nat.mul_lt_mul_of_pos_right v.isLt
            (Nat.succ_pos m), hv⟩, ?_⟩
          have e1 : v.val * (m + 1) / (m + 1) = v.val := Nat.mul_div_cancel _ (Nat.succ_pos m)
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, e1]
          refine ⟨Nat.mul_mod_left _ _, ?_⟩
          simp only [ins, dif_pos v.isLt, hyz, Fin.eta]
          rw [if_pos ⟨hact, hX⟩, hl]
        · rintro ⟨n, hn, hpred⟩
          obtain ⟨hnlt, htn⟩ := cur_eq_some.1 hn
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hpred
          obtain ⟨hmod, hins⟩ := hpred
          have hv : n / (m + 1) < d.N := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          simp only [ins, dif_pos hv, hyz] at hins
          split_ifs at hins with hc
          refine ⟨⟨n / (m + 1), hv⟩, ?_, hc.1, hc.2, Option.some.inj hins⟩
          show t = 2 * (n / (m + 1) * (m + 1)) + _
          rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)]
          exact htn
      · show Sy (yof (z0 y)) (t + 1) (s, fctl' k) = _
        rw [Bool.eq_iff_iff, hyz]
        simp only [fctl', dif_pos hk]
        refine (F.2.2 s ⟨k, hk⟩).trans ?_
        unfold frmFlag
        rw [Option.any_eq_true]
        constructor
        · rintro ⟨v, hv, hact, hX⟩
          have hlt : v.val * (m + 1) + (k + 1) < d.N * (m + 1) := by
            calc v.val * (m + 1) + (k + 1) < v.val * (m + 1) + (m + 1) := by omega
              _ = (v.val + 1) * (m + 1) := by ring
              _ ≤ d.N * (m + 1) := Nat.mul_le_mul_right _ v.isLt
          refine ⟨v.val * (m + 1) + (k + 1), cur_eq_some.2 ⟨hlt, hv⟩, ?_⟩
          have e1 : (v.val * (m + 1) + (k + 1)) / (m + 1) = v.val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos m),
              Nat.div_eq_of_lt (by omega), Nat.zero_add]
          have e2 : (v.val * (m + 1) + (k + 1)) % (m + 1) = k + 1 := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          rw [Bool.and_eq_true, decide_eq_true_eq, e1, e2]
          refine ⟨rfl, ?_⟩
          simp only [frm, dif_pos v.isLt, hyz, Fin.eta]
          exact decide_eq_true ⟨hact, hX⟩
        · rintro ⟨n, hn, hpred⟩
          obtain ⟨hnlt, htn⟩ := cur_eq_some.1 hn
          rw [Bool.and_eq_true, decide_eq_true_eq] at hpred
          obtain ⟨hmod, hfr⟩ := hpred
          have hv : n / (m + 1) < d.N := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          simp only [frm, dif_pos hv, hyz] at hfr
          have hc := of_decide_eq_true hfr
          refine ⟨⟨n / (m + 1), hv⟩, ?_, hc.1, hc.2⟩
          show t = 2 * (n / (m + 1) * (m + 1) + (k + 1)) + _
          rw [← hmod, Nat.div_add_mod']
          exact htn)
  set T := 2 * (d.N * (m + 1)) + L j0 with hT
  set Pipe := ((List.range T).flatMap fun t => Ld t ++ E) ++ Fin' with hPipe
  -- the whole SELECT, compiled to nearest neighbours
  have hR1 : 1 ≤ R2 := le_max_right _ _
  have hloc : AllG (IsLoc R2) (Ph ++ Pipe) :=
    allG_append (allG_of_nn hR1 hPh) (allG_append (allG_flatMap _ _ fun t =>
      allG_append (allG_of_nn hR1 (hLd t)) (allG_loc_mono (le_max_left _ _) hE))
      (allG_of_nn hR1 hFin))
  obtain ⟨U, hU, hUd, hUs, hUm⟩ := compile (q := q) (K := K) hq R2 (Ph ++ Pipe) hloc
  -- resources
  have hN : (d.N : ℝ) ≤ 2 * |Cpar| * M := by
    have hN1 : d.N ≤ r + Q := by
      show r + Q / (p + 1) ≤ r + Q
      have := Nat.div_le_self Q (p + 1)
      omega
    have h1 : (r : ℝ) ≤ |Cpar| * M := by
      refine le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hlog) (hrM.trans ?_)
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hMpos.le
    have h2 : (Q : ℝ) ≤ |Cpar| * M := by
      refine le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hlog) (hQM.trans ?_)
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hMpos.le
    have h3 : (d.N : ℝ) ≤ (r : ℝ) + Q := by exact_mod_cast hN1
    linarith
  have hTM : (T : ℝ) ≤ Tc * M := by
    have h1 : (L j0 : ℝ) ≤ |cp| * M :=
      (hL j0).2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hMpos.le)
    have h2 : (d.N : ℝ) * (m + 1) ≤ 2 * |Cpar| * M * (m + 1) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    rw [hT, hTc]
    push_cast
    linarith
  set v : ℕ := ∏ j, L j with hv
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg _
  have hEsize : (Circuit.size E : ℝ) ≤ sE * v := by
    have h1 : (Circuit.size E : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) * (3 * nbh D q ρ : ℕ) +
        (m : ℝ) * ((v : ℝ) * (6 * nbh D q ⌊R⌋₊ + 9 : ℕ)) := by exact_mod_cast hEs
    have h2 : ((2 ^ a : ℕ) : ℝ) ≤ max Ctab 0 * v :=
      hA.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hv0)
    have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) (3 * nbh D q ρ))
    rw [hsE]
    push_cast at h1 h3 ⊢
    linarith
  have hdepthPipe : Circuit.depth (Ph ++ Pipe) =
      (Circuit.depth Ph + Circuit.depth Fin' + ∑ t ∈ Finset.range T, Circuit.depth (Ld t)) +
        T * Circuit.depth E := by
    rw [hPipe, depth_append, depth_append, depth_flatMap]
    simp only [depth_append]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  have hsizePipe : Circuit.size (Ph ++ Pipe) =
      (Circuit.size Ph + Circuit.size Fin' + ∑ t ∈ Finset.range T, Circuit.size (Ld t)) +
        T * Circuit.size E := by
    rw [hPipe, size_append, size_append, size_flatMap]
    simp only [size_append]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  have hD1 : (Circuit.depth (Ph ++ Pipe) : ℝ) ≤ C1 * M := by
    have h1 : (T : ℝ) * (Circuit.depth E : ℝ) ≤ Tc * M * (dE : ℝ) :=
      mul_le_mul hTM (by exact_mod_cast hEd) (Nat.cast_nonneg _) (by positivity)
    rw [hdepthPipe, Nat.cast_add, Nat.cast_mul, hC1]
    nlinarith only [h1, hdep]
  have hS1 : (Circuit.size (Ph ++ Pipe) : ℝ) ≤ C2 * v * M := by
    have h1 : (T : ℝ) * (Circuit.size E : ℝ) ≤ Tc * M * (sE * v) :=
      mul_le_mul hTM hEsize (Nat.cast_nonneg _) (by positivity)
    rw [hsizePipe, Nat.cast_add, Nat.cast_mul, hC2]
    nlinarith only [h1, hsize]
  have hCv : 0 ≤ (kap D q K R2 : ℝ) * C1 := mul_nonneg (Nat.cast_nonneg _) hC10
  have hCs : 0 ≤ ((4 ^ R2 : ℕ) : ℝ) * C2 := mul_nonneg (Nat.cast_nonneg _) hC20
  refine ⟨U, hU, ?_, ?_, e, pos, hpos, fun y => selPhase d e (y ∘ pos) • d.Wz (lab y), ?_, ?_⟩
  · have h1 : (Circuit.depth U : ℝ) ≤ (kap D q K R2 : ℝ) * (Circuit.depth (Ph ++ Pipe) : ℝ) := by
      exact_mod_cast hUd
    have h2 := mul_le_mul_of_nonneg_left hD1 (Nat.cast_nonneg (α := ℝ) (kap D q K R2))
    have h3 := mul_nonneg hCs hMpos.le
    nlinarith only [h1, h2, h3, hMpos]
  · have h1 : (Circuit.size U : ℝ) ≤ ((4 ^ R2 : ℕ) : ℝ) * (Circuit.size (Ph ++ Pipe) : ℝ) := by
      exact_mod_cast hUs
    have h2 := mul_le_mul_of_nonneg_left hS1 (Nat.cast_nonneg (α := ℝ) (4 ^ R2))
    have h3 := mul_nonneg (mul_nonneg hCv hv0) hMpos.le
    have h4 := mul_nonneg hv0 hMpos.le
    nlinarith only [h1, h2, h3, h4]
  · intro y
    show (Circuit.matrix U * emb q (z0 y) : Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) =
      (emb q (z0 y) * (selPhase d e (y ∘ pos) • d.Wz (lab y)) :
        Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ)
    have hph : (Circuit.matrix Ph * emb q (z0 y) :
        Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) =
        (emb q (z0 y) *
          (selPhase d e (y ∘ pos) • (1 : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ)) :
          Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) := by
      rw [Matrix.mul_smul, Matrix.mul_one]
      ext u dq
      rw [mul_emb, hPhm y u dq, Matrix.smul_apply, smul_eq_mul]
      simp only [emb, Matrix.of_apply, mul_ite, mul_one, mul_zero]
      rfl
    have hW : Wop h col σ p s d.N (ins (z0 y)) (frm (z0 y)) = d.Wz (lab y) := by
      unfold Wop LCUData.Wz
      rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
      refine congrArg (fun l => (List.reverse l).prod) (List.map_congr_left fun u _ => ?_)
      show Gop h col σ p s (ins (z0 y)) (frm (z0 y)) u.val = d.G (lab y) u
      unfold Gop LCUData.G
      simp only [ins, frm, dif_pos u.isLt, hyz, Fin.eta]
      by_cases hact : d.IsActive (lab y) u
      · rw [if_pos hact]
        cases hX : (lab y u).1
        · simp only [Bool.false_eq_true, and_false, if_false, and_true, hact, decide_true,
            if_true]
          rfl
        · simp only [hact, and_self, if_true]
          rfl
      · simp only [hact, false_and, if_false, decide_false, Bool.false_eq_true]
    have hk := key (z0 y) ⟨y, rfl⟩
    simp only [id] at hk
    rw [hW] at hk
    rw [hUm, circ_append, Matrix.mul_assoc, hph, ← Matrix.mul_assoc, hk, Matrix.mul_assoc,
      Matrix.mul_smul, Matrix.mul_one]
  · intro b
    have e1 : extz pos b ∘ pos = b := by
      funext i
      show Function.extend pos b (fun _ => false) (pos i) = b i
      exact hpos.extend_apply b (fun _ => false) i
    show selPhase d e (extz pos b ∘ pos) • d.Wz (label d e (extz pos b ∘ pos)) = selOp d e b
    rw [e1]
    rfl

end OptLocalHamSim.Dev.Sel
end

section
theorem OptLocalHamSim.chk_lcu_block_encoding :
    type_of% (OptLocalHamSim.Dev.Lcu.lcu_of_select
      (OptLocalHamSim.Dev.Sel.select_of_control @OptLocalHamSim.select_control)) :=
  OptLocalHamSim.Dev.Lcu.lcu_of_select
    (OptLocalHamSim.Dev.Sel.select_of_control @OptLocalHamSim.select_control)
end

theorem solution : type_of% @OptLocalHamSim.chk_lcu_block_encoding := @OptLocalHamSim.chk_lcu_block_encoding
