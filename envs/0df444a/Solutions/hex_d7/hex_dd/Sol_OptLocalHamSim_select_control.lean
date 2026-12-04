-- Prove2me | solution 1 for OptLocalHamSim.select_control
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T17:24:51.492412+00:00
-- url     : https://prove2.me/submissions/922a6301-1f21-4945-80d4-5c5ca7b9fed2

import Mathlib
import Definitions.hex_d0.hex_3a.Def_ConstDepthUnitary_Gate
import Definitions.hex_4a.hex_07.Def_ConstDepthUnitary_Circuit
import Definitions.hex_58.hex_1e.Def_OptLocalHamSim_Site
import Definitions.hex_01.hex_dc.Def_OptLocalHamSim_IsLocalHam
import Definitions.hex_84.hex_3a.Def_OptLocalHamSim_IsNN
import Definitions.hex_85.hex_3d.Def_OptLocalHamSim_Dph
import Definitions.hex_ad.hex_bb.Def_OptLocalHamSim_LCUData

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

lemma lift_extend {f : α → β} (hf : Function.Injective f) (A : Matrix (α → Bool) (α → Bool) ℂ)
    (a b : α → Bool) :
    lift f A (Function.extend f a fun _ => false) (Function.extend f b fun _ => false) = A a b := by
  rw [lift_apply, if_pos, extend_comp_self hf, extend_comp_self hf]
  intro i hi
  rw [extend_off _ _ hi, extend_off _ _ hi]

lemma lift_injective {f : α → β} (hf : Function.Injective f) : Function.Injective (lift f) := by
  intro A B h
  ext a b
  rw [← lift_extend hf A a b, ← lift_extend hf B a b, h]

noncomputable local instance instCStarM (n : Type) [Fintype n] [DecidableEq n] :
    CStarAlgebra (Matrix n n ℂ) where

lemma lift_norm {f : α → β} (hf : Function.Injective f) (A : Matrix (α → Bool) (α → Bool) ℂ) :
    ‖lift f A‖ = ‖A‖ :=
  NonUnitalStarAlgHom.norm_map (liftHom f hf) (lift_injective hf) A

lemma lift_exp {f : α → β} (hf : Function.Injective f) (A : Matrix (α → Bool) (α → Bool) ℂ) :
    lift f (NormedSpace.exp A) = NormedSpace.exp (lift f A) := by
  have hc : Continuous (liftHom f hf) :=
    (liftHom f hf).toAlgHom.toLinearMap.continuous_of_finiteDimensional
  letI : NormedAlgebra ℚ (Matrix (α → Bool) (α → Bool) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (Matrix (β → Bool) (β → Bool) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp (liftHom f hf) hc A

lemma lift_evol {f : α → β} (hf : Function.Injective f) (A : Matrix (α → Bool) (α → Bool) ℂ)
    (t : ℝ) : lift f (evol A t) = evol (lift f A) t := by
  unfold evol
  rw [lift_exp hf, lift_smul]

lemma lift_unitary {f : α → β} (hf : Function.Injective f) {A : Matrix (α → Bool) (α → Bool) ℂ}
    (hA : A ∈ unitary (Matrix (α → Bool) (α → Bool) ℂ)) :
    lift f A ∈ unitary (Matrix (β → Bool) (β → Bool) ℂ) :=
  Unitary.map_mem (liftHom f hf) hA

lemma lift_comp {g : β → γ} {f : α → β} (hg : Function.Injective g)
    (A : Matrix (α → Bool) (α → Bool) ℂ) : lift g (lift f A) = lift (g ∘ f) A := by
  classical
  ext u v
  rw [lift_apply, lift_apply, lift_apply, ← ite_and]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h1, h2⟩ i hi
    by_cases hig : i ∈ Set.range g
    · obtain ⟨j, rfl⟩ := hig
      refine h2 j fun ⟨x, hx⟩ => hi ⟨x, ?_⟩
      rw [Function.comp_apply, hx]
    · exact h1 i hig
  · intro h
    refine ⟨fun i hi => h i fun ⟨x, hx⟩ => hi ⟨f x, hx⟩, fun j hj => h (g j) ?_⟩
    rintro ⟨x, hx⟩
    exact hj ⟨x, hg hx⟩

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

lemma eq_lift_of_supportedOn {f : α → β} (S : Set β) (hS : S ⊆ Set.range f)
    (G : Matrix (β → Bool) (β → Bool) ℂ) (hG : SupportedOn S G)
    (hf : Function.Injective f) :
    G = lift f (G.submatrix (fun a => Function.extend f a fun _ => false)
      (fun a => Function.extend f a fun _ => false)) := by
  classical
  ext u v
  rw [lift_apply]
  split_ifs with h
  · rw [Matrix.submatrix_apply]
    by_cases h' : ∀ i, i ∉ S → u i = v i
    · refine hG.2 u v _ _ h' ?_ ?_
      · intro i hi
        by_cases hif : i ∈ Set.range f
        · obtain ⟨a, rfl⟩ := hif
          rw [hf.extend_apply, hf.extend_apply]
          exact h' _ hi
        · rw [extend_off _ _ hif, extend_off _ _ hif]
      · intro i hi
        obtain ⟨a, rfl⟩ := hS hi
        rw [hf.extend_apply, hf.extend_apply]
        exact ⟨rfl, rfl⟩
    · push Not at h'
      obtain ⟨i, hiS, hne⟩ := h'
      have hif : i ∈ Set.range f := by
        by_contra hc
        exact hne (h i hc)
      obtain ⟨a, rfl⟩ := hif
      rw [hG.1 u v ⟨_, hiS, hne⟩, hG.1]
      refine ⟨f a, hiS, ?_⟩
      rw [hf.extend_apply, hf.extend_apply]
      exact hne
  · push Not at h
    obtain ⟨i, hi, hne⟩ := h
    exact hG.1 u v ⟨i, fun hc => hi (hS hc), hne⟩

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

lemma gate_unitary (g : Gate W) (hg : g.IsStandard) :
    g.matrix ∈ unitary (Matrix (W → Bool) (W → Bool) ℂ) := by
  obtain ⟨α, _, _, f, A, hf, _, hA, h⟩ := gate_form g hg
  rw [h]
  exact lift_unitary hf hA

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

lemma mapGate_support (φ : W → W') (hφ : Function.Injective φ) (g : Gate W) :
    (mapGate φ hφ g).support = g.support.image φ := by
  cases g <;> simp [mapGate, Gate.support, Finset.image_insert]

lemma mapGate_standard (φ : W → W') (hφ : Function.Injective φ) (g : Gate W) (hg : g.IsStandard) :
    (mapGate φ hφ g).IsStandard := by
  cases g with
  | one q u => trivial
  | two p q h u => trivial
  | fanout c T hc hT => exact hg.elim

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

def mapLayer (φ : W → W') (hφ : Function.Injective φ) (l : Layer W) : Layer W' where
  gates := l.gates.map (mapGate φ hφ)
  disjoint := by
    rw [List.pairwise_map]
    refine l.disjoint.imp fun {a b} h => ?_
    rw [mapGate_support, mapGate_support]
    exact (Finset.disjoint_image hφ).2 h

def mapCirc (φ : W → W') (hφ : Function.Injective φ) (c : Circuit W) : Circuit W' :=
  c.map (mapLayer φ hφ)

def Std (c : Circuit W) : Prop := ∀ l ∈ c, ∀ g ∈ l.gates, g.IsStandard

lemma mapLayer_matrix (φ : W → W') (hφ : Function.Injective φ) (l : Layer W)
    (hl : ∀ g ∈ l.gates, g.IsStandard) : (mapLayer φ hφ l).matrix = lift φ l.matrix := by
  unfold Layer.matrix mapLayer
  rw [← liftHom_apply φ hφ, map_list_prod, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun g hg => ?_
  simp only [Function.comp_apply, liftHom_apply]
  exact mapGate_matrix φ hφ g (hl g hg)

lemma mapCirc_matrix (φ : W → W') (hφ : Function.Injective φ) (c : Circuit W) (hc : Std c) :
    Circuit.matrix (mapCirc φ hφ c) = lift φ (Circuit.matrix c) := by
  induction c with
  | nil => simp [mapCirc, Circuit.matrix, lift_one]
  | cons l c ih =>
    have e : mapCirc φ hφ (l :: c) = mapLayer φ hφ l :: mapCirc φ hφ c := rfl
    rw [e]
    simp only [Circuit.matrix]
    rw [ih (fun l' hl' => hc l' (List.mem_cons_of_mem _ hl')),
      mapLayer_matrix φ hφ l (hc l List.mem_cons_self), lift_mul hφ]

lemma layer_unitary (l : Layer W) (hl : ∀ g ∈ l.gates, g.IsStandard) :
    l.matrix ∈ unitary (Matrix (W → Bool) (W → Bool) ℂ) := by
  refine Submonoid.list_prod_mem _ fun M hM => ?_
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hM
  exact gate_unitary g (hl g hg)

lemma circ_unitary (c : Circuit W) (hc : Std c) :
    Circuit.matrix c ∈ unitary (Matrix (W → Bool) (W → Bool) ℂ) := by
  induction c with
  | nil => exact one_mem _
  | cons l c ih =>
    exact mul_mem (ih fun l' hl' => hc l' (List.mem_cons_of_mem _ hl'))
      (layer_unitary l (hc l List.mem_cons_self))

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

/-- A nearest-neighbor circuit all of whose gates act on wires at sites of `S`. -/
def Good (S : Set (Site L)) (c : Circuit (Wire L q K)) : Prop :=
  IsNN c ∧ ∀ l ∈ c, ∀ g ∈ l.gates, ∀ w ∈ g.support, wireSite w ∈ S

lemma nn_standard {g : Gate (Wire L q K)} (h : IsNNGate g) : g.IsStandard := by
  cases g with
  | one q u => trivial
  | two p q h u => trivial
  | fanout c T hc hT => exact h.elim

lemma good_std {S : Set (Site L)} {c : Circuit (Wire L q K)} (h : Good S c) : Std c :=
  fun l hl g hg => nn_standard (h.1 l hl g hg)

lemma good_mono {S T : Set (Site L)} {c : Circuit (Wire L q K)} (h : Good S c) (hST : S ⊆ T) :
    Good T c :=
  ⟨h.1, fun l hl g hg w hw => hST (h.2 l hl g hg w hw)⟩

lemma good_nil (S : Set (Site L)) : Good S ([] : Circuit (Wire L q K)) :=
  ⟨fun l hl => by simp at hl, fun l hl => by simp at hl⟩

lemma good_append {S : Set (Site L)} {a b : Circuit (Wire L q K)} (ha : Good S a)
    (hb : Good S b) : Good S (a ++ b) := by
  constructor
  · intro l hl
    rcases List.mem_append.1 hl with h | h
    · exact ha.1 l h
    · exact hb.1 l h
  · intro l hl
    rcases List.mem_append.1 hl with h | h
    · exact ha.2 l h
    · exact hb.2 l h

lemma good_tail {S : Set (Site L)} {l : Layer (Wire L q K)} {c : Circuit (Wire L q K)}
    (h : Good S (l :: c)) : Good S c :=
  ⟨fun l' hl' => h.1 l' (List.mem_cons_of_mem _ hl'),
    fun l' hl' => h.2 l' (List.mem_cons_of_mem _ hl')⟩

/-- Two circuits on disjoint sets of sites run in parallel. -/
lemma merge {S T : Set (Site L)} (hST : Disjoint S T) (a b : Circuit (Wire L q K))
    (ha : Good S a) (hb : Good T b) :
    ∃ c : Circuit (Wire L q K), Good (S ∪ T) c ∧
      Circuit.depth c = max (Circuit.depth a) (Circuit.depth b) ∧
      Circuit.size c = Circuit.size a + Circuit.size b ∧
      Circuit.matrix c = Circuit.matrix a * Circuit.matrix b := by
  induction a generalizing b with
  | nil =>
    refine ⟨b, good_mono hb Set.subset_union_right, ?_, ?_, ?_⟩
    · simp [Circuit.depth]
    · simp [Circuit.size]
    · simp [Circuit.matrix]
  | cons l a ih =>
    cases b with
    | nil =>
      refine ⟨l :: a, good_mono ha Set.subset_union_left, ?_, ?_, ?_⟩
      · simp [Circuit.depth]
      · simp [Circuit.size]
      · simp [Circuit.matrix]
    | cons l' b =>
      obtain ⟨c, hc, hd, hs, hm⟩ := ih b (good_tail ha) (good_tail hb)
      have dis : ∀ g ∈ l.gates, ∀ g' ∈ l'.gates, Disjoint g.support g'.support := by
        intro g hg g' hg'
        refine Finset.disjoint_left.2 fun w hw hw' => ?_
        exact Set.disjoint_left.1 hST (ha.2 l List.mem_cons_self g hg w hw)
          (hb.2 l' List.mem_cons_self g' hg' w hw')
      let m : Layer (Wire L q K) :=
        ⟨l.gates ++ l'.gates, List.pairwise_append.2 ⟨l.disjoint, l'.disjoint, dis⟩⟩
      have hmm : m.matrix = l.matrix * l'.matrix := by
        simp [m, Layer.matrix]
      have hcomm : Commute (Circuit.matrix b) l.matrix := by
        have hb' : Good T b := good_tail hb
        have key : ∀ g' : Gate (Wire L q K), g'.IsStandard →
            (∀ w ∈ g'.support, wireSite w ∈ T) → Commute g'.matrix l.matrix := by
          intro g' hg's hg'T
          refine Commute.list_prod_right _ _ fun M hM => ?_
          obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hM
          refine gate_commute g' g hg's (nn_standard (ha.1 l List.mem_cons_self g hg)) ?_
          refine Finset.disjoint_left.2 fun w hw hw' => ?_
          exact Set.disjoint_left.1 hST (ha.2 l List.mem_cons_self g hg w hw') (hg'T w hw)
        clear hm hs hd
        induction b with
        | nil => exact Commute.one_left _
        | cons l'' b ih' =>
          have hl'' : Commute l''.matrix l.matrix := by
            refine Commute.list_prod_left _ _ fun M hM => ?_
            obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hM
            have hmem : l'' ∈ l' :: l'' :: b :=
              List.mem_cons_of_mem _ List.mem_cons_self
            exact key g' (nn_standard (hb.1 l'' hmem g' hg')) (hb.2 l'' hmem g' hg')
          have hb2 : Good T (l' :: b) := by
            refine ⟨fun x hx => hb.1 x ?_, fun x hx => hb.2 x ?_⟩ <;>
            · rcases List.mem_cons.1 hx with h | h
              · exact h ▸ List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
          simp only [Circuit.matrix]
          exact (ih' hb2 (good_tail hb')).mul_left hl''
      refine ⟨m :: c, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · intro g hg
          rcases List.mem_append.1 hg with h | h
          · exact ha.1 l List.mem_cons_self g h
          · exact hb.1 l' List.mem_cons_self g h
        · exact hc.1 x hx
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · intro g hg w hw
          rcases List.mem_append.1 hg with h | h
          · exact Or.inl (ha.2 l List.mem_cons_self g h w hw)
          · exact Or.inr (hb.2 l' List.mem_cons_self g h w hw)
        · exact hc.2 x hx
      · simp only [Circuit.depth, List.length_cons] at hd ⊢
        omega
      · simp only [Circuit.size, List.map_cons, List.sum_cons] at hs ⊢
        have : m.gates.length = l.gates.length + l'.gates.length := List.length_append
        omega
      · simp only [Circuit.matrix]
        rw [hm, hmm]
        simp only [mul_assoc]
        rw [← mul_assoc (Circuit.matrix b) l.matrix, hcomm.eq, mul_assoc]

end Lattice

/-! ### Norm estimates -/

section Norms

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

lemma norm_one_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rcases isEmpty_or_nonempty n with h | h
  · have : (1 : Matrix n n ℂ) = 0 := Subsingleton.elim _ _
    rw [this, norm_zero]
    exact zero_le_one
  · exact le_of_eq norm_one

lemma norm_isometry_le (A : Matrix m n ℂ) (hA : Aᴴ * A = 1) : ‖A‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [hA] at h
  have h1 := norm_one_le (n := n)
  rw [h] at h1
  nlinarith [norm_nonneg A]

lemma norm_unitary_le (U : Matrix n n ℂ) (hU : U ∈ unitary (Matrix n n ℂ)) : ‖U‖ ≤ 1 := by
  refine norm_isometry_le U ?_
  rw [← Matrix.star_eq_conjTranspose]
  exact (Unitary.mem_iff.1 hU).1

lemma norm_mul_le_of_le_one_left {k : Type} [Fintype k] [DecidableEq k] (A : Matrix m n ℂ)
    (B : Matrix n k ℂ) (hA : ‖A‖ ≤ 1) : ‖(A * B : Matrix m k ℂ)‖ ≤ ‖B‖ := by
  refine (Matrix.l2_opNorm_mul A B).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg B) hA

lemma norm_mul_le_of_le_one_right {k : Type} [Fintype k] [DecidableEq k] (A : Matrix m n ℂ)
    (B : Matrix n k ℂ) (hB : ‖B‖ ≤ 1) : ‖(A * B : Matrix m k ℂ)‖ ≤ ‖A‖ := by
  refine (Matrix.l2_opNorm_mul A B).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg A) hB

lemma two_step (A B : Matrix m m ℂ) (a b : Matrix n n ℂ) (ι : Matrix m n ℂ)
    (hA : A ∈ unitary (Matrix m m ℂ)) (hb : b ∈ unitary (Matrix n n ℂ)) :
    ‖((A * B : Matrix m m ℂ) * ι - ι * (a * b) : Matrix m n ℂ)‖ ≤
      ‖(A * ι - ι * a : Matrix m n ℂ)‖ + ‖(B * ι - ι * b : Matrix m n ℂ)‖ := by
  have e : ((A * B : Matrix m m ℂ) * ι - ι * (a * b) : Matrix m n ℂ) =
      (A * (B * ι - ι * b : Matrix m n ℂ) : Matrix m n ℂ) +
        ((A * ι - ι * a : Matrix m n ℂ) * b : Matrix m n ℂ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [add_comm ‖(A * ι - ι * a : Matrix m n ℂ)‖]
  exact add_le_add (norm_mul_le_of_le_one_left _ _ (norm_unitary_le A hA))
    (norm_mul_le_of_le_one_right _ _ (norm_unitary_le b hb))

lemma evol_unitary (G : Matrix n n ℂ) (hG : G.IsHermitian) (s : ℝ) :
    evol G s ∈ unitary (Matrix n n ℂ) := by
  have h1 : (evol G s)ᴴ = NormedSpace.exp (-((-(Complex.I * (s : ℂ))) • G)) := by
    unfold evol
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hG.eq, ← neg_smul]
    congr 2
    rw [star_neg, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, h1]
  unfold evol
  set X := (-(Complex.I * (s : ℂ))) • G
  constructor
  · rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl X)), neg_add_cancel,
      NormedSpace.exp_zero]
  · rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl X)), add_neg_cancel,
      NormedSpace.exp_zero]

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

lemma mul_iota (M : Matrix (Wire L q K → Bool) (Wire L q K → Bool) ℂ) (w : Wire L q K → Bool)
    (d : Dat L q → Bool) :
    (M * iota0 (L := L) (q := q) (K := K) :
      Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) w d = M w (zext d) := by
  rw [Matrix.mul_apply]
  simp [iota_apply]

lemma iota_mul (E : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) (w : Wire L q K → Bool)
    (d : Dat L q → Bool) :
    (iota0 (L := L) (q := q) (K := K) * E :
      Matrix (Wire L q K → Bool) (Dat L q → Bool) ℂ) w d =
      if (∀ a, w (Sum.inr a) = false) then E (w ∘ Sum.inl) d else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (w ∘ Sum.inl)]
    · rw [iota_apply, if_pos, one_mul]
      funext x
      cases x with
      | inl x => rfl
      | inr a => exact h a
    · intro b _ hb
      rw [iota_apply, if_neg, zero_mul]
      intro e
      apply hb
      rw [e]
      rfl
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [iota_apply, if_neg, zero_mul]
    intro e
    exact h fun a => by rw [e]; rfl

lemma iota_isometry :
    ((iota0 (L := L) (q := q) (K := K))ᴴ * iota0 (L := L) (q := q) (K := K) :
      Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) = 1 := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, iota_apply]
  rw [Finset.sum_eq_single (zext a)]
  · rw [if_pos rfl, star_one, one_mul, Matrix.one_apply]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h
      funext x
      exact congrFun h (Sum.inl x)
    · rintro rfl
      rfl
  · intro w _ hw
    rw [if_neg hw, star_zero, zero_mul]
  · intro hn
    exact absurd (Finset.mem_univ _) hn

lemma iota_norm : ‖iota0 (L := L) (q := q) (K := K)‖ ≤ 1 :=
  norm_isometry_le _ iota_isometry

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

lemma Mono.one : Mono (1 : Matrix n n ℂ) id (fun _ => 1) := fun x y => by
  rw [Matrix.one_apply]; rfl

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

noncomputable def om : ℂ := Complex.exp (Complex.I * (Real.pi / 4 : ℝ))

lemma om_star_mul : star om * om = 1 := by
  rw [om, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  norm_num

lemma om_pow4 : om ^ 4 = -1 := by
  rw [om, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

noncomputable def tph (b : Bool) : ℂ := if b then om else 1
noncomputable def tphi (b : Bool) : ℂ := if b then star om else 1

noncomputable def gT (t : W) : Gate W :=
  .one t (diagU tph fun b => by cases b <;> simp [tph] <;> exact om_star_mul)

noncomputable def gTi (t : W) : Gate W :=
  .one t (diagU tphi fun b => by
    cases b
    · simp [tphi]
    · simp only [tphi, if_true, star_star]; rw [mul_comm]; exact om_star_mul)

lemma mono_T (t : W) : Mono (gT t).matrix id (fun y => tph (y t)) := mono_diag _ _ _
lemma mono_Ti (t : W) : Mono (gTi t).matrix id (fun y => tphi (y t)) := mono_diag _ _ _

noncomputable def cczGates (a b c : W) (hab : a ≠ b) (hbc : b ≠ c) : List (Gate W) :=
  [gT a, gT b, gT c, .two a b hab cnot, gTi b, .two b c hbc cnot, gT c, .two a b hab cnot,
    .two b c hbc cnot, gTi c, .two a b hab cnot, .two b c hbc cnot, gTi c, .two a b hab cnot,
    .two b c hbc cnot]

lemma mono_ccz (a b c : W) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Mono (gmat (cczGates a b c hab hbc)) id
      (fun y => if y a && y b && y c then -1 else 1) := by
  have hT := fun t : W => mono_T t
  have hTi := fun t : W => mono_Ti t
  have h1 := mono_cnot a b hab
  have h2 := mono_cnot b c hbc
  have key := (((((((((((((( hT a).mul (hT b)).mul (hT c)).mul h1).mul (hTi b)).mul h2).mul
    (hT c)).mul h1).mul h2).mul (hTi c)).mul h1).mul h2).mul (hTi c)).mul h1).mul h2
  simp only [cczGates, gmat_cons, gmat_nil, one_mul]
  simp only [mul_assoc] at key ⊢
  have hba := hab.symm
  have hcb := hbc.symm
  have hca := hac.symm
  refine key.congr (fun y => ?_) (fun y => ?_)
  · funext v
    simp only [Function.comp_apply, id, cx]
    by_cases hv : v = c
    · subst hv
      simp only [Function.update_self, Function.update_of_ne hab, Function.update_of_ne hba,
        Function.update_of_ne hbc, Function.update_of_ne hcb, Function.update_of_ne hac,
        Function.update_of_ne hca]
      cases y a <;> cases y b <;> cases y v <;> rfl
    · by_cases hv' : v = b
      · subst hv'
        simp only [Function.update_self, Function.update_of_ne hab, Function.update_of_ne hba,
          Function.update_of_ne hbc, Function.update_of_ne hcb, Function.update_of_ne hac,
          Function.update_of_ne hca]
        cases y a <;> cases y v <;> rfl
      · simp only [Function.update_of_ne hv, Function.update_of_ne hv']
  · simp only [Function.comp_apply, id, cx, Function.update_self, Function.update_of_ne hab,
      Function.update_of_ne hba, Function.update_of_ne hbc, Function.update_of_ne hcb,
      Function.update_of_ne hac, Function.update_of_ne hca, mul_one, one_mul]
    have h2 : om * (starRingEnd ℂ) om = 1 := by rw [mul_comm]; exact om_star_mul
    have h4 := om_pow4
    cases y a <;> cases y b <;> cases y c <;> simp [tph, tphi] <;> first
      | linear_combination (om * (starRingEnd ℂ) om + 1) * h2
      | linear_combination h4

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

lemma sandwich (t : W) (u : Matrix.unitaryGroup Bool ℂ) (D : Matrix (W → Bool) (W → Bool) ℂ)
    (φ : (W → Bool) → ℂ) (hD : Mono D id φ) (x y : W → Bool) :
    ((Gate.one t u).matrix * D * (Gate.one t u).matrix) x y =
      if ∀ v, v ≠ t → x v = y v then
        ∑ b : Bool, (u : Matrix Bool Bool ℂ) (x t) b * φ (Function.update x t b) *
          (u : Matrix Bool Bool ℂ) b (y t)
      else 0 := by
  have h1 : ∀ z, ((Gate.one t u).matrix * D) x z = (Gate.one t u).matrix x z * φ z := fun z => by
    rw [hD.mul_apply]; rfl
  rw [Matrix.mul_apply]
  simp only [h1]
  have inj : Function.Injective fun b : Bool => Function.update x t b := by
    intro a b hab
    have := congrFun hab t
    simpa using this
  have hz : ∀ z, z ∉ Set.range (fun b : Bool => Function.update x t b) →
      (Gate.one t u).matrix x z = 0 := by
    intro z hz
    rw [one_apply', if_neg]
    intro h
    refine hz ⟨z t, funext fun v => ?_⟩
    by_cases hv : v = t
    · subst hv; simp
    · simp only [Function.update_of_ne hv]; exact h v hv
  have key : ∑ z, (Gate.one t u).matrix x z * φ z * (Gate.one t u).matrix z y =
      ∑ b : Bool, (Gate.one t u).matrix x (Function.update x t b) * φ (Function.update x t b) *
        (Gate.one t u).matrix (Function.update x t b) y := by
    symm
    refine Fintype.sum_of_injective _ inj _ _ ?_ (fun _ => rfl)
    intro z h
    rw [hz z h, zero_mul, zero_mul]
  rw [key]
  have e1 : ∀ b : Bool, (Gate.one t u).matrix x (Function.update x t b) =
      (u : Matrix Bool Bool ℂ) (x t) b := by
    intro b
    rw [one_apply', if_pos (fun v hv => (Function.update_of_ne hv _ _).symm), Function.update_self]
  have e2 : ∀ b : Bool, (∀ v, v ≠ t → Function.update x t b v = y v) ↔
      (∀ v, v ≠ t → x v = y v) := by
    intro b
    refine forall_congr' fun v => imp_congr_right fun hv => ?_
    rw [Function.update_of_ne hv]
  have e3 : ∀ b : Bool, (Gate.one t u).matrix (Function.update x t b) y =
      if ∀ v, v ≠ t → x v = y v then (u : Matrix Bool Bool ℂ) b (y t) else 0 := by
    intro b
    rw [one_apply', Function.update_self]
    exact if_congr (e2 b) rfl rfl
  simp only [e1, e3]
  split_ifs <;> simp

noncomputable def toffGates (a b t : W) (hab : a ≠ b) (hbt : b ≠ t) : List (Gate W) :=
  gH t :: (cczGates a b t hab hbt ++ [gH t])

lemma mono_toff (a b t : W) (hab : a ≠ b) (hbt : b ≠ t) (hat : a ≠ t) :
    Mono (gmat (toffGates a b t hab hbt))
      (fun y => Function.update y t (xor (y t) (y a && y b))) (fun _ => 1) := by
  intro x y
  have e : gmat (toffGates a b t hab hbt) =
      (gH t).matrix * gmat (cczGates a b t hab hbt) * (gH t).matrix := by
    rw [toffGates, gmat_cons, gmat_append, gmat_cons, gmat_nil, one_mul]
  rw [e, gH, sandwich t hU _ _ (mono_ccz a b t hab hbt hat)]
  have hv : (hU : Matrix Bool Bool ℂ) = hmat := rfl
  rw [hv]
  have hupd : ∀ c : Bool, (Function.update x t c a && Function.update x t c b &&
      Function.update x t c t) = (x a && x b && c) := by
    intro c
    rw [Function.update_of_ne hat, Function.update_of_ne hbt.symm.symm, Function.update_self]
  simp only [hupd]
  have hiff : (x = Function.update y t (xor (y t) (y a && y b))) ↔
      ((∀ v, v ≠ t → x v = y v) ∧ x t = xor (y t) (x a && x b)) := by
    constructor
    · intro h
      have hx : ∀ v, v ≠ t → x v = y v := fun v hv => by rw [h, Function.update_of_ne hv]
      refine ⟨hx, ?_⟩
      rw [hx a hat, hx b hbt]
      rw [h, Function.update_self]
    · rintro ⟨h1, h2⟩
      funext v
      by_cases hv : v = t
      · subst hv
        rw [Function.update_self, h2, h1 a hat, h1 b hbt]
      · rw [Function.update_of_ne hv, h1 v hv]
  by_cases h : ∀ v, v ≠ t → x v = y v
  · rw [if_pos h]
    have hs2 := hs_sq
    have : ∑ c : Bool, hmat (x t) c * (if x a && x b && c then (-1 : ℂ) else 1) * hmat c (y t) =
        if x t = xor (y t) (x a && x b) then 1 else 0 := by
      rw [Fintype.sum_bool]
      simp only [hmat, Matrix.of_apply]
      cases x t <;> cases y t <;> cases x a <;> cases x b <;> simp <;> first
        | linear_combination 2 * hs2
        | ring
    rw [this]
    refine if_congr ?_ rfl rfl
    rw [hiff]
    exact ⟨fun h2 => ⟨h, h2⟩, fun h2 => h2.2⟩
  · rw [if_neg h, if_neg (fun h' => h (hiff.1 h').1)]

/-- `t ^= u ∨ v`. -/
noncomputable def orGates (u v t : W) (huv : u ≠ v) (hvt : v ≠ t) (hut : u ≠ t) : List (Gate W) :=
  .two u t hut cnot :: .two v t hvt cnot :: toffGates u v t huv hvt

lemma mono_or (u v t : W) (huv : u ≠ v) (hvt : v ≠ t) (hut : u ≠ t) :
    Mono (gmat (orGates u v t huv hvt hut))
      (fun y => Function.update y t (xor (y t) (y u || y v))) (fun _ => 1) := by
  have key := ((mono_cnot u t hut).mul (mono_cnot v t hvt)).mul (mono_toff u v t huv hvt hut)
  have e : gmat (orGates u v t huv hvt hut) = gmat (toffGates u v t huv hvt) *
      ((Gate.two v t hvt cnot).matrix * (Gate.two u t hut cnot).matrix) := by
    rw [orGates, gmat_cons, gmat_cons, mul_assoc]
  rw [e]
  refine key.congr (fun y => ?_) (fun _ => by simp)
  funext w
  simp only [Function.comp_apply, cx]
  by_cases hw : w = t
  · subst hw
    simp only [Function.update_self, Function.update_of_ne hut, Function.update_of_ne hvt]
    cases y u <;> cases y v <;> cases y w <;> rfl
  · simp only [Function.update_of_ne hw]

lemma orGates_length (u v t : W) (huv : u ≠ v) (hvt : v ≠ t) (hut : u ≠ t) :
    (orGates u v t huv hvt hut).length = 19 := by
  simp [orGates, toffGates, cczGates]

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

/-- All gates are nearest-neighbour and act on wires of the two (adjacent) sites. -/
def GLoc (x x' : Site L) (g : Gate (Wire L q K)) : Prop :=
  IsNNGate g ∧ ∀ w ∈ g.support, wireSite w = x ∨ wireSite w = x'

lemma gl_one (x x' : Site L) (w : Wire L q K) (u) (hw : wireSite w = x ∨ wireSite w = x') :
    GLoc x x' (.one w u) := by
  refine ⟨trivial, fun v hv => ?_⟩
  simp only [Gate.support, Finset.mem_singleton] at hv
  rw [hv]; exact hw

lemma gl_two (x x' : Site L) (hxx : l1dist x x' ≤ 1) (a b : Wire L q K) (h : a ≠ b)
    (ha : wireSite a = x ∨ wireSite a = x') (hb : wireSite b = x ∨ wireSite b = x') :
    GLoc x x' (.two a b h cnot) := by
  refine ⟨⟨rfl, ?_⟩, fun v hv => ?_⟩
  · rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
    · rw [l1dist_self']; omega
    · exact hxx
    · rw [l1dist_comm']; exact hxx
    · rw [l1dist_self']; omega
  · simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ha
    · exact hb

lemma gl_or (x x' : Site L) (hxx : l1dist x x' ≤ 1) (u v t : Wire L q K) (huv hvt hut)
    (hu : wireSite u = x ∨ wireSite u = x') (hv : wireSite v = x ∨ wireSite v = x')
    (ht : wireSite t = x ∨ wireSite t = x') :
    ∀ g ∈ orGates u v t huv hvt hut, GLoc x x' g := by
  intro g hg
  simp only [orGates, toffGates, cczGates, gH, gT, gTi, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact gl_one _ _ _ _ (by assumption)
    | exact gl_two _ _ hxx _ _ _ (by assumption) (by assumption)

lemma good_seq (x x' : Site L) (gs : List (Gate (Wire L q K))) (h : ∀ g ∈ gs, GLoc x x' g) :
    Good {x, x'} (seq gs) := by
  constructor
  · intro l hl g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hl
    rw [List.mem_singleton.1 hg]
    exact (h g0 hg0).1
  · intro l hl g hg w hw
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hl
    rw [List.mem_singleton.1 hg] at hw
    exact (h g0 hg0).2 w hw

/-- Run a family of circuits on pairwise disjoint site sets in parallel; each flips one target. -/
lemma par (P : List (Site L)) (hP : P.Nodup) (S : Site L → Set (Site L))
    (hS : ∀ x ∈ P, ∀ x' ∈ P, x ≠ x' → Disjoint (S x) (S x'))
    (c : Site L → Circuit (Wire L q K)) (hc : ∀ x ∈ P, Good (S x) (c x))
    (d s : ℕ) (hd : ∀ x ∈ P, Circuit.depth (c x) ≤ d) (hs : ∀ x ∈ P, Circuit.size (c x) ≤ s)
    (tg : Site L → Wire L q K) (htg : ∀ x x', tg x = tg x' → x = x')
    (val : Site L → (Wire L q K → Bool) → Bool)
    (hval : ∀ x ∈ P, ∀ x' ∈ P, ∀ y b, val x (Function.update y (tg x') b) = val x y)
    (hm : ∀ x ∈ P, Mono (Circuit.matrix (c x))
      (fun y => Function.update y (tg x) (xor (y (tg x)) (val x y))) (fun _ => 1)) :
    ∃ (C : Circuit (Wire L q K)) (f : (Wire L q K → Bool) → (Wire L q K → Bool)),
      Good (⋃ x ∈ P, S x) C ∧ Circuit.depth C ≤ d ∧ Circuit.size C ≤ P.length * s ∧
      Mono (Circuit.matrix C) f (fun _ => 1) ∧
      (∀ y, ∀ x ∈ P, f y (tg x) = xor (y (tg x)) (val x y)) ∧
      (∀ y w, (∀ x ∈ P, w ≠ tg x) → f y w = y w) := by
  induction P with
  | nil =>
    refine ⟨[], id, good_nil _, by simp [Circuit.depth], by simp [Circuit.size], ?_,
      fun _ x hx => by simp at hx, fun _ _ _ => rfl⟩
    exact Mono.one
  | cons a P ih =>
    have haP : a ∉ P := (List.nodup_cons.1 hP).1
    have memP : ∀ x ∈ P, x ∈ a :: P := fun x hx => List.mem_cons_of_mem _ hx
    obtain ⟨C, f, hG, hdC, hsC, hmC, hf1, hf2⟩ := ih (List.nodup_cons.1 hP).2
      (fun x hx x' hx' => hS x (memP x hx) x' (memP x' hx'))
      (fun x hx => hc x (memP x hx)) (fun x hx => hd x (memP x hx))
      (fun x hx => hs x (memP x hx))
      (fun x hx x' hx' => hval x (memP x hx) x' (memP x' hx'))
      (fun x hx => hm x (memP x hx))
    have hdis : Disjoint (S a) (⋃ x ∈ P, S x) := by
      rw [Set.disjoint_iUnion₂_right]
      intro x hx
      exact hS a List.mem_cons_self x (memP x hx) fun h => haP (h ▸ hx)
    obtain ⟨E, hGE, hdE, hsE, hmE⟩ := merge hdis (c a) C (hc a List.mem_cons_self) hG
    -- `f` does not change what `a` reads
    have hfval : ∀ y, val a (f y) = val a y := by
      have key : ∀ (T : List (Site L)), (∀ x ∈ T, x ∈ P) → ∀ y z : Wire L q K → Bool,
          (∀ w, (∀ x ∈ T, w ≠ tg x) → z w = y w) → val a z = val a y := by
        intro T
        induction T with
        | nil =>
          intro _ y z h
          rw [show z = y from funext fun w => h w (by simp)]
        | cons b T ihT =>
          intro hT y z h
          have hb : b ∈ P := hT b List.mem_cons_self
          have h1 : val a (Function.update z (tg b) (y (tg b))) = val a y := by
            refine ihT (fun x hx => hT x (List.mem_cons_of_mem _ hx)) y _ fun w hw => ?_
            by_cases hwb : w = tg b
            · rw [hwb, Function.update_self]
            · rw [Function.update_of_ne hwb]
              refine h w fun x hx => ?_
              rcases List.mem_cons.1 hx with rfl | hx
              · exact hwb
              · exact hw x hx
          rwa [hval a List.mem_cons_self b (memP b hb)] at h1
      intro y
      exact key P (fun _ h => h) y (f y) (hf2 y)
    refine ⟨E, (fun y => Function.update (f y) (tg a) (xor (f y (tg a)) (val a (f y)))), ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · refine good_mono hGE (Set.union_subset ?_ ?_)
      · exact Set.subset_biUnion_of_mem (u := S) (s := {x | x ∈ a :: P}) List.mem_cons_self
      · exact Set.iUnion₂_subset fun x hx =>
          Set.subset_biUnion_of_mem (u := S) (s := {x | x ∈ a :: P}) (memP x hx)
    · rw [hdE]
      exact max_le (hd a List.mem_cons_self) hdC
    · rw [hsE, List.length_cons, add_mul, one_mul, add_comm]
      exact add_le_add hsC (hs a List.mem_cons_self)
    · rw [hmE]
      exact (hmC.mul (hm a List.mem_cons_self)).congr (fun _ => rfl) (fun _ => by simp)
    · intro y x hx
      show Function.update (f y) (tg a) _ (tg x) = _
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [Function.update_self, hfval, hf2 y (tg x)]
        intro x' hx' h
        exact haP (htg _ _ h ▸ hx')
      · have hne : tg x ≠ tg a := fun h => haP (htg _ _ h ▸ hx)
        rw [Function.update_of_ne hne]
        exact hf1 y x hx
    · intro y w hw
      show Function.update (f y) (tg a) _ w = _
      rw [Function.update_of_ne (hw a List.mem_cons_self)]
      exact hf2 y w fun x hx => hw x (memP x hx)

/-- A nearest-neighbour circuit of bounded depth and size permuting basis states by `f`. -/
def Step (d s : ℕ) (f : (Wire L q K → Bool) → (Wire L q K → Bool)) : Prop :=
  ∃ C : Circuit (Wire L q K), IsNN C ∧ Circuit.depth C ≤ d ∧ Circuit.size C ≤ s ∧
    Mono (Circuit.matrix C) f (fun _ => 1)

lemma Step.id : Step 0 0 (id : (Wire L q K → Bool) → _) :=
  ⟨[], fun l hl => by simp at hl, le_refl _, le_refl _, Mono.one⟩

lemma Step.comp {d s d' s' : ℕ} {f g : (Wire L q K → Bool) → (Wire L q K → Bool)}
    (hf : Step d s f) (hg : Step d' s' g) : Step (d + d') (s + s') (g ∘ f) := by
  obtain ⟨a, a1, a2, a3, a4⟩ := hf
  obtain ⟨b, b1, b2, b3, b4⟩ := hg
  refine ⟨a ++ b, nn_append a1 b1, ?_, ?_, ?_⟩
  · rw [depth_append]; omega
  · rw [size_append]; omega
  · rw [circ_append]
    exact (a4.mul b4).congr (fun _ => rfl) (fun _ => by simp)

section Refl

variable {Ks : ℕ} (sig : Fin Ks → Fin K) (scr : Fin (Ks + D + 1) → Fin K)

/-- The accumulator wire number `n` at site `x`. -/
def cw (n : ℕ) (x : Site L) : Wire L q K := Sum.inr (x, scr (Fin.ofNat (Ks + D + 1) n))

def sw (k : Fin Ks) (x : Site L) : Wire L q K := Sum.inr (x, sig k)

variable (hsc : Function.Injective scr) (hdj : ∀ k m, sig k ≠ scr m)

include hsc in
lemma cw_inj {n m : ℕ} (hn : n < Ks + D + 1) (hm : m < Ks + D + 1) {x x' : Site L}
    (h : (cw scr n x : Wire L q K) = cw scr m x') : n = m ∧ x = x' := by
  unfold cw at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inr.inj h)
  have := congrArg Fin.val (hsc h2)
  rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm] at this
  exact ⟨this, h1⟩

include hdj in
lemma sw_ne_cw (k : Fin Ks) (n : ℕ) (x x' : Site L) :
    (sw sig k x : Wire L q K) ≠ cw scr n x' := by
  intro h
  exact hdj _ _ (Prod.mk.inj (Sum.inr.inj h)).2

/-- The value the accumulator `n` must receive. -/
def acc (y0 : Wire L q K → Bool) : ℕ → Site L → Bool
  | 0, _ => false
  | n + 1, x =>
    if h : n < Ks then acc y0 n x || y0 (sw sig ⟨n, h⟩ x)
    else if h' : n - Ks < D then
      decide (∃ x' : Site L, (∀ i, i ≠ ⟨n - Ks, h'⟩ → x' i = x i) ∧
        x ⟨n - Ks, h'⟩ ≤ x' ⟨n - Ks, h'⟩ ∧ acc y0 n x' = true)
    else false

lemma acc_local (y0 : Wire L q K → Bool) (n : ℕ) (hn : n ≤ Ks) (x : Site L) :
    acc sig y0 n x = true ↔ ∃ k : Fin Ks, (k : ℕ) < n ∧ y0 (sw sig k x) = true := by
  induction n with
  | zero => simp [acc]
  | succ n ih =>
    have h : n < Ks := by omega
    rw [acc, dif_pos h, Bool.or_eq_true, ih (by omega)]
    constructor
    · rintro (⟨k, hk, h1⟩ | h1)
      · exact ⟨k, by omega, h1⟩
      · exact ⟨⟨n, h⟩, Nat.lt_succ_self _, h1⟩
    · rintro ⟨k, hk, h1⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
      · exact Or.inl ⟨k, hk, h1⟩
      · refine Or.inr ?_
        have : k = ⟨n, h⟩ := Fin.ext hk
        rwa [this] at h1

lemma acc_line (y0 : Wire L q K → Bool) (j : ℕ) (hj : j < D) (x : Site L) :
    acc sig y0 (Ks + j + 1) x = decide (∃ x' : Site L, (∀ i, i ≠ ⟨j, hj⟩ → x' i = x i) ∧
      x ⟨j, hj⟩ ≤ x' ⟨j, hj⟩ ∧ acc sig y0 (Ks + j) x' = true) := by
  have e : Ks + j - Ks = j := by omega
  rw [acc, dif_neg (by omega), dif_pos (by omega)]
  have key : ∀ (m : ℕ) (hm : m < D), m = j →
      decide (∃ x' : Site L, (∀ i, i ≠ ⟨m, hm⟩ → x' i = x i) ∧
        x ⟨m, hm⟩ ≤ x' ⟨m, hm⟩ ∧ acc sig y0 (Ks + j) x' = true) =
      decide (∃ x' : Site L, (∀ i, i ≠ ⟨j, hj⟩ → x' i = x i) ∧
        x ⟨j, hj⟩ ≤ x' ⟨j, hj⟩ ∧ acc sig y0 (Ks + j) x' = true) := fun m hm h => by
    subst h; rfl
  exact key _ _ e

lemma acc_all (y0 : Wire L q K → Bool) (j : ℕ) (hj : j ≤ D) (x : Site L) :
    acc sig y0 (Ks + j) x = true ↔ ∃ x' : Site L, (∀ i : Fin D, j ≤ (i : ℕ) → x' i = x i) ∧
      (∀ i : Fin D, (i : ℕ) < j → x i ≤ x' i) ∧ acc sig y0 Ks x' = true := by
  induction j generalizing x with
  | zero =>
    constructor
    · intro h
      exact ⟨x, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _), h⟩
    · rintro ⟨x', h1, _, h2⟩
      rwa [show x = x' from funext fun i => (h1 i (Nat.zero_le _)).symm]
  | succ j ih =>
    have hj' : j < D := by omega
    rw [← add_assoc, acc_line sig y0 j hj', decide_eq_true_iff]
    constructor
    · rintro ⟨x1, h1, h2, h3⟩
      rw [ih (by omega)] at h3
      obtain ⟨x2, a1, a2, a3⟩ := h3
      refine ⟨x2, fun i hi => ?_, fun i hi => ?_, a3⟩
      · rw [a1 i (by omega), h1 i fun h => by rw [h] at hi; simp at hi]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
        · rw [← h1 i fun h => by rw [h] at hi; simp at hi]
          exact a2 i hi
        · have : i = ⟨j, hj'⟩ := Fin.ext hi
          rw [a1 i (by omega), this]
          exact h2
    · rintro ⟨x2, a1, a2, a3⟩
      refine ⟨Function.update x ⟨j, hj'⟩ (x2 ⟨j, hj'⟩), fun i hi => Function.update_of_ne hi _ _,
        ?_, ?_⟩
      · rw [Function.update_self]
        exact a2 _ (Nat.lt_succ_self _)
      · rw [ih (by omega)]
        refine ⟨x2, fun i hi => ?_, fun i hi => ?_, a3⟩
        · by_cases h : i = ⟨j, hj'⟩
          · rw [h, Function.update_self]
          · rw [Function.update_of_ne h]
            refine a1 i ?_
            have : (i : ℕ) ≠ j := fun hc => h (Fin.ext hc)
            omega
        · have h : i ≠ ⟨j, hj'⟩ := fun h => by rw [h] at hi; simp at hi
          rw [Function.update_of_ne h]
          exact a2 i (by omega)

/-- The state after the accumulators `≤ n` have been filled. -/
def Done (y0 : Wire L q K → Bool) (n : ℕ) (y : Wire L q K → Bool) : Prop :=
  (∀ m, m < Ks + D + 1 → ∀ x, y (cw scr m x) = if m ≤ n then acc sig y0 m x else false) ∧
  (∀ w, (∀ m x, w ≠ cw scr m x) → y w = y0 w)

include hsc hdj in
lemma local_stage (k : ℕ) (hk : k < Ks) :
    ∃ f : (Wire L q K → Bool) → _, Step 19 (19 * Fintype.card (Site L)) f ∧
      ∀ y0 y, Done sig scr y0 k y → Done sig scr y0 (k + 1) (f y) := by
  classical
  have hk1 : k + 1 < Ks + D + 1 := by omega
  have hk0 : k < Ks + D + 1 := by omega
  have ne1 : ∀ x : Site L, (cw scr k x : Wire L q K) ≠ sw sig ⟨k, hk⟩ x :=
    fun x => (sw_ne_cw sig scr hdj _ _ _ _).symm
  have ne2 : ∀ x : Site L, (sw sig ⟨k, hk⟩ x : Wire L q K) ≠ cw scr (k + 1) x :=
    fun x => sw_ne_cw sig scr hdj _ _ _ _
  have ne3 : ∀ x : Site L, (cw scr k x : Wire L q K) ≠ cw scr (k + 1) x := fun x h => by
    have := (cw_inj scr hsc hk0 hk1 h).1
    omega
  let c : Site L → Circuit (Wire L q K) := fun x =>
    seq (orGates (cw scr k x) (sw sig ⟨k, hk⟩ x) (cw scr (k + 1) x) (ne1 x) (ne2 x) (ne3 x))
  obtain ⟨C, f, hG, hdC, hsC, hmC, hf1, hf2⟩ :=
    par (Finset.univ : Finset (Site L)).toList (Finset.nodup_toList _) (fun x => {x})
      (fun x _ x' _ h => Set.disjoint_singleton.2 h) c
      (fun x _ => by
        have := good_seq (L := L) x x _ (gl_or x x (by rw [l1dist_self']; omega)
          (cw scr k x) (sw sig ⟨k, hk⟩ x) (cw scr (k + 1) x) (ne1 x) (ne2 x) (ne3 x)
          (Or.inl rfl) (Or.inl rfl) (Or.inl rfl))
        simpa using this)
      19 19 (fun x _ => by simp only [c, seq_depth, orGates_length, le_refl])
      (fun x _ => by simp only [c, seq_size, orGates_length, le_refl])
      (fun x => cw scr (k + 1) x) (fun x x' h => (cw_inj scr hsc hk1 hk1 h).2)
      (fun x y => y (cw scr k x) || y (sw sig ⟨k, hk⟩ x))
      (fun x _ x' _ y b => by
        have a1 : (cw scr k x : Wire L q K) ≠ cw scr (k + 1) x' := fun h => by
          have := (cw_inj scr hsc hk0 hk1 h).1
          omega
        rw [Function.update_of_ne a1, Function.update_of_ne (sw_ne_cw sig scr hdj _ _ _ _)])
      (fun x _ => mono_or _ _ _ (ne1 x) (ne2 x) (ne3 x))
  refine ⟨f, ⟨C, hG.1, hdC, ?_, hmC⟩, fun y0 y hy => ?_⟩
  · rw [Finset.length_toList, Finset.card_univ, mul_comm] at hsC
    exact hsC
  have hmem : ∀ x : Site L, x ∈ (Finset.univ : Finset (Site L)).toList :=
    fun x => Finset.mem_toList.2 (Finset.mem_univ _)
  have other : ∀ w : Wire L q K, (∀ x, w ≠ cw scr (k + 1) x) → f y w = y w :=
    fun w hw => hf2 y w fun x _ => hw x
  constructor
  · intro m hm x
    by_cases h : m = k + 1
    · subst h
      rw [if_pos le_rfl, hf1 y x (hmem x), hy.1 _ hm, if_neg (by omega), hy.1 _ hk0, if_pos le_rfl,
        Bool.false_xor, acc, dif_pos hk]
      congr 1
      refine hy.2 _ fun m' x' h => sw_ne_cw sig scr hdj _ _ _ _ h
    · rw [other _ fun x' hc => h (cw_inj scr hsc hm hk1 hc).1, hy.1 m hm]
      exact if_congr (by omega) rfl rfl
  · intro w hw
    rw [other w fun x => hw _ x, hy.2 w hw]

variable (hL : ∀ j, 0 < L j)

include hsc in
lemma line_stage (j : ℕ) (hj : j < D) :
    ∀ m, m ≤ L ⟨j, hj⟩ →
    ∃ f : (Wire L q K → Bool) → _, Step (19 * m) (19 * Fintype.card (Site L) * m) f ∧
      ∀ y0 y, Done sig scr y0 (Ks + j) y →
        (∀ n, n < Ks + D + 1 → ∀ x, f y (cw scr n x) =
          if n = Ks + j + 1 then
            (if L ⟨j, hj⟩ - m ≤ (x ⟨j, hj⟩ : ℕ) then acc sig y0 n x else false)
          else y (cw scr n x)) ∧
        (∀ w, (∀ n x, w ≠ cw scr n x) → f y w = y w) := by
  classical
  have hn0 : Ks + j < Ks + D + 1 := by omega
  have hn1 : Ks + j + 1 < Ks + D + 1 := by omega
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨id, Step.id, fun y0 y hy => ⟨fun n hn x => ?_, fun _ _ => rfl⟩⟩
    have : ¬ L ⟨j, hj⟩ - 0 ≤ (x ⟨j, hj⟩ : ℕ) := by
      have := (x ⟨j, hj⟩).isLt
      omega
    rw [if_neg this]
    split_ifs with h
    · rw [id, hy.1 n hn, if_neg (by omega)]
    · rfl
  | succ m ih =>
    intro hm
    obtain ⟨f, hf, hspec⟩ := ih (by omega)
    set t := L ⟨j, hj⟩ - (m + 1) with ht
    have htm : L ⟨j, hj⟩ - m = t + 1 := by omega
    have htL : t < L ⟨j, hj⟩ := by omega
    set P := (Finset.univ.filter fun x : Site L => (x ⟨j, hj⟩ : ℕ) = t).toList with hP
    have memP : ∀ x : Site L, x ∈ P ↔ (x ⟨j, hj⟩ : ℕ) = t := fun x => by
      rw [hP, Finset.mem_toList, Finset.mem_filter]
      simp
    have ne3 : ∀ x x' : Site L, (cw scr (Ks + j) x : Wire L q K) ≠ cw scr (Ks + j + 1) x' :=
      fun x x' h => by
        have := (cw_inj scr hsc hn0 hn1 h).1
        omega
    have key : ∃ (g : (Wire L q K → Bool) → _)
        (val : Site L → (Wire L q K → Bool) → Bool),
        Step 19 (19 * Fintype.card (Site L)) g ∧
        (∀ y, ∀ x ∈ P, g y (cw scr (Ks + j + 1) x) =
          xor (y (cw scr (Ks + j + 1) x)) (val x y)) ∧
        (∀ y w, (∀ x ∈ P, w ≠ cw scr (Ks + j + 1) x) → g y w = y w) ∧
        (∀ x ∈ P, ∀ y : Wire L q K → Bool,
          (h : t + 1 < L ⟨j, hj⟩) → val x y = (y (cw scr (Ks + j) x) ||
            y (cw scr (Ks + j + 1) (Function.update x ⟨j, hj⟩ ⟨t + 1, h⟩)))) ∧
        (∀ x ∈ P, ∀ y : Wire L q K → Bool,
          ¬ t + 1 < L ⟨j, hj⟩ → val x y = y (cw scr (Ks + j) x)) := by
      have hlen : P.length ≤ Fintype.card (Site L) := by
        rw [hP, Finset.length_toList]
        exact Finset.card_le_univ _
      by_cases h : t + 1 < L ⟨j, hj⟩
      · let nx : Site L → Site L := fun x => Function.update x ⟨j, hj⟩ ⟨t + 1, h⟩
        have nxj : ∀ x, (nx x ⟨j, hj⟩ : ℕ) = t + 1 := fun x => by simp [nx]
        have dist : ∀ x ∈ P, l1dist x (nx x) ≤ 1 := by
          intro x hx
          rw [memP] at hx
          unfold l1dist
          rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin D)]
          · rw [nxj, hx]
            omega
          · intro i _ hi
            simp [nx, Function.update_of_ne hi]
          · simp
        have ne1 : ∀ x ∈ P, (cw scr (Ks + j) x : Wire L q K) ≠ cw scr (Ks + j + 1) (nx x) :=
          fun x _ => ne3 _ _
        have ne2 : ∀ x ∈ P,
            (cw scr (Ks + j + 1) (nx x) : Wire L q K) ≠ cw scr (Ks + j + 1) x := by
          intro x hx hc
          have := congrArg (fun z : Site L => (z ⟨j, hj⟩ : ℕ)) (cw_inj scr hsc hn1 hn1 hc).2
          simp only [nxj, (memP x).1 hx] at this
          omega
        let c : Site L → Circuit (Wire L q K) := fun x =>
          if hx : x ∈ P then
            seq (orGates (cw scr (Ks + j) x) (cw scr (Ks + j + 1) (nx x)) (cw scr (Ks + j + 1) x)
              (ne1 x hx) (ne2 x hx) (ne3 x x))
          else []
        obtain ⟨C, g, hG, hdC, hsC, hmC, g1, g2⟩ :=
          par P (Finset.nodup_toList _) (fun x => {x, nx x})
            (fun x hx x' hx' hne => by
              have a : (x ⟨j, hj⟩ : ℕ) = t := (memP x).1 hx
              have a' : (x' ⟨j, hj⟩ : ℕ) = t := (memP x').1 hx'
              have n1 : x ≠ nx x' := fun e => by
                have := congrArg (fun z : Site L => (z ⟨j, hj⟩ : ℕ)) e
                simp only [nxj, a] at this
                omega
              have n2 : nx x ≠ x' := fun e => by
                have := congrArg (fun z : Site L => (z ⟨j, hj⟩ : ℕ)) e
                simp only [nxj, a'] at this
                omega
              have n3 : nx x ≠ nx x' := fun e => by
                refine hne (funext fun i => ?_)
                by_cases hi : i = ⟨j, hj⟩
                · rw [hi]
                  exact Fin.ext (a.trans a'.symm)
                · have := congrFun e i
                  simpa [nx, Function.update_of_ne hi] using this
              rw [Set.disjoint_left]
              intro z hz hz'
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz hz'
              rcases hz with rfl | rfl <;> rcases hz' with h1 | h1
              · exact hne h1
              · exact n1 h1
              · exact n2 h1
              · exact n3 h1) c
            (fun x hx => by
              simp only [c, dif_pos hx]
              exact good_seq x (nx x) _ (gl_or x (nx x) (dist x hx) _ _ _ _ _ _
                (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)))
            19 19 (fun x hx => by simp only [c, dif_pos hx, seq_depth, orGates_length, le_refl])
            (fun x hx => by simp only [c, dif_pos hx, seq_size, orGates_length, le_refl])
            (fun x => cw scr (Ks + j + 1) x) (fun x x' e => (cw_inj scr hsc hn1 hn1 e).2)
            (fun x y => y (cw scr (Ks + j) x) || y (cw scr (Ks + j + 1) (nx x)))
            (fun x hx x' hx' y b => by
              have a2 : (cw scr (Ks + j + 1) (nx x) : Wire L q K) ≠ cw scr (Ks + j + 1) x' := by
                intro e
                have := congrArg (fun z : Site L => (z ⟨j, hj⟩ : ℕ)) (cw_inj scr hsc hn1 hn1 e).2
                simp only [nxj, (memP x').1 hx'] at this
                omega
              rw [Function.update_of_ne (ne3 _ _), Function.update_of_ne a2])
            (fun x hx => by
              simp only [c, dif_pos hx]
              exact mono_or _ _ _ (ne1 x hx) (ne2 x hx) (ne3 x x))
        refine ⟨g, fun x y => y (cw scr (Ks + j) x) || y (cw scr (Ks + j + 1) (nx x)),
          ⟨C, hG.1, hdC, ?_, hmC⟩, g1, g2, fun x _ y _ => rfl, fun x _ y h' => absurd h h'⟩
        refine hsC.trans ?_
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ hlen
      · let c : Site L → Circuit (Wire L q K) := fun x =>
          seq [.two (cw scr (Ks + j) x) (cw scr (Ks + j + 1) x) (ne3 x x) cnot]
        obtain ⟨C, g, hG, hdC, hsC, hmC, g1, g2⟩ :=
          par P (Finset.nodup_toList _) (fun x => {x})
            (fun x _ x' _ h => Set.disjoint_singleton.2 h) c
            (fun x _ => by
              have := good_seq (L := L) x x
                [.two (cw scr (Ks + j) x) (cw scr (Ks + j + 1) x) (ne3 x x) cnot]
                (fun g hg => by
                  rw [List.mem_singleton.1 hg]
                  exact gl_two x x (by rw [l1dist_self']; omega) _ _ _ (Or.inl rfl) (Or.inl rfl))
              simpa [c] using this)
            19 19 (fun x _ => by simp [c, seq_depth]) (fun x _ => by simp [c, seq_size])
            (fun x => cw scr (Ks + j + 1) x) (fun x x' e => (cw_inj scr hsc hn1 hn1 e).2)
            (fun x y => y (cw scr (Ks + j) x))
            (fun x _ x' _ y b => Function.update_of_ne (ne3 _ _) _ _)
            (fun x _ => by
              have e : Circuit.matrix (c x) =
                  (Gate.two (cw scr (Ks + j) x) (cw scr (Ks + j + 1) x) (ne3 x x) cnot).matrix := by
                show gmat [_] = _
                rw [gmat_cons, gmat_nil, one_mul]
              rw [e]
              exact mono_cnot _ _ _)
        refine ⟨g, fun x y => y (cw scr (Ks + j) x), ⟨C, hG.1, hdC, ?_, hmC⟩, g1, g2,
          fun x _ y h' => absurd h' h, fun x _ y _ => rfl⟩
        refine hsC.trans ?_
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ hlen
    obtain ⟨g, val, hg, g1, g2, v1, v2⟩ := key
    refine ⟨g ∘ f, ?_, fun y0 y hy => ?_⟩
    · have := Step.comp hf hg
      rwa [← Nat.mul_succ, ← Nat.mul_succ] at this
    obtain ⟨s1, s2⟩ := hspec y0 y hy
    have hout : ∀ w : Wire L q K, (∀ x ∈ P, w ≠ cw scr (Ks + j + 1) x) → g (f y) w = f y w :=
      fun w hw => g2 (f y) w hw
    refine ⟨fun n hn x => ?_, fun w hw => ?_⟩
    swap
    · show g (f y) w = y w
      rw [hout w fun x _ => hw _ x, s2 w hw]
    show g (f y) (cw scr n x) = _
    by_cases hnn : n = Ks + j + 1
    swap
    · rw [if_neg hnn, hout _ fun x' _ e => hnn (cw_inj scr hsc hn hn1 e).1, s1 n hn, if_neg hnn]
    subst hnn
    rw [if_pos rfl]
    by_cases hx : x ∈ P
    swap
    · have hxt : (x ⟨j, hj⟩ : ℕ) ≠ t := fun e => hx ((memP x).2 e)
      rw [hout _ fun x' hx' e => hx (by rw [(cw_inj scr hsc hn1 hn1 e).2]; exact hx'), s1 _ hn1,
        if_pos rfl]
      exact if_congr (by omega) rfl rfl
    have hxt : (x ⟨j, hj⟩ : ℕ) = t := (memP x).1 hx
    have h0 : f y (cw scr (Ks + j + 1) x) = false := by
      rw [s1 _ hn1, if_pos rfl, if_neg (by omega)]
    have hlow : ∀ x' : Site L, f y (cw scr (Ks + j) x') = acc sig y0 (Ks + j) x' := by
      intro x'
      rw [s1 _ hn0, if_neg (by omega), hy.1 _ hn0, if_pos le_rfl]
    rw [g1 (f y) x hx, h0, Bool.false_xor, if_pos (by omega)]
    rw [acc_line sig y0 j hj]
    by_cases h : t + 1 < L ⟨j, hj⟩
    · set x1 := Function.update x ⟨j, hj⟩ ⟨t + 1, h⟩ with hx1
      have x1j : (x1 ⟨j, hj⟩ : ℕ) = t + 1 := by simp [hx1]
      have hnext : f y (cw scr (Ks + j + 1) x1) = acc sig y0 (Ks + j + 1) x1 := by
        rw [s1 _ hn1, if_pos rfl, if_pos (by omega)]
      rw [v1 x hx (f y) h, hlow, ← hx1, hnext, acc_line sig y0 j hj x1, Bool.eq_iff_iff,
        Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]
      constructor
      · rintro (a | ⟨x2, b1, b2, b3⟩)
        · exact ⟨x, fun _ _ => rfl, le_refl _, a⟩
        · refine ⟨x2, fun i hi => ?_, ?_, b3⟩
          · rw [b1 i hi, hx1, Function.update_of_ne hi]
          · rw [Fin.le_def] at b2 ⊢
            omega
      · rintro ⟨x2, b1, b2, b3⟩
        rw [Fin.le_def] at b2
        rcases Nat.lt_or_ge t (x2 ⟨j, hj⟩ : ℕ) with c | c
        · refine Or.inr ⟨x2, fun i hi => ?_, ?_, b3⟩
          · rw [b1 i hi, hx1, Function.update_of_ne hi]
          · rw [Fin.le_def]
            omega
        · refine Or.inl ?_
          have : x2 = x := by
            funext i
            by_cases hi : i = ⟨j, hj⟩
            · rw [hi]
              exact Fin.ext (by omega)
            · exact b1 i hi
          rwa [this] at b3
    · rw [v2 x hx (f y) h, hlow, Bool.eq_iff_iff, decide_eq_true_iff]
      constructor
      · intro a
        exact ⟨x, fun _ _ => rfl, le_refl _, a⟩
      · rintro ⟨x2, b1, b2, b3⟩
        rw [Fin.le_def] at b2
        have : x2 = x := by
          funext i
          by_cases hi : i = ⟨j, hj⟩
          · rw [hi]
            have := (x2 ⟨j, hj⟩).isLt
            exact Fin.ext (by omega)
          · exact b1 i hi
        rwa [this] at b3

include hsc hdj in
/-- All accumulators up to `n` can be computed. -/
lemma compute (M : ℕ) (hM : ∀ j, L j ≤ M) :
    ∀ n, n ≤ Ks + D →
    ∃ f : (Wire L q K → Bool) → _,
      Step (19 * (Ks + D * M)) (19 * Fintype.card (Site L) * (Ks + D * M)) f ∧
      ∀ y0, (∀ m x, y0 (cw scr m x) = false) → Done sig scr y0 n (f y0) := by
  have weaken : ∀ {d s d' s' : ℕ} {f : (Wire L q K → Bool) → _}, Step d s f → d ≤ d' → s ≤ s' →
      Step d' s' f := by
    rintro d s d' s' f ⟨C, a, b, c, e⟩ h1 h2
    exact ⟨C, a, b.trans h1, c.trans h2, e⟩
  have main : ∀ n, n ≤ Ks + D → ∃ f : (Wire L q K → Bool) → _,
      Step (19 * (min n Ks + (n - Ks) * M))
        (19 * Fintype.card (Site L) * (min n Ks + (n - Ks) * M)) f ∧
      ∀ y0, (∀ m x, y0 (cw scr m x) = false) → Done sig scr y0 n (f y0) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨id, weaken Step.id (Nat.zero_le _) (Nat.zero_le _), fun y0 h0 => ⟨?_, fun _ _ => rfl⟩⟩
      intro m _ x
      rw [id, h0]
      split_ifs with h
      · rw [Nat.le_zero.1 h]; rfl
      · rfl
    | succ n ih =>
      intro hn
      obtain ⟨f, hf, hspec⟩ := ih (by omega)
      by_cases hk : n < Ks
      · obtain ⟨g, hg, gspec⟩ := local_stage (q := q) (L := L) sig scr hsc hdj n hk
        refine ⟨g ∘ f, ?_, fun y0 h0 => gspec y0 _ (hspec y0 h0)⟩
        have e : min (n + 1) Ks + (n + 1 - Ks) * M = (min n Ks + (n - Ks) * M) + 1 := by
          have e1 : min (n + 1) Ks = min n Ks + 1 := by omega
          have e2 : n + 1 - Ks = 0 := by omega
          have e3 : n - Ks = 0 := by omega
          rw [e1, e2, e3]
          omega
        rw [e]
        exact weaken (Step.comp hf hg) (by rw [Nat.mul_succ]) (by rw [Nat.mul_succ])
      · set j := n - Ks with hj'
        have hj : j < D := by omega
        have hnj : n = Ks + j := by omega
        obtain ⟨g, hg, gspec⟩ := line_stage (q := q) (L := L) sig scr hsc j hj (L ⟨j, hj⟩) le_rfl
        refine ⟨g ∘ f, ?_, fun y0 h0 => ?_⟩
        · have e : min (n + 1) Ks + (n + 1 - Ks) * M = (min n Ks + j * M) + M := by
            have e1 : min (n + 1) Ks = min n Ks := by omega
            have e2 : n + 1 - Ks = j + 1 := by omega
            rw [e1, e2, Nat.succ_mul, add_assoc]
          rw [e]
          refine weaken (Step.comp hf hg) ?_ ?_
          · rw [Nat.mul_add 19 (min n Ks + j * M) M]
            exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hM _)) _
          · rw [Nat.mul_add _ (min n Ks + j * M) M]
            exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hM _)) _
        have hy := hspec y0 h0
        rw [hnj] at hy
        obtain ⟨s1, s2⟩ := gspec y0 _ hy
        refine ⟨fun m hm x => ?_, fun w hw => ?_⟩
        · show g (f y0) (cw scr m x) = _
          rw [s1 m hm x]
          by_cases h : m = Ks + j + 1
          · rw [if_pos h, if_pos (by omega), if_pos (by omega)]
          · rw [if_neg h, hy.1 m hm]
            exact if_congr (by omega) rfl rfl
        · show g (f y0) w = _
          rw [s2 w hw, hy.2 w hw]
  intro n hn
  obtain ⟨f, hf, h⟩ := main n hn
  have hle : min n Ks + (n - Ks) * M ≤ Ks + D * M :=
    Nat.add_le_add (min_le_right _ _) (Nat.mul_le_mul_right _ (by omega))
  exact ⟨f, weaken hf (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_left _ hle), h⟩

include hsc hdj hL in
/-- A nearest-neighbour circuit for `±(2|0⟩⟨0| − I)` on the signal qubits, valid on inputs whose
accumulator qubits are zero. -/
theorem reflection (M : ℕ) (hM : ∀ j, L j ≤ M) (s : ℂ) (hs : star s * s = 1) :
    ∃ V : Circuit (Wire L q K), IsNN V ∧ Circuit.depth V ≤ 2 * (19 * (Ks + D * M)) + 1 ∧
      Circuit.size V ≤ 2 * (19 * Fintype.card (Site L) * (Ks + D * M)) + 1 ∧
      ∀ x y : Wire L q K → Bool, (∀ site m, y (Sum.inr (site, scr m)) = false) →
        Circuit.matrix V x y =
          if x = y then (if ∀ site k, y (Sum.inr (site, sig k)) = false then s else -s) else 0 := by
  classical
  obtain ⟨f, ⟨C, hnn, hd, hsz, hmono⟩, hspec⟩ :=
    compute (q := q) (L := L) sig scr hsc hdj M hM (Ks + D) le_rfl
  let x0 : Site L := fun j => ⟨0, hL j⟩
  let r : Wire L q K := cw scr (Ks + D) x0
  let d : Bool → ℂ := fun b => if b then -s else s
  have hd' : ∀ b, star (d b) * d b = 1 := by
    intro b
    cases b
    · exact hs
    · simp only [d, if_true, star_neg, neg_mul_neg]; exact hs
  let g : Gate (Wire L q K) := .one r (diagU d hd')
  have hg : IsNN (seq [g]) := by
    intro l hl h hh
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hl
    rw [List.mem_singleton.1 hg0] at hh
    rw [List.mem_singleton.1 hh]
    trivial
  refine ⟨C ++ seq [g] ++ adjC C, nn_append (nn_append hnn hg) (adj_nn C hnn), ?_, ?_, ?_⟩
  · rw [depth_append, depth_append, adjC_depth, seq_depth, List.length_singleton]
    omega
  · rw [size_append, size_append, adjC_size, seq_size, List.length_singleton]
    omega
  intro x y hy
  have hmat : Circuit.matrix (C ++ seq [g] ++ adjC C) =
      (Circuit.matrix C)ᴴ * (g.matrix * Circuit.matrix C) := by
    rw [circ_append, circ_append, adjC_matrix C (nn_std C hnn)]
    show _ * (gmat [g] * _) = _
    rw [gmat_cons, gmat_nil, one_mul]
  have hZC := hmono.mul (mono_diag r d hd')
  have inj : ∀ a b, f a = f b → a = b := by
    intro a b hab
    by_contra hne
    have hu := (Unitary.mem_iff.1 (circ_unitary C (nn_std C hnn))).1
    have := congrFun (congrFun hu a) b
    rw [Matrix.one_apply_ne hne, Matrix.mul_apply, Finset.sum_eq_single (f a)] at this
    · rw [Matrix.star_apply, hmono, hmono, if_pos rfl, if_pos hab, star_one, one_mul] at this
      exact one_ne_zero this
    · intro z _ hz
      rw [Matrix.star_apply, hmono, if_neg hz, star_zero, zero_mul]
    · simp
  rw [hmat, Matrix.mul_apply, Finset.sum_eq_single (f x)]
  swap
  · intro z _ hz
    rw [Matrix.conjTranspose_apply, hmono, if_neg hz, star_zero, zero_mul]
  swap
  · simp
  rw [Matrix.conjTranspose_apply, hmono, if_pos rfl, star_one, one_mul, hZC]
  have hroot : f y r = acc sig y (Ks + D) x0 := by
    have := (hspec y fun m x => hy _ _).1 (Ks + D) (Nat.lt_succ_self _) x0
    rwa [if_pos le_rfl] at this
  have hval : acc sig y (Ks + D) x0 = true ↔ ¬ ∀ site k, y (Sum.inr (site, sig k)) = false := by
    rw [acc_all sig y D le_rfl]
    constructor
    · rintro ⟨x', _, _, h⟩ hall
      obtain ⟨k, _, hk⟩ := (acc_local sig y Ks le_rfl x').1 h
      rw [sw, hall] at hk
      exact Bool.false_ne_true hk
    · intro h
      push Not at h
      obtain ⟨site, k, hk⟩ := h
      refine ⟨site, fun i hi => absurd i.isLt (not_lt.2 hi), fun i _ => ?_, ?_⟩
      · exact Fin.le_def.2 (Nat.zero_le _)
      · exact (acc_local sig y Ks le_rfl site).2 ⟨k, k.isLt, Bool.eq_true_of_not_eq_false hk⟩
  by_cases hxy : x = y
  · subst hxy
    simp only [if_true, id_eq, Function.comp_apply, mul_one]
    show d (f x r) = _
    rw [hroot]
    by_cases hz : ∀ site k, x (Sum.inr (site, sig k)) = false
    · rw [if_pos hz]
      have : acc sig x (Ks + D) x0 = false :=
        Bool.eq_false_iff.2 fun h => hval.1 h hz
      rw [this]; rfl
    · rw [if_neg hz, hval.2 hz]; rfl
  · have : f x ≠ f y := fun h => hxy (inj _ _ h)
    rw [if_neg (by simpa using this), if_neg hxy]

end Refl

end Lattice

end OptLocalHamSim.Dev.T5
end

section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace OptLocalHamSim.Dev.Ctl

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T5 OptLocalHamSim.Dev.T16

variable {D q K : ℕ} {L : Fin D → ℕ}
variable {I : Type} [Fintype I] [DecidableEq I]

/-! ### Lifting a map on a family of wires to all wires -/

open Classical in
/-- Apply `F` to the wires `Φ i`, leaving all others unchanged. -/
noncomputable def ext (Φ : I → Wire L q K) (F : (I → Bool) → (I → Bool))
    (y : Wire L q K → Bool) : Wire L q K → Bool :=
  fun w => if h : ∃ i, Φ i = w then F (fun i => y (Φ i)) h.choose else y w

variable (Φ : I → Wire L q K)

lemma ext_img (hΦ : Function.Injective Φ) (F : (I → Bool) → (I → Bool)) (y : Wire L q K → Bool)
    (i : I) : ext Φ F y (Φ i) = F (fun i => y (Φ i)) i := by
  have h : ∃ j, Φ j = Φ i := ⟨i, rfl⟩
  unfold ext
  rw [dif_pos h, hΦ h.choose_spec]

lemma ext_off (F : (I → Bool) → (I → Bool)) (y : Wire L q K → Bool) (w : Wire L q K)
    (hw : ∀ i, Φ i ≠ w) : ext Φ F y w = y w := by
  unfold ext
  rw [dif_neg]
  rintro ⟨i, hi⟩
  exact hw i hi

lemma ext_comp_Φ (hΦ : Function.Injective Φ) (F : (I → Bool) → (I → Bool))
    (y : Wire L q K → Bool) : (fun i => ext Φ F y (Φ i)) = F (fun i => y (Φ i)) :=
  funext fun i => ext_img Φ hΦ F y i

lemma ext_ext (hΦ : Function.Injective Φ) (F G : (I → Bool) → (I → Bool))
    (y : Wire L q K → Bool) : ext Φ G (ext Φ F y) = ext Φ (G ∘ F) y := by
  funext w
  by_cases h : ∃ i, Φ i = w
  · obtain ⟨i, rfl⟩ := h
    rw [ext_img Φ hΦ, ext_img Φ hΦ, ext_comp_Φ Φ hΦ]
    rfl
  · push Not at h
    rw [ext_off Φ _ _ _ h, ext_off Φ _ _ _ h, ext_off Φ _ _ _ h]

lemma ext_id (hΦ : Function.Injective Φ) (y : Wire L q K → Bool) : ext Φ id y = y := by
  funext w
  by_cases h : ∃ i, Φ i = w
  · obtain ⟨i, rfl⟩ := h
    rw [ext_img Φ hΦ]; rfl
  · push Not at h
    rw [ext_off Φ _ _ _ h]

/-! ### Programs -/

/-- All gates of the circuit act on wires `Φ i` with `i ∈ W`. -/
def Supp (W : Set I) (C : Circuit (Wire L q K)) : Prop :=
  ∀ l ∈ C, ∀ g ∈ l.gates, ∀ w ∈ g.support, w ∈ Φ '' W

/-- A nearest-neighbour circuit of depth at most `d`, acting on the wires `Φ '' W`, which maps the
basis state `s` of the family `Φ` to `F s` with the phase `φ s`. -/
structure Run (W : Set I) (d : ℕ) (F : (I → Bool) → (I → Bool)) (φ : (I → Bool) → ℂ) : Prop where
  circ : ∃ C : Circuit (Wire L q K), IsNN C ∧ Supp Φ W C ∧ Circuit.depth C ≤ d ∧
    Mono (Circuit.matrix C) (ext Φ F) (fun y => φ (fun i => y (Φ i)))
  keep : ∀ s i, i ∉ W → F s i = s i
  loc : ∀ s s' : I → Bool, (∀ i ∈ W, s i = s' i) → (∀ i ∈ W, F s i = F s' i) ∧ φ s = φ s'

variable {Φ}

lemma Run.congr {W : Set I} {d : ℕ} {F G : (I → Bool) → (I → Bool)} {φ ψ : (I → Bool) → ℂ}
    (h : Run Φ W d F φ) (hF : ∀ s, F s = G s) (hφ : ∀ s, φ s = ψ s) : Run Φ W d G ψ := by
  have e1 : F = G := funext hF
  have e2 : φ = ψ := funext hφ
  subst e1 e2
  exact h

lemma Run.mono {W W' : Set I} {d d' : ℕ} {F : (I → Bool) → (I → Bool)} {φ : (I → Bool) → ℂ}
    (h : Run Φ W d F φ) (hW : W ⊆ W') (hd : d ≤ d') : Run Φ W' d' F φ := by
  obtain ⟨⟨C, h1, h2, h3, h4⟩, hk, hl⟩ := h
  refine ⟨⟨C, h1, fun l hl g hg w hw => Set.image_mono hW (h2 l hl g hg w hw),
    h3.trans hd, h4⟩, fun s i hi => hk s i fun h => hi (hW h), fun s s' he => ?_⟩
  obtain ⟨a, b⟩ := hl s s' fun i hi => he i (hW hi)
  refine ⟨fun i hi => ?_, b⟩
  by_cases hiW : i ∈ W
  · exact a i hiW
  · rw [hk s i hiW, hk s' i hiW]; exact he i hi

lemma Run.id (hΦ : Function.Injective Φ) (W : Set I) (d : ℕ) : Run Φ W d id (fun _ => 1) := by
  refine ⟨⟨[], fun l hl => by simp at hl, fun l hl => by simp at hl, Nat.zero_le _, ?_⟩,
    fun _ _ _ => rfl, fun _ _ h => ⟨h, rfl⟩⟩
  exact Mono.one.congr (fun y => (ext_id Φ hΦ y).symm) (fun _ => rfl)

lemma Run.comp (hΦ : Function.Injective Φ) {W : Set I} {d d' : ℕ}
    {F G : (I → Bool) → (I → Bool)} {φ ψ : (I → Bool) → ℂ}
    (hf : Run Φ W d F φ) (hg : Run Φ W d' G ψ) :
    Run Φ W (d + d') (G ∘ F) (fun s => ψ (F s) * φ s) := by
  obtain ⟨⟨a, a1, a2, a3, a4⟩, ak, al⟩ := hf
  obtain ⟨⟨b, b1, b2, b3, b4⟩, bk, bl⟩ := hg
  refine ⟨⟨a ++ b, nn_append a1 b1, ?_, ?_, ?_⟩, fun s i hi => ?_, fun s s' he => ?_⟩
  · intro l hl
    rcases List.mem_append.1 hl with h | h
    · exact a2 l h
    · exact b2 l h
  · rw [depth_append]; omega
  · rw [circ_append]
    refine (a4.mul b4).congr (fun y => ?_) (fun y => ?_)
    · exact ext_ext Φ hΦ F G y
    · simp only [ext_comp_Φ Φ hΦ]
  · exact (bk _ i hi).trans (ak s i hi)
  · obtain ⟨x1, y1⟩ := al s s' he
    obtain ⟨x2, y2⟩ := bl _ _ x1
    exact ⟨x2, by simp only [y1, y2]⟩

/-- Classical programs: no phase. -/
abbrev Cl (Φ : I → Wire L q K) (W : Set I) (d : ℕ) (F : (I → Bool) → (I → Bool)) : Prop :=
  Run Φ W d F (fun _ => 1)

lemma Cl.comp (hΦ : Function.Injective Φ) {W : Set I} {d d' : ℕ}
    {F G : (I → Bool) → (I → Bool)} (hf : Cl Φ W d F) (hg : Cl Φ W d' G) :
    Cl Φ W (d + d') (G ∘ F) :=
  (Run.comp hΦ hf hg).congr (fun _ => rfl) (fun _ => by simp)

/-- Composition of a list of programs, the head first. -/
def runList {α : Type} (F : α → (I → Bool) → (I → Bool)) : List α → (I → Bool) → (I → Bool)
  | [], s => s
  | a :: l, s => runList F l (F a s)

lemma runList_append {α : Type} (F : α → (I → Bool) → (I → Bool)) (l l' : List α)
    (s : I → Bool) : runList F (l ++ l') s = runList F l' (runList F l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => exact ih _

lemma Cl.list (hΦ : Function.Injective Φ) {W : Set I} {α : Type}
    (F : α → (I → Bool) → (I → Bool)) (d : α → ℕ) :
    ∀ l : List α, (∀ a ∈ l, Cl Φ W (d a) (F a)) → Cl Φ W (l.map d).sum (runList F l) := by
  intro l
  induction l with
  | nil => intro _; exact Run.id hΦ W _
  | cons a l ih =>
    intro h
    rw [List.map_cons, List.sum_cons]
    exact Cl.comp hΦ (h a List.mem_cons_self)
      (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

lemma Cl.list' (hΦ : Function.Injective Φ) {W : Set I} {α : Type}
    (F : α → (I → Bool) → (I → Bool)) (d : ℕ) (l : List α) (h : ∀ a ∈ l, Cl Φ W d (F a)) :
    Cl Φ W (l.length * d) (runList F l) := by
  have := Cl.list hΦ F (fun _ => d) l h
  rwa [List.map_const', List.sum_replicate, smul_eq_mul] at this

/-! ### Parallel composition -/

open Classical in
/-- Run independent programs side by side. -/
noncomputable def parF {α : Type} (P : Finset α) (W : α → Set I)
    (F : α → (I → Bool) → (I → Bool)) (s : I → Bool) : I → Bool :=
  fun i => if h : ∃ a ∈ P, i ∈ W a then F h.choose s i else s i

lemma parF_mem {α : Type} {P : Finset α} {W : α → Set I} {F : α → (I → Bool) → (I → Bool)}
    (hdis : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint (W a) (W b)) {a : α} (ha : a ∈ P)
    (s : I → Bool) {i : I} (hi : i ∈ W a) : parF P W F s i = F a s i := by
  have h : ∃ b ∈ P, i ∈ W b := ⟨a, ha, hi⟩
  unfold parF
  rw [dif_pos h]
  have : h.choose = a := by
    by_contra hne
    exact Set.disjoint_left.1 (hdis _ h.choose_spec.1 a ha hne) h.choose_spec.2 hi
  rw [this]

lemma parF_off {α : Type} {P : Finset α} {W : α → Set I} {F : α → (I → Bool) → (I → Bool)}
    (s : I → Bool) {i : I} (hi : ∀ a ∈ P, i ∉ W a) : parF P W F s i = s i := by
  unfold parF
  rw [dif_neg]
  rintro ⟨a, ha, h⟩
  exact hi a ha h

/-- Merge circuits on disjoint sets of wires. -/
lemma mergeW (a b : Circuit (Wire L q K)) (ha : IsNN a) (hb : IsNN b) (S T : Set (Wire L q K))
    (hST : Disjoint S T) (haS : ∀ l ∈ a, ∀ g ∈ l.gates, ∀ w ∈ g.support, w ∈ S)
    (hbT : ∀ l ∈ b, ∀ g ∈ l.gates, ∀ w ∈ g.support, w ∈ T) :
    ∃ c : Circuit (Wire L q K), IsNN c ∧
      (∀ l ∈ c, ∀ g ∈ l.gates, ∀ w ∈ g.support, w ∈ S ∪ T) ∧
      Circuit.depth c ≤ max (Circuit.depth a) (Circuit.depth b) ∧
      Circuit.matrix c = Circuit.matrix a * Circuit.matrix b := by
  induction a generalizing b with
  | nil =>
    exact ⟨b, hb, fun l hl g hg w hw => Or.inr (hbT l hl g hg w hw), le_max_right _ _,
      by simp [Circuit.matrix]⟩
  | cons l a ih =>
    cases b with
    | nil =>
      exact ⟨l :: a, ha, fun l' hl g hg w hw => Or.inl (haS l' hl g hg w hw), le_max_left _ _,
        by simp [Circuit.matrix]⟩
    | cons l' b =>
      obtain ⟨c, hc, hcS, hd, hm⟩ := ih b (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        (fun x hx => hb x (List.mem_cons_of_mem _ hx))
        (fun x hx => haS x (List.mem_cons_of_mem _ hx))
        (fun x hx => hbT x (List.mem_cons_of_mem _ hx))
      have dis : ∀ g ∈ l.gates, ∀ g' ∈ l'.gates, Disjoint g.support g'.support := by
        intro g hg g' hg'
        refine Finset.disjoint_left.2 fun w hw hw' => ?_
        exact Set.disjoint_left.1 hST (haS l List.mem_cons_self g hg w hw)
          (hbT l' List.mem_cons_self g' hg' w hw')
      let m : Layer (Wire L q K) :=
        ⟨l.gates ++ l'.gates, List.pairwise_append.2 ⟨l.disjoint, l'.disjoint, dis⟩⟩
      have hmm : m.matrix = l.matrix * l'.matrix := by simp [m, Layer.matrix]
      have hcomm : Commute (Circuit.matrix b) l.matrix := by
        have key : ∀ g' : Gate (Wire L q K), g'.IsStandard →
            (∀ w ∈ g'.support, w ∈ T) → Commute g'.matrix l.matrix := by
          intro g' hg's hg'T
          refine Commute.list_prod_right _ _ fun M hM => ?_
          obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hM
          refine gate_commute g' g hg's (nn_standard (ha l List.mem_cons_self g hg)) ?_
          refine Finset.disjoint_left.2 fun w hw hw' => ?_
          exact Set.disjoint_left.1 hST (haS l List.mem_cons_self g hg w hw') (hg'T w hw)
        have : ∀ c' : Circuit (Wire L q K), (∀ x ∈ c', x ∈ b) →
            Commute (Circuit.matrix c') l.matrix := by
          intro c'
          induction c' with
          | nil => intro _; exact Commute.one_left _
          | cons l'' c' ih' =>
            intro hsub
            have hmem : l'' ∈ l' :: b := List.mem_cons_of_mem _ (hsub _ List.mem_cons_self)
            have hl'' : Commute l''.matrix l.matrix := by
              refine Commute.list_prod_left _ _ fun M hM => ?_
              obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hM
              exact key g' (nn_standard (hb l'' hmem g' hg')) (hbT l'' hmem g' hg')
            simp only [Circuit.matrix]
            exact (ih' fun x hx => hsub x (List.mem_cons_of_mem _ hx)).mul_left hl''
        exact this b fun _ h => h
      refine ⟨m :: c, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · intro g hg
          rcases List.mem_append.1 hg with h | h
          · exact ha l List.mem_cons_self g h
          · exact hb l' List.mem_cons_self g h
        · exact hc x hx
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · intro g hg w hw
          rcases List.mem_append.1 hg with h | h
          · exact Or.inl (haS l List.mem_cons_self g h w hw)
          · exact Or.inr (hbT l' List.mem_cons_self g h w hw)
        · exact hcS x hx
      · simp only [Circuit.depth, List.length_cons] at hd ⊢
        omega
      · simp only [Circuit.matrix]
        rw [hm, hmm]
        simp only [mul_assoc]
        rw [← mul_assoc (Circuit.matrix b) l.matrix, hcomm.eq, mul_assoc]

lemma Run.par (hΦ : Function.Injective Φ) {α : Type} [DecidableEq α] (P : Finset α)
    (W : α → Set I) (F : α → (I → Bool) → (I → Bool)) (φ : α → (I → Bool) → ℂ) (d : ℕ)
    (hdis : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint (W a) (W b))
    (h : ∀ a ∈ P, Run Φ (W a) d (F a) (φ a)) :
    Run Φ (⋃ a ∈ P, W a) d (parF P W F) (fun s => ∏ a ∈ P, φ a s) := by
  induction P using Finset.induction_on with
  | empty =>
    refine (Run.id hΦ _ d).congr (fun s => ?_) (fun s => by simp)
    funext i
    rw [parF_off s (by simp)]
    rfl
  | insert a P haP ih =>
    have hdis' : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → Disjoint (W x) (W y) := fun x hx y hy =>
      hdis x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    have ih := ih hdis' fun x hx => h x (Finset.mem_insert_of_mem hx)
    have ha := h a (Finset.mem_insert_self _ _)
    obtain ⟨⟨ca, a1, a2, a3, a4⟩, ak, al⟩ := ha
    obtain ⟨⟨cp, p1, p2, p3, p4⟩, pk, pl⟩ := ih
    have haW : ∀ x ∈ P, Disjoint (W a) (W x) := fun x hx =>
      hdis a (Finset.mem_insert_self _ _) x (Finset.mem_insert_of_mem hx)
        fun e => haP (e ▸ hx)
    have hdisj : Disjoint (W a) (⋃ x ∈ P, W x) := by
      rw [Set.disjoint_iUnion₂_right]; exact haW
    obtain ⟨c, c1, c2, c3, c4⟩ := mergeW cp ca p1 a1 (Φ '' (⋃ x ∈ P, W x)) (Φ '' W a)
      ((Set.disjoint_image_iff hΦ).2 hdisj.symm) p2 a2
    have hU : (⋃ x ∈ insert a P, W x) = W a ∪ ⋃ x ∈ P, W x :=
      Finset.set_biUnion_insert _ _ _
    have hkey : ∀ s : I → Bool,
        parF (insert a P) W F s = parF P W F (F a s) := by
      intro s
      funext i
      by_cases hia : i ∈ W a
      · rw [parF_mem hdis (Finset.mem_insert_self _ _) s hia]
        rw [parF_off]
        exact fun x hx => Set.disjoint_left.1 (haW x hx) hia
      · by_cases hex : ∃ x ∈ P, i ∈ W x
        · obtain ⟨x, hx, hix⟩ := hex
          rw [parF_mem hdis (Finset.mem_insert_of_mem hx) s hix, parF_mem hdis' hx _ hix]
          have := (h x (Finset.mem_insert_of_mem hx)).loc (F a s) s fun j hj =>
            ak s j fun hja => Set.disjoint_left.1 (haW x hx) hja hj
          exact (this.1 i hix).symm
        · push Not at hex
          rw [parF_off, parF_off _ hex, ak s i hia]
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hia
          · exact hex x hx
    have hphase : ∀ s : I → Bool,
        (∏ x ∈ P, φ x (F a s)) = ∏ x ∈ P, φ x s := by
      intro s
      refine Finset.prod_congr rfl fun x hx => ?_
      exact ((h x (Finset.mem_insert_of_mem hx)).loc (F a s) s fun j hj =>
        ak s j fun hja => Set.disjoint_left.1 (haW x hx) hja hj).2
    refine ⟨⟨c, c1, ?_, c3.trans (max_le p3 a3), ?_⟩, ?_, ?_⟩
    · intro l hl g hg w hw
      rw [hU, Set.image_union, Set.union_comm]
      exact c2 l hl g hg w hw
    · rw [c4]
      refine (a4.mul p4).congr (fun y => ?_) (fun y => ?_)
      · show (ext Φ (parF P W F) ∘ ext Φ (F a)) y = _
        rw [Function.comp_apply, ext_ext Φ hΦ]
        congr 1
        funext s
        exact (hkey s).symm
      · rw [Finset.prod_insert haP, mul_comm (φ a _)]
        simp only [ext_comp_Φ Φ hΦ, hphase]
    · intro s i hi
      rw [parF_off]
      intro x hx hix
      exact hi (Set.mem_biUnion hx hix)
    · intro s s' he
      constructor
      · intro i hi
        obtain ⟨x, hx, hix⟩ := Set.mem_iUnion₂.1 hi
        rw [parF_mem hdis hx s hix, parF_mem hdis hx s' hix]
        exact ((h x hx).loc s s' fun j hj => he j (Set.mem_biUnion hx hj)).1 i hix
      · refine Finset.prod_congr rfl fun x hx => ?_
        exact ((h x hx).loc s s' fun j hj => he j (Set.mem_biUnion hx hj)).2

lemma Cl.par (hΦ : Function.Injective Φ) {α : Type} [DecidableEq α] (P : Finset α)
    (W : α → Set I) (F : α → (I → Bool) → (I → Bool)) (d : ℕ)
    (hdis : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint (W a) (W b))
    (h : ∀ a ∈ P, Cl Φ (W a) d (F a)) : Cl Φ (⋃ a ∈ P, W a) d (parF P W F) :=
  (Run.par hΦ P W F (fun _ _ => 1) d hdis h).congr (fun _ => rfl) (fun _ => by simp)

/-! ### Inverses -/

lemma Cl.inv (hΦ : Function.Injective Φ) {W : Set I} {d : ℕ} {F G : (I → Bool) → (I → Bool)}
    (h : Cl Φ W d F) (hGF : ∀ s, G (F s) = s) (hFG : ∀ s, F (G s) = s) : Cl Φ W d G := by
  obtain ⟨⟨C, h1, h2, h3, h4⟩, hk, hl⟩ := h
  have hkG : ∀ s i, i ∉ W → G s i = s i := by
    intro s i hi
    have := hk (G s) i hi
    rw [hFG] at this
    exact this.symm
  refine ⟨⟨adjC C, adj_nn C h1, ?_, (adjC_depth C).le.trans h3, ?_⟩, hkG, ?_⟩
  · intro l hl g hg w hw
    rw [adjC, List.mem_reverse, List.mem_map] at hl
    obtain ⟨l0, hl0, rfl⟩ := hl
    simp only [adjL, List.mem_reverse, List.mem_map] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    rw [adjG_support] at hw
    exact h2 l0 hl0 g0 hg0 w hw
  · intro x y
    rw [adjC_matrix C (nn_std C h1), Matrix.conjTranspose_apply, h4]
    have : (y = ext Φ F x) ↔ (x = ext Φ G y) := by
      constructor
      · rintro rfl
        rw [ext_ext Φ hΦ, show (G ∘ F) = _root_.id from funext hGF, ext_id Φ hΦ]
      · rintro rfl
        rw [ext_ext Φ hΦ, show (F ∘ G) = _root_.id from funext hFG, ext_id Φ hΦ]
    by_cases hxy : y = ext Φ F x
    · rw [if_pos hxy, if_pos (this.1 hxy), star_one]
    · rw [if_neg hxy, if_neg (fun h => hxy (this.2 h)), star_zero]
  · intro s s' he
    refine ⟨?_, rfl⟩
    -- `G s'` is obtained from `G s` by changing it outside `W`
    classical
    let t : I → Bool := fun i => if i ∈ W then G s i else s' i
    have h1' : ∀ i ∈ W, F t i = F (G s) i := (hl t (G s) fun i hi => by simp [t, hi]).1
    have h2' : F t = s' := by
      funext i
      by_cases hi : i ∈ W
      · rw [h1' i hi, hFG]; exact he i hi
      · rw [hk t i hi]; simp [t, hi]
    intro i hi
    rw [← h2', hGF]
    simp [t, hi]

/-! ### Elementary gates -/

/-- Adjacency of two members of the wire family. -/
def Adj (Φ : I → Wire L q K) (i j : I) : Prop := l1dist (wireSite (Φ i)) (wireSite (Φ j)) ≤ 1

/-- XOR a function of the other wires into the wire `i`. -/
def xorg (i : I) (g : (I → Bool) → Bool) (s : I → Bool) : I → Bool :=
  Function.update s i (xor (s i) (g s))

lemma xorg_apply (i : I) (g : (I → Bool) → Bool) (s : I → Bool) (j : I) :
    xorg i g s j = if j = i then xor (s i) (g s) else s j := by
  unfold xorg
  rw [Function.update_apply]

lemma ext_xorg (hΦ : Function.Injective Φ) (i : I) (g : (I → Bool) → Bool)
    (y : Wire L q K → Bool) :
    ext Φ (xorg i g) y = Function.update y (Φ i) (xor (y (Φ i)) (g fun j => y (Φ j))) := by
  funext w
  by_cases h : ∃ j, Φ j = w
  · obtain ⟨j, rfl⟩ := h
    rw [ext_img Φ hΦ, xorg_apply]
    by_cases hj : j = i
    · subst hj; simp
    · rw [if_neg hj, Function.update_of_ne (hΦ.ne hj)]
  · push Not at h
    rw [ext_off Φ _ _ _ h, Function.update_of_ne (fun e => h i e.symm)]

/-- Build a classical program from a gate sequence computing an XOR. -/
lemma Cl.ofGates (hΦ : Function.Injective Φ) {W : Set I} {d : ℕ} (i : I) (g : (I → Bool) → Bool)
    (gs : List (Gate (Wire L q K))) (hnn : ∀ gt ∈ gs, IsNNGate gt)
    (hsup : ∀ gt ∈ gs, ∀ w ∈ gt.support, w ∈ Φ '' W) (hlen : gs.length ≤ d)
    (hm : Mono (gmat gs) (fun y => Function.update y (Φ i)
      (xor (y (Φ i)) (g fun j => y (Φ j)))) (fun _ => 1))
    (hi : i ∈ W) (hg : ∀ s s' : I → Bool, (∀ j ∈ W, s j = s' j) → g s = g s') :
    Cl Φ W d (xorg i g) := by
  refine ⟨⟨seq gs, ?_, ?_, (seq_depth gs).le.trans hlen,
    hm.congr (fun y => (ext_xorg hΦ i g y).symm) (fun _ => rfl)⟩, ?_, ?_⟩
  · intro l hl gt hgt
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hl
    rw [List.mem_singleton.1 hgt]
    exact hnn g0 hg0
  · intro l hl gt hgt w hw
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hl
    rw [List.mem_singleton.1 hgt] at hw
    exact hsup g0 hg0 w hw
  · intro s j hj
    rw [xorg_apply, if_neg]
    rintro rfl
    exact hj hi
  · intro s s' he
    refine ⟨fun j hj => ?_, rfl⟩
    rw [xorg_apply, xorg_apply, he i hi, hg s s' he, he j hj]

lemma Cl.cnot (hΦ : Function.Injective Φ) {W : Set I} (c t : I) (hct : c ≠ t)
    (hadj : Adj Φ c t) (hc : c ∈ W) (ht : t ∈ W) :
    Cl Φ W 1 (xorg t fun s => s c) := by
  have hne : Φ c ≠ Φ t := hΦ.ne hct
  refine Cl.ofGates hΦ t _ [Gate.two (Φ c) (Φ t) hne OptLocalHamSim.cnot] ?_ ?_ le_rfl ?_ ht
    (fun s s' h => h c hc)
  · intro g hg
    rw [List.mem_singleton.1 hg]
    exact ⟨rfl, hadj⟩
  · intro g hg w hw
    rw [List.mem_singleton.1 hg] at hw
    simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    exacts [⟨c, hc, rfl⟩, ⟨t, ht, rfl⟩]
  · rw [gmat_cons, gmat_nil, one_mul]
    exact mono_cnot _ _ hne

lemma Cl.toff (hΦ : Function.Injective Φ) {W : Set I} (a b t : I) (hab : a ≠ b) (hbt : b ≠ t)
    (hat : a ≠ t) (h1 : Adj Φ a b) (h2 : Adj Φ b t) (ha : a ∈ W) (hb : b ∈ W) (ht : t ∈ W) :
    Cl Φ W 19 (xorg t fun s => s a && s b) := by
  refine Cl.ofGates hΦ t _ (toffGates (Φ a) (Φ b) (Φ t) (hΦ.ne hab) (hΦ.ne hbt)) ?_ ?_
    (by simp [toffGates, cczGates]) (mono_toff _ _ _ _ _ (hΦ.ne hat)) ht
    (fun s s' h => by rw [h a ha, h b hb])
  all_goals
    intro g hg
    simp only [toffGates, cczGates, gH, gT, gTi, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
  all_goals first
    | trivial
    | exact ⟨rfl, h1⟩
    | exact ⟨rfl, h2⟩
    | (intro w hw
       simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton] at hw
       rcases hw with rfl | rfl
       all_goals first
         | exact ⟨a, ha, rfl⟩
         | exact ⟨b, hb, rfl⟩
         | exact ⟨t, ht, rfl⟩)
    | (intro w hw
       simp only [Gate.support, Finset.mem_singleton] at hw
       subst hw
       first
         | exact ⟨a, ha, rfl⟩
         | exact ⟨b, hb, rfl⟩
         | exact ⟨t, ht, rfl⟩)

def xmat : Matrix Bool Bool ℂ := Matrix.of fun a b => if a = !b then 1 else 0

def xU : Matrix.unitaryGroup Bool ℂ :=
  ⟨xmat, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_bool]
    cases a <;> cases b <;> simp [xmat, Matrix.star_apply]⟩

lemma mono_x (t : Wire L q K) :
    Mono (Gate.one t xU).matrix (fun y => Function.update y t (!y t)) (fun _ => 1) := by
  intro x y
  rw [one_apply']
  show (if _ then xmat (x t) (y t) else 0) = _
  unfold xmat
  rw [Matrix.of_apply, ← ite_and]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h1, h2⟩
    funext v
    dsimp only
    by_cases hv : v = t
    · subst hv; rw [Function.update_self]; exact h2
    · rw [Function.update_of_ne hv]; exact h1 v hv
  · rintro rfl
    dsimp only
    exact ⟨fun v hv => Function.update_of_ne hv _ _, Function.update_self _ _ _⟩

lemma Cl.notg (hΦ : Function.Injective Φ) {W : Set I} (t : I) (ht : t ∈ W) :
    Cl Φ W 1 (xorg t fun _ => true) := by
  refine Cl.ofGates hΦ t _ [Gate.one (Φ t) xU] ?_ ?_ le_rfl ?_ ht (fun _ _ _ => rfl)
  · intro g hg
    rw [List.mem_singleton.1 hg]; trivial
  · intro g hg w hw
    rw [List.mem_singleton.1 hg] at hw
    simp only [Gate.support, Finset.mem_singleton] at hw
    exact ⟨t, ht, hw.symm⟩
  · rw [gmat_cons, gmat_nil, one_mul]
    exact (mono_x (Φ t)).congr (fun y => by rw [Bool.xor_true]) (fun _ => rfl)

/-- A one-qubit diagonal gate. -/
lemma Run.diag (hΦ : Function.Injective Φ) {W : Set I} (t : I) (ht : t ∈ W) (c : Bool → ℂ)
    (hc : ∀ b, star (c b) * c b = 1) : Run Φ W 1 _root_.id (fun s => c (s t)) := by
  have hgm : gmat [Gate.one (Φ t) (diagU c hc)] = (Gate.one (Φ t) (diagU c hc)).matrix := by
    rw [gmat_cons, gmat_nil, one_mul]
  refine ⟨⟨seq [Gate.one (Φ t) (diagU c hc)], ?_, ?_, by simp [seq, Circuit.depth], ?_⟩,
    fun _ _ _ => rfl, fun s s' he => ⟨he, by simp only [he t ht]⟩⟩
  · intro l hl g hg
    simp only [seq, List.map_cons, List.map_nil, List.mem_singleton] at hl
    subst hl
    rw [List.mem_singleton.1 hg]; trivial
  · intro l hl g hg w hw
    simp only [seq, List.map_cons, List.map_nil, List.mem_singleton] at hl
    subst hl
    rw [List.mem_singleton.1 hg] at hw
    simp only [Gate.support, Finset.mem_singleton] at hw
    exact ⟨t, ht, hw.symm⟩
  · show Mono (gmat _) _ _
    rw [hgm]
    exact (mono_diag (Φ t) c hc).congr (fun y => (ext_id Φ hΦ y).symm) (fun _ => rfl)

/-- Swap two adjacent wires. -/
lemma Cl.swap (hΦ : Function.Injective Φ) {W : Set I} (a b : I) (hab : a ≠ b)
    (h1 : Adj Φ a b) (h2 : Adj Φ b a) (ha : a ∈ W) (hb : b ∈ W) :
    Cl Φ W 3 (fun s => s ∘ Equiv.swap a b) := by
  have c1 := Cl.cnot hΦ a b hab h1 ha hb
  have c2 := Cl.cnot hΦ b a hab.symm h2 hb ha
  refine (Cl.comp hΦ (Cl.comp hΦ c1 c2) c1).congr (fun s => ?_) (fun _ => rfl)
  funext i
  simp only [Function.comp_apply, xorg_apply, if_neg hab, if_neg hab.symm, if_true]
  by_cases hia : i = a
  · subst hia
    simp only [if_neg hab, if_true, Equiv.swap_apply_left]
    cases s i <;> cases s b <;> rfl
  · by_cases hib : i = b
    · subst hib
      simp only [if_true, if_neg hab.symm, Equiv.swap_apply_right]
      cases s a <;> cases s i <;> rfl
    · simp only [if_neg hia, if_neg hib, Equiv.swap_apply_of_ne_of_ne hia hib]

end OptLocalHamSim.Dev.Ctl
end

section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace OptLocalHamSim.Dev.Ctl

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T5 OptLocalHamSim.Dev.T16

variable {D q K : ℕ} {L : Fin D → ℕ}
variable {I : Type} [Fintype I] [DecidableEq I] {Φ : I → Wire L q K}

lemma Adj.symm {i j : I} (h : Adj Φ i j) : Adj Φ j i := by
  unfold Adj at *
  rwa [l1dist_comm']

/-! ### Ring rotation -/

open Classical in
/-- The content of the ring `ρ` moves one step forward. -/
noncomputable def rot {N : ℕ} (ρ : ZMod N → I) (s : I → Bool) : I → Bool :=
  fun x => if h : ∃ r, ρ r = x then s (ρ (h.choose - 1)) else s x

open Classical in
noncomputable def permOn {N : ℕ} (ρ : ZMod N → I) (σ : ZMod N → ZMod N) (s : I → Bool) :
    I → Bool :=
  fun x => if h : ∃ r, ρ r = x then s (ρ (σ h.choose)) else s x

lemma permOn_img {N : ℕ} {ρ : ZMod N → I} (hρ : Function.Injective ρ) (σ : ZMod N → ZMod N)
    (s : I → Bool) (r : ZMod N) : permOn ρ σ s (ρ r) = s (ρ (σ r)) := by
  have h : ∃ r', ρ r' = ρ r := ⟨r, rfl⟩
  unfold permOn
  rw [dif_pos h, hρ h.choose_spec]

lemma permOn_off {N : ℕ} {ρ : ZMod N → I} (σ : ZMod N → ZMod N)
    (s : I → Bool) {x : I} (hx : ∀ r, ρ r ≠ x) : permOn ρ σ s x = s x := by
  unfold permOn
  rw [dif_neg]
  rintro ⟨r, hr⟩
  exact hx r hr

/-- A matching of the ring (an involution pairing adjacent wires) costs depth 3. -/
lemma Cl.matching (hΦ : Function.Injective Φ) {N : ℕ} [NeZero N] {ρ : ZMod N → I}
    (hρ : Function.Injective ρ) (σ : ZMod N → ZMod N) (hσ : Function.Involutive σ)
    (hadj : ∀ r, Adj Φ (ρ r) (ρ (σ r))) :
    Cl Φ (Set.range ρ) 3 (permOn ρ σ) := by
  classical
  let P : Finset (ZMod N) := Finset.univ.filter fun r => r.val < (σ r).val
  have memP : ∀ r, r ∈ P ↔ r.val < (σ r).val := fun r => by simp [P]
  let W : ZMod N → Set I := fun r => {ρ r, ρ (σ r)}
  have hdis : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint (W a) (W b) := by
    intro a ha b hb hab
    have h1 : a ≠ σ b := by
      intro h
      rw [memP] at ha hb
      rw [h, hσ b] at ha
      rw [← h] at ha hb
      omega
    have h2 : σ a ≠ b := by
      intro h
      apply h1
      rw [← h, hσ a]
    have h3 : σ a ≠ σ b := fun h => hab (hσ.injective h)
    simp only [W, Set.disjoint_insert_left, Set.disjoint_singleton_left, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    exact ⟨⟨hρ.ne hab, hρ.ne h1⟩, hρ.ne h2, hρ.ne h3⟩
  have hsw : ∀ r ∈ P, Cl Φ (W r) 3 (fun s => s ∘ Equiv.swap (ρ r) (ρ (σ r))) := by
    intro r hr
    have hne : ρ r ≠ ρ (σ r) := by
      refine hρ.ne fun h => ?_
      rw [memP, ← h] at hr
      omega
    exact Cl.swap hΦ _ _ hne (hadj r) (hadj r).symm (Set.mem_insert _ _)
      (Set.mem_insert_of_mem _ rfl)
  have h := Cl.par hΦ P W _ 3 hdis hsw
  have hsub : (⋃ a ∈ P, W a) ⊆ Set.range ρ := by
    refine Set.iUnion₂_subset fun a _ => ?_
    rintro x (rfl | rfl)
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  refine (h.mono hsub le_rfl).congr (fun s => ?_) (fun _ => rfl)
  funext x
  by_cases hx : ∃ r, ρ r = x
  · obtain ⟨r, rfl⟩ := hx
    rw [permOn_img hρ]
    rcases lt_trichotomy r.val (σ r).val with hlt | heq | hgt
    · have hr : r ∈ P := (memP r).2 hlt
      rw [parF_mem hdis hr s (Set.mem_insert _ _)]
      simp
    · have hfix : σ r = r := (ZMod.val_injective N heq).symm
      rw [parF_off, hfix]
      intro a ha hm
      have ha' := (memP a).1 ha
      rcases hm with hm | hm
      · rw [← hρ hm, hfix] at ha'; omega
      · have : r = σ a := hρ hm
        rw [this, hσ a] at hfix
        rw [← hfix] at ha'; omega
    · have hr : σ r ∈ P := by
        rw [memP, hσ r]; exact hgt
      have hm : ρ r ∈ W (σ r) := by
        refine Set.mem_insert_of_mem _ ?_
        rw [hσ r]; rfl
      rw [parF_mem hdis hr s hm]
      simp [hσ r]
  · push Not at hx
    rw [permOn_off _ _ hx, parF_off]
    intro a _ hm
    rcases hm with hm | hm
    exacts [hx _ hm.symm, hx _ hm.symm]

lemma rot_img {N : ℕ} {ρ : ZMod N → I} (hρ : Function.Injective ρ)
    (s : I → Bool) (r : ZMod N) : rot ρ s (ρ r) = s (ρ (r - 1)) := by
  have h : ∃ r', ρ r' = ρ r := ⟨r, rfl⟩
  unfold rot
  rw [dif_pos h, hρ h.choose_spec]

lemma rot_off {N : ℕ} {ρ : ZMod N → I} (s : I → Bool) {x : I} (hx : ∀ r, ρ r ≠ x) :
    rot ρ s x = s x := by
  unfold rot
  rw [dif_neg]
  rintro ⟨r, hr⟩
  exact hx r hr

lemma Cl.rot (hΦ : Function.Injective Φ) {N : ℕ} [NeZero N] {ρ : ZMod N → I}
    (hρ : Function.Injective ρ) (h1 : ∀ r, Adj Φ (ρ r) (ρ (-1 - r)))
    (h2 : ∀ r, Adj Φ (ρ r) (ρ (-r))) : Cl Φ (Set.range ρ) 6 (rot ρ) := by
  have a := Cl.matching hΦ hρ (fun r => -1 - r) (fun r => by ring) h1
  have b := Cl.matching hΦ hρ (fun r => -r) (fun r => neg_neg r) h2
  refine (Cl.comp hΦ a b).congr (fun s => ?_) (fun _ => rfl)
  funext x
  by_cases hx : ∃ r, ρ r = x
  · obtain ⟨r, rfl⟩ := hx
    rw [Function.comp_apply, permOn_img hρ, permOn_img hρ, rot_img hρ]
    congr 2; ring
  · push Not at hx
    rw [Function.comp_apply, permOn_off _ _ hx, permOn_off _ _ hx, rot_off _ hx]

/-! ### Register files -/

/-- A block of `w` positions with registers `T` at every position; consecutive positions are at equal
or adjacent sites. -/
structure Reg (Φ : I → Wire L q K) (T : Type) (w : ℕ) where
  f : T → ℕ → I
  inj : ∀ t t' i j, i < w → j < w → f t i = f t' j → t = t' ∧ i = j
  adj : ∀ t t' i j, i < w → j < w → i ≤ j + 1 → j ≤ i + 1 → Adj Φ (f t i) (f t' j)

variable {T : Type} {w : ℕ}

def Reg.W (R : Reg Φ T w) : Set I := {x | ∃ t i, i < w ∧ x = R.f t i}

lemma Reg.mem (R : Reg Φ T w) (t : T) {i : ℕ} (hi : i < w) : R.f t i ∈ R.W := ⟨t, i, hi, rfl⟩

lemma Reg.ne (R : Reg Φ T w) {t t' : T} {i j : ℕ} (hi : i < w) (hj : j < w)
    (h : t ≠ t' ∨ i ≠ j) : R.f t i ≠ R.f t' j := by
  intro e
  obtain ⟨a, b⟩ := R.inj _ _ _ _ hi hj e
  rcases h with h | h
  exacts [h a, h b]

lemma Reg.eq_iff (R : Reg Φ T w) {t t' : T} {i j : ℕ} (hi : i < w) (hj : j < w) :
    R.f t i = R.f t' j ↔ t = t' ∧ i = j :=
  ⟨R.inj _ _ _ _ hi hj, fun h => by rw [h.1, h.2]⟩

lemma Reg.cnot (hΦ : Function.Injective Φ) (R : Reg Φ T w) (a b : T) (i j : ℕ) (hi : i < w)
    (hj : j < w) (h1 : i ≤ j + 1) (h2 : j ≤ i + 1) (hne : a ≠ b ∨ i ≠ j) :
    Cl Φ R.W 1 (xorg (R.f b j) fun s => s (R.f a i)) :=
  Cl.cnot hΦ _ _ (R.ne hi hj hne) (R.adj _ _ _ _ hi hj h1 h2) (R.mem _ hi) (R.mem _ hj)

lemma Reg.toff (hΦ : Function.Injective Φ) (R : Reg Φ T w) (a b c : T) (i j k : ℕ) (hi : i < w)
    (hj : j < w) (hk : k < w) (h1 : i ≤ j + 1) (h2 : j ≤ i + 1) (h3 : j ≤ k + 1)
    (h4 : k ≤ j + 1) (hab : a ≠ b ∨ i ≠ j) (hbc : b ≠ c ∨ j ≠ k) (hac : a ≠ c ∨ i ≠ k) :
    Cl Φ R.W 19 (xorg (R.f c k) fun s => s (R.f a i) && s (R.f b j)) :=
  Cl.toff hΦ _ _ _ (R.ne hi hj hab) (R.ne hj hk hbc) (R.ne hi hk hac)
    (R.adj _ _ _ _ hi hj h1 h2) (R.adj _ _ _ _ hj hk h3 h4) (R.mem _ hi) (R.mem _ hj)
    (R.mem _ hk)

lemma Reg.not (hΦ : Function.Injective Φ) (R : Reg Φ T w) (a : T) (i : ℕ) (hi : i < w) :
    Cl Φ R.W 1 (xorg (R.f a i) fun _ => true) :=
  Cl.notg hΦ _ (R.mem _ hi)

lemma Reg.swap (hΦ : Function.Injective Φ) (R : Reg Φ T w) (a b : T) (i : ℕ) (hi : i < w)
    (hne : a ≠ b) : Cl Φ R.W 3 (fun s => s ∘ Equiv.swap (R.f a i) (R.f b i)) :=
  Cl.swap hΦ _ _ (R.ne hi hi (Or.inl hne)) (R.adj _ _ _ _ hi hi (by omega) (by omega))
    (R.adj _ _ _ _ hi hi (by omega) (by omega)) (R.mem _ hi) (R.mem _ hi)

/-! ### The counter chain

`acc i` for `i < n` receives the AND of the root `acc n` and of the equalities `inp j = bit j of c`
for `i ≤ j < n`.  Moving to a neighbouring `c` only redoes the low bits. -/

section Chain

variable (R : Reg Φ T w) (acc inp : T) (n : ℕ)

/-- The value `acc i` must hold for the constant `c`. -/
def chainVal (s : I → Bool) (c i : ℕ) : Bool :=
  s (R.f acc n) && decide (∀ j, i ≤ j → j < n → s (R.f inp j) = c.testBit j)

open Classical in
/-- The chain filled down to position `m`. -/
noncomputable def chn (s : I → Bool) (c m : ℕ) : I → Bool :=
  fun x => if h : ∃ i, i < n ∧ x = R.f acc i then
    (decide (m ≤ h.choose) && chainVal R acc inp n s c h.choose) else s x

def stepF (c i : ℕ) : (I → Bool) → (I → Bool) :=
  xorg (R.f acc i) fun s => s (R.f acc (i + 1)) && (s (R.f inp i) == c.testBit i)

variable (hn : n < w) (hai : acc ≠ inp)

include hn in
lemma chn_acc (s : I → Bool) (c m i : ℕ) (hi : i < n) :
    chn R acc inp n s c m (R.f acc i) = (decide (m ≤ i) && chainVal R acc inp n s c i) := by
  have h : ∃ i', i' < n ∧ R.f acc i = R.f acc i' := ⟨i, hi, rfl⟩
  unfold chn
  rw [dif_pos h]
  have : h.choose = i :=
    ((R.inj _ _ _ _ (by omega) (by have := h.choose_spec.1; omega) h.choose_spec.2).2).symm
  rw [this]

lemma chn_off (s : I → Bool) (c m : ℕ) {x : I} (hx : ∀ i, i < n → x ≠ R.f acc i) :
    chn R acc inp n s c m x = s x := by
  unfold chn
  rw [dif_neg]
  rintro ⟨i, hi, e⟩
  exact hx i hi e

include hn in
lemma chn_root (s : I → Bool) (c m : ℕ) : chn R acc inp n s c m (R.f acc n) = s (R.f acc n) :=
  chn_off R acc inp n s c m fun i hi => R.ne hn (by omega) (Or.inr (by omega))

include hn hai in
lemma chn_inp (s : I → Bool) (c m j : ℕ) (hj : j < n) :
    chn R acc inp n s c m (R.f inp j) = s (R.f inp j) :=
  chn_off R acc inp n s c m fun i hi => R.ne (by omega) (by omega) (Or.inl hai.symm)

lemma chainVal_succ (s : I → Bool) (c i : ℕ) (hi : i < n) :
    chainVal R acc inp n s c i =
      (chainVal R acc inp n s c (i + 1) && (s (R.f inp i) == c.testBit i)) := by
  have e : (∀ j, i ≤ j → j < n → s (R.f inp j) = c.testBit j) ↔
      (∀ j, i + 1 ≤ j → j < n → s (R.f inp j) = c.testBit j) ∧
        s (R.f inp i) = c.testBit i := by
    constructor
    · intro h
      exact ⟨fun j hj => h j (by omega), h i le_rfl hi⟩
    · rintro ⟨h1, h2⟩ j hj hjn
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · exact h2
      · exact h1 j hj hjn
  unfold chainVal
  rw [decide_eq_decide.2 e, Bool.decide_and, Bool.and_assoc]
  congr 2
  all_goals cases s (R.f inp i) <;> cases c.testBit i <;> rfl

include hn hai in
lemma chn_read_succ (s : I → Bool) (c m i : ℕ) (hi : i < n) (hm : m ≤ i + 1) :
    chn R acc inp n s c m (R.f acc (i + 1)) = chainVal R acc inp n s c (i + 1) := by
  by_cases h : i + 1 < n
  · rw [chn_acc R acc inp n hn _ _ _ _ h, decide_eq_true hm, Bool.true_and]
  · have e : i + 1 = n := by omega
    rw [e, chn_root R acc inp n hn]
    unfold chainVal
    rw [decide_eq_true (fun j hj hj' => by omega), Bool.and_true]

include hn hai in
/-- One step toggles position `i` between empty and full. -/
lemma stepF_chn (s : I → Bool) (c m i : ℕ) (hi : i < n) (hm : m = i ∨ m = i + 1) :
    stepF R acc inp c i (chn R acc inp n s c m) =
      chn R acc inp n s c (if m = i then i + 1 else i) := by
  have hread : chn R acc inp n s c m (R.f acc (i + 1)) = chainVal R acc inp n s c (i + 1) :=
    chn_read_succ R acc inp n hn hai s c m i hi (by omega)
  have hv : (chn R acc inp n s c m (R.f acc (i + 1)) &&
      (chn R acc inp n s c m (R.f inp i) == c.testBit i)) = chainVal R acc inp n s c i := by
    rw [hread, chn_inp R acc inp n hn hai _ _ _ _ hi, ← chainVal_succ R acc inp n s c i hi]
  funext x
  unfold stepF
  rw [xorg_apply]
  by_cases hx : x = R.f acc i
  · subst hx
    rw [if_pos rfl, hv, chn_acc R acc inp n hn _ _ _ _ hi, chn_acc R acc inp n hn _ _ _ _ hi]
    rcases hm with rfl | rfl
    · simp
    · simp
  · rw [if_neg hx]
    unfold chn
    by_cases h : ∃ i', i' < n ∧ x = R.f acc i'
    · rw [dif_pos h, dif_pos h]
      have hne : h.choose ≠ i := fun e => hx (e ▸ h.choose_spec.2)
      congr 1
      refine decide_eq_decide.2 ?_
      split_ifs <;> omega
    · rw [dif_neg h, dif_neg h]

def upList (c k : ℕ) : (I → Bool) → (I → Bool) :=
  runList (fun i => stepF R acc inp c i) (List.range k)

def downList (c k : ℕ) : (I → Bool) → (I → Bool) :=
  runList (fun i => stepF R acc inp c i) (List.range k).reverse

include hn hai in
lemma upList_chn (s : I → Bool) (c k : ℕ) (hk : k ≤ n) :
    upList R acc inp c k (chn R acc inp n s c 0) = chn R acc inp n s c k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold upList at ih ⊢
    rw [List.range_succ, runList_append, ih (by omega)]
    simp only [runList]
    rw [stepF_chn R acc inp n hn hai s c k k (by omega) (Or.inl rfl), if_pos rfl]

include hn hai in
lemma downList_chn (s : I → Bool) (c k : ℕ) (hk : k ≤ n) :
    downList R acc inp c k (chn R acc inp n s c k) = chn R acc inp n s c 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold downList at ih ⊢
    rw [List.range_succ, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, runList]
    rw [stepF_chn R acc inp n hn hai s c (k + 1) k (by omega) (Or.inr rfl),
      if_neg (by omega), ih (by omega)]

lemma chn_congr (s : I → Bool) (c c' k : ℕ)
    (h : ∀ j, k ≤ j → j < n → c.testBit j = c'.testBit j) :
    chn R acc inp n s c k = chn R acc inp n s c' k := by
  funext x
  unfold chn
  split_ifs with hx
  · by_cases hk : k ≤ hx.choose
    · have : chainVal R acc inp n s c hx.choose = chainVal R acc inp n s c' hx.choose := by
        unfold chainVal
        congr 1
        refine decide_eq_decide.2 (forall_congr' fun j => ?_)
        constructor
        all_goals
          intro h1 hj hj'
          rw [h1 hj hj', h j (by omega) hj']
      rw [this]
    · simp [hk]
  · rfl

include hn in
lemma chn_full (s : I → Bool) (c : ℕ) (h : ∀ i, i < n → s (R.f acc i) = false) :
    chn R acc inp n s c n = s := by
  funext x
  by_cases hx : ∃ i, i < n ∧ x = R.f acc i
  · obtain ⟨i, hi, rfl⟩ := hx
    rw [chn_acc R acc inp n hn _ _ _ _ hi, h i hi, decide_eq_false (by omega), Bool.false_and]
  · push Not at hx
    exact chn_off R acc inp n s c n hx

/-- Move from the constant `c` to the constant `c'`, redoing the `k` low positions. -/
def moveF (c c' k : ℕ) : (I → Bool) → (I → Bool) :=
  fun s => downList R acc inp c' k (upList R acc inp c k s)

include hn hai in
lemma moveF_chn (s : I → Bool) (c c' k : ℕ) (hk : k ≤ n)
    (h : ∀ j, k ≤ j → j < n → c.testBit j = c'.testBit j) :
    moveF R acc inp c c' k (chn R acc inp n s c 0) = chn R acc inp n s c' 0 := by
  unfold moveF
  rw [upList_chn R acc inp n hn hai s c k hk, chn_congr R acc inp n s c c' k h,
    downList_chn R acc inp n hn hai s c' k hk]

include hn hai in
lemma init_chn (s : I → Bool) (c : ℕ) (h : ∀ i, i < n → s (R.f acc i) = false) :
    downList R acc inp c n s = chn R acc inp n s c 0 := by
  conv_lhs => rw [← chn_full R acc inp n hn s c h]
  rw [downList_chn R acc inp n hn hai s c n le_rfl]

include hn hai in
lemma clear_chn (s : I → Bool) (c : ℕ) (h : ∀ i, i < n → s (R.f acc i) = false) :
    upList R acc inp c n (chn R acc inp n s c 0) = s := by
  rw [upList_chn R acc inp n hn hai s c n le_rfl, chn_full R acc inp n hn s c h]

include hn in
/-- A gate writing outside the chain and its inputs, and possibly reading `acc 0`, commutes with the
chain. -/
lemma chn_xorg (s : I → Bool) (c : ℕ) (t : I) (g g' : (I → Bool) → Bool)
    (hta : ∀ i, i ≤ n → t ≠ R.f acc i) (hti : ∀ j, j < n → t ≠ R.f inp j)
    (hg : g (chn R acc inp n s c 0) = g' s) :
    xorg t g (chn R acc inp n s c 0) = chn R acc inp n (xorg t g' s) c 0 := by
  have hval : ∀ i, chainVal R acc inp n (xorg t g' s) c i = chainVal R acc inp n s c i := by
    intro i
    unfold chainVal
    rw [xorg_apply, if_neg (hta n le_rfl).symm]
    congr 1
    refine decide_eq_decide.2 (forall_congr' fun j => imp_congr_right fun _ =>
      imp_congr_right fun hj => ?_)
    rw [xorg_apply, if_neg (hti j hj).symm]
  funext x
  rw [xorg_apply]
  by_cases hx : x = t
  · subst hx
    have h1 : ∀ i, i < n → x ≠ R.f acc i := fun i hi => hta i (by omega)
    rw [if_pos rfl, hg, chn_off R acc inp n _ _ _ h1, chn_off R acc inp n _ _ _ h1,
      xorg_apply, if_pos rfl]
  · rw [if_neg hx]
    by_cases h : ∃ i, i < n ∧ x = R.f acc i
    · obtain ⟨i, hi, rfl⟩ := h
      rw [chn_acc R acc inp n hn _ _ _ _ hi, chn_acc R acc inp n hn _ _ _ _ hi, hval]
    · push Not at h
      rw [chn_off R acc inp n _ _ _ h, chn_off R acc inp n _ _ _ h, xorg_apply, if_neg hx]

include hn hai in
lemma Reg.stepCl (hΦ : Function.Injective Φ) (c i : ℕ) (hi : i < n) :
    Cl Φ R.W 21 (stepF R acc inp c i) := by
  have hai' : inp ≠ acc := hai.symm
  have htf := Reg.toff hΦ R acc inp acc (i + 1) i i (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (Or.inl hai) (Or.inl hai') (Or.inr (by omega))
  by_cases hb : c.testBit i
  · refine (htf.mono subset_rfl (by omega)).congr (fun s => ?_) (fun _ => rfl)
    unfold stepF
    congr 1
    funext s'
    rw [hb]
    simp
  · have hnot := Reg.not hΦ R inp i (by omega)
    refine ((Cl.comp hΦ (Cl.comp hΦ hnot htf) hnot).mono subset_rfl (by omega)).congr
      (fun s => ?_) (fun _ => rfl)
    have hne1 : R.f inp i ≠ R.f acc i := R.ne (by omega) (by omega) (Or.inl hai')
    have hne2 : R.f acc (i + 1) ≠ R.f inp i := R.ne (by omega) (by omega) (Or.inl hai)
    have hne3 : R.f acc i ≠ R.f inp i := hne1.symm
    funext x
    simp only [Function.comp_apply, stepF, xorg_apply, if_neg hne1, if_neg hne2, if_neg hne3,
      if_true]
    by_cases hx1 : x = R.f inp i
    · subst hx1
      simp only [if_true, if_neg hne1]
      cases s (R.f inp i) <;> rfl
    · by_cases hx2 : x = R.f acc i
      · subst hx2
        simp only [if_neg hx1, if_true]
        rw [Bool.not_eq_true] at hb
        rw [hb]
        cases s (R.f inp i) <;> simp
      · simp only [if_neg hx1, if_neg hx2]

include hn hai in
lemma Reg.upCl (hΦ : Function.Injective Φ) (c k : ℕ) (hk : k ≤ n) :
    Cl Φ R.W (k * 21) (upList R acc inp c k) := by
  have := Cl.list' hΦ (fun i => stepF R acc inp c i) 21 (W := R.W) (List.range k)
    fun i hi => Reg.stepCl R acc inp n hn hai hΦ c i (by
      have := List.mem_range.1 hi; omega)
  rwa [List.length_range] at this

include hn hai in
lemma Reg.downCl (hΦ : Function.Injective Φ) (c k : ℕ) (hk : k ≤ n) :
    Cl Φ R.W (k * 21) (downList R acc inp c k) := by
  have := Cl.list' hΦ (fun i => stepF R acc inp c i) 21 (W := R.W) (List.range k).reverse
    fun i hi => Reg.stepCl R acc inp n hn hai hΦ c i (by
      have := List.mem_range.1 (List.mem_reverse.1 hi); omega)
  rwa [List.length_reverse, List.length_range] at this

include hn hai in
lemma Reg.moveCl (hΦ : Function.Injective Φ) (c c' k : ℕ) (hk : k ≤ n) :
    Cl Φ R.W (k * 42) (moveF R acc inp c c' k) := by
  have := Cl.comp hΦ (Reg.upCl R acc inp n hn hai hΦ c k hk)
    (Reg.downCl R acc inp n hn hai hΦ c' k hk)
  exact this.mono subset_rfl (by omega)

end Chain

/-! ### The cost of walking the counter through consecutive values -/

/-- The number of low positions to redo when moving between `c` and `c + 1`. -/
def kk (n c : ℕ) : ℕ := ((Finset.range n).filter fun j => 2 ^ j ∣ c + 1).card

lemma kk_le (n c : ℕ) : kk n c ≤ n := by
  unfold kk
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])

lemma testBit_of_kk (n c j : ℕ) (hj : kk n c ≤ j) (hjn : j < n) :
    c.testBit j = (c + 1).testBit j := by
  have hd : ¬ 2 ^ j ∣ c + 1 := by
    intro h
    have : Finset.range (j + 1) ⊆ (Finset.range n).filter fun i => 2 ^ i ∣ c + 1 := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, (Nat.pow_dvd_pow 2 (by omega)).trans h⟩
    have := Finset.card_le_card this
    rw [Finset.card_range] at this
    unfold kk at hj
    omega
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have : (c + 1) / 2 ^ j = c / 2 ^ j := by
    rw [Nat.succ_div, if_neg hd, Nat.add_zero]
  rw [this]

lemma sum_kk_le (n lo cnt : ℕ) : ∑ c ∈ Finset.range cnt, kk n (lo + c) ≤ 2 * cnt + n := by
  unfold kk
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have key : ∀ j, (∑ c ∈ Finset.range cnt, if 2 ^ j ∣ lo + c + 1 then 1 else 0) ≤
      cnt / 2 ^ j + 1 := by
    intro j
    have e : ∀ m, (∑ c ∈ Finset.range m, if 2 ^ j ∣ lo + c + 1 then 1 else 0) =
        (lo + m) / 2 ^ j - lo / 2 ^ j := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, ← Nat.add_assoc lo m 1, Nat.succ_div]
        have : lo / 2 ^ j ≤ (lo + m) / 2 ^ j := Nat.div_le_div_right (by omega)
        omega
    rw [e]
    have h0 : 0 < 2 ^ j := Nat.two_pow_pos j
    rw [Nat.add_div h0]
    generalize lo / 2 ^ j = u
    generalize cnt / 2 ^ j = v
    have : ∀ (P : Prop) [Decidable P], u + v + (if P then 1 else 0) - u ≤ v + 1 := by
      intro P _
      split_ifs <;> omega
    exact this _
  have h2 : ∀ m, (∑ j ∈ Finset.range m, cnt / 2 ^ j) + cnt / 2 ^ m * 2 ≤ 2 * cnt := by
    intro m
    induction m with
    | zero => simp [mul_comm]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have : cnt / 2 ^ (m + 1) * 2 ≤ cnt / 2 ^ m := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]
        exact Nat.div_mul_le_self _ _
      omega
  calc _ ≤ ∑ j ∈ Finset.range n, (cnt / 2 ^ j + 1) := Finset.sum_le_sum fun j _ => key j
    _ = (∑ j ∈ Finset.range n, cnt / 2 ^ j) + n := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    _ ≤ 2 * cnt + n := by have := h2 n; omega

end OptLocalHamSim.Dev.Ctl
end

section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace OptLocalHamSim.Dev.Ctl

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T5 OptLocalHamSim.Dev.T16

variable {D q K : ℕ} {L : Fin D → ℕ}
variable {I : Type} [Fintype I] [DecidableEq I] {Φ : I → Wire L q K}
variable {T : Type} [DecidableEq T] {w : ℕ}

/-! ### Action of a program on one block -/

/-- `F` changes only the block `R`, on which it acts by `f`. -/
def Acts (R : Reg Φ T w) (F : (I → Bool) → (I → Bool))
    (f : (T → ℕ → Bool) → (T → ℕ → Bool)) : Prop :=
  (∀ s x, (∀ t i, i < w → x ≠ R.f t i) → F s x = s x) ∧
  (∀ s (v : T → ℕ → Bool), (∀ t i, i < w → s (R.f t i) = v t i) →
    ∀ t i, i < w → F s (R.f t i) = f v t i)

/-- Toggle register `(t, i)` of a block state by `b`. -/
def bx (v : T → ℕ → Bool) (t : T) (i : ℕ) (b : Bool) : T → ℕ → Bool :=
  fun t' i' => if t' = t ∧ i' = i then xor (v t' i') b else v t' i'

lemma acts_id (R : Reg Φ T w) : Acts R _root_.id _root_.id :=
  ⟨fun _ _ _ => rfl, fun _ _ h t i hi => h t i hi⟩

lemma acts_comp {R : Reg Φ T w} {F G : (I → Bool) → (I → Bool)}
    {f g : (T → ℕ → Bool) → (T → ℕ → Bool)} (hF : Acts R F f) (hG : Acts R G g) :
    Acts R (G ∘ F) (g ∘ f) :=
  ⟨fun s x hx => (hG.1 _ x hx).trans (hF.1 s x hx),
    fun s v h => hG.2 (F s) (f v) (hF.2 s v h)⟩

lemma acts_runList {α : Type} {R : Reg Φ T w} (F : α → (I → Bool) → (I → Bool))
    (f : α → (T → ℕ → Bool) → (T → ℕ → Bool)) (l : List α)
    (h : ∀ a ∈ l, Acts R (F a) (f a)) :
    Acts R (runList F l) (fun v => l.foldl (fun v a => f a v) v) := by
  induction l with
  | nil => exact acts_id R
  | cons a l ih =>
    exact acts_comp (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

lemma acts_xorg (R : Reg Φ T w) (t : T) (i : ℕ) (hi : i < w) (g : (I → Bool) → Bool)
    (g' : (T → ℕ → Bool) → Bool)
    (hg : ∀ s v, (∀ t i, i < w → s (R.f t i) = v t i) → g s = g' v) :
    Acts R (xorg (R.f t i) g) (fun v => bx v t i (g' v)) := by
  refine ⟨fun s x hx => ?_, fun s v h t' i' hi' => ?_⟩
  · rw [xorg_apply, if_neg (hx t i hi)]
  · rw [xorg_apply]
    simp only [bx]
    by_cases e : t' = t ∧ i' = i
    · obtain ⟨rfl, rfl⟩ := e
      rw [if_pos rfl, if_pos ⟨rfl, rfl⟩, hg s v h, h _ _ hi]
    · rw [if_neg, if_neg e, h _ _ hi']
      rw [R.eq_iff hi' hi]
      exact e

/-! #### Gates as block actions -/

lemma acts_cnot (R : Reg Φ T w) (a b : T) (i j : ℕ) (hi : i < w) (hj : j < w) :
    Acts R (xorg (R.f b j) fun s => s (R.f a i)) (fun v => bx v b j (v a i)) :=
  acts_xorg R b j hj _ _ fun _ _ h => h a i hi

lemma acts_toff (R : Reg Φ T w) (a b c : T) (i j k : ℕ) (hi : i < w) (hj : j < w) (hk : k < w) :
    Acts R (xorg (R.f c k) fun s => s (R.f a i) && s (R.f b j))
      (fun v => bx v c k (v a i && v b j)) :=
  acts_xorg R c k hk _ _ fun _ _ h => by rw [h a i hi, h b j hj]

lemma acts_not (R : Reg Φ T w) (a : T) (i : ℕ) (hi : i < w) :
    Acts R (xorg (R.f a i) fun _ => true) (fun v => bx v a i true) :=
  acts_xorg R a i hi _ _ fun _ _ _ => rfl

/-! #### Broadcast along a block -/

/-- Copy the bit at position `0` of `a` to every position `< k` of `b`. -/
def bcastF (R : Reg Φ T w) (a b : T) (k : ℕ) : (I → Bool) → (I → Bool) :=
  runList (fun i => if i = 0 then xorg (R.f b 0) (fun s => s (R.f a 0))
    else xorg (R.f b i) fun s => s (R.f b (i - 1))) (List.range k)

lemma Reg.bcastCl (hΦ : Function.Injective Φ) (R : Reg Φ T w) (a b : T) (hab : a ≠ b)
    (k : ℕ) (hk : k ≤ w) : Cl Φ R.W k (bcastF R a b k) := by
  have := Cl.list' hΦ (fun i => if i = 0 then xorg (R.f b 0) (fun s => s (R.f a 0))
    else xorg (R.f b i) fun s => s (R.f b (i - 1))) 1 (W := R.W) (List.range k) (by
      intro i hi
      have hik : i < w := lt_of_lt_of_le (List.mem_range.1 hi) hk
      split_ifs with h0
      · exact Reg.cnot hΦ R a b 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl hab)
      · exact Reg.cnot hΦ R b b (i - 1) i (by omega) hik (by omega) (by omega)
          (Or.inr (by omega)))
  rwa [List.length_range, mul_one] at this

lemma acts_bcast (R : Reg Φ T w) (a b : T) (hab : a ≠ b) (k : ℕ) (hk : k ≤ w) :
    ∃ f, Acts R (bcastF R a b k) f ∧
      ∀ v : T → ℕ → Bool, (∀ i < k, v b i = false) →
        (∀ i < k, f v b i = v a 0) ∧ (∀ t i, (t ≠ b ∨ k ≤ i) → f v t i = v t i) := by
  induction k with
  | zero =>
    exact ⟨_root_.id, acts_id R, fun v _ => ⟨fun i hi => absurd hi (Nat.not_lt_zero _),
      fun _ _ _ => rfl⟩⟩
  | succ k ih =>
    obtain ⟨f, hf, hv⟩ := ih (by omega)
    have hkw : k < w := by omega
    let g : (T → ℕ → Bool) → (T → ℕ → Bool) :=
      fun v => bx v b k (if k = 0 then v a 0 else v b (k - 1))
    have hg : Acts R (if k = 0 then xorg (R.f b 0) (fun s => s (R.f a 0))
        else xorg (R.f b k) fun s => s (R.f b (k - 1))) g := by
      by_cases h0 : k = 0
      · have : g = fun v => bx v b 0 (v a 0) := by
          funext v; simp [g, h0]
        rw [if_pos h0, this]
        exact acts_cnot R a b 0 0 (by omega) (by omega)
      · have : g = fun v => bx v b k (v b (k - 1)) := by
          funext v; simp [g, h0]
        rw [if_neg h0, this]
        exact acts_cnot R b b (k - 1) k (by omega) hkw
    refine ⟨g ∘ f, ?_, fun v hz => ?_⟩
    · have e : bcastF R a b (k + 1) =
          (if k = 0 then xorg (R.f b 0) (fun s => s (R.f a 0))
            else xorg (R.f b k) fun s => s (R.f b (k - 1))) ∘ bcastF R a b k := by
        funext s
        simp only [bcastF, List.range_succ, runList_append, runList, Function.comp_apply]
      rw [e]
      exact acts_comp hf hg
    · obtain ⟨h1, h2⟩ := hv v fun i hi => hz i (by omega)
      have hval : (if k = 0 then f v a 0 else f v b (k - 1)) = v a 0 := by
        split_ifs with h0
        · exact h2 a 0 (Or.inl hab)
        · exact h1 (k - 1) (by omega)
      refine ⟨fun i hi => ?_, fun t i h => ?_⟩
      · simp only [Function.comp_apply, g, bx]
        by_cases e : i = k
        · rw [if_pos ⟨trivial, e⟩, hval, e, h2 b k (Or.inr le_rfl), hz k (by omega),
            Bool.false_xor]
        · rw [if_neg (fun h => e h.2)]
          exact h1 i (by omega)
      · simp only [Function.comp_apply, g, bx]
        rw [if_neg, h2 t i]
        · rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (by omega)
        · rintro ⟨e1, e2⟩
          rcases h with h | h
          · exact h e1
          · omega

/-! #### Ripple adder -/

/-- The value of the low `k` positions of `t`. -/
def bval (v : T → ℕ → Bool) (t : T) : ℕ → ℕ
  | 0 => 0
  | k + 1 => bval v t k + 2 ^ k * (v t k).toNat

lemma bval_lt (v : T → ℕ → Bool) (t : T) (k : ℕ) : bval v t k < 2 ^ k := by
  induction k with
  | zero => simp [bval]
  | succ k ih =>
    have : (v t k).toNat ≤ 1 := Bool.toNat_le _
    have h2 := Nat.mul_le_mul_left (2 ^ k) this
    rw [bval, pow_succ]
    omega

lemma testBit_bval (v : T → ℕ → Bool) (t : T) (k i : ℕ) :
    (bval v t k).testBit i = (decide (i < k) && v t i) := by
  induction k with
  | zero => simp [bval]
  | succ k ih =>
    have hlt := bval_lt v t k
    rw [bval, Nat.add_comm]
    rcases lt_trichotomy i k with h | h | h
    · rw [Nat.testBit_two_pow_mul_add _ hlt, if_pos h, ih]
      simp [h, Nat.lt_succ_of_lt h]
    · rw [Nat.testBit_two_pow_mul_add _ hlt, if_neg (by omega), h]
      simp only [Nat.sub_self, Nat.lt_succ_self, decide_true, Bool.true_and]
      cases v t k <;> rfl
    · rw [Nat.testBit_two_pow_mul_add _ hlt, if_neg (by omega)]
      have : (v t k).toNat.testBit (i - k) = false := by
        refine Nat.testBit_eq_false_of_lt ?_
        have h1 : (v t k).toNat < 2 := by cases v t k <;> decide
        exact lt_of_lt_of_le h1 (Nat.le_self_pow (by omega) 2)
      rw [this]
      simp [show ¬ i < k + 1 by omega]

lemma bval_congr (v v' : T → ℕ → Bool) (t t' : T) (k : ℕ) (h : ∀ i < k, v t i = v' t' i) :
    bval v t k = bval v' t' k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [bval, bval, ih fun i hi => h i (by omega), h k (by omega)]

lemma bval_testBit (v : T → ℕ → Bool) (t : T) (k c : ℕ) (h : ∀ i < k, v t i = c.testBit i) :
    bval v t k = c % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_bval, Nat.testBit_mod_two_pow]
  by_cases hi : i < k
  · simp [hi, h i hi]
  · simp [hi]

/-- The registers of one adder. -/
structure Add (T : Type) where
  x : T
  y : T
  t : T
  c : T
  s : T

structure Add.Good (A : Add T) : Prop where
  xt : A.x ≠ A.t
  xc : A.x ≠ A.c
  xs : A.x ≠ A.s
  yt : A.y ≠ A.t
  yc : A.y ≠ A.c
  ys : A.y ≠ A.s
  tc : A.t ≠ A.c
  ts : A.t ≠ A.s
  cs : A.c ≠ A.s
  xy : A.x ≠ A.y

def addStep (R : Reg Φ T w) (A : Add T) (i : ℕ) : (I → Bool) → (I → Bool) :=
  fun s =>
    let s1 := xorg (R.f A.t i) (fun s => s (R.f A.x i)) s
    let s2 := xorg (R.f A.t i) (fun s => s (R.f A.y i)) s1
    let s3 := xorg (R.f A.c (i + 1)) (fun s => s (R.f A.x i) && s (R.f A.y i)) s2
    let s4 := xorg (R.f A.c (i + 1)) (fun s => s (R.f A.c i) && s (R.f A.t i)) s3
    let s5 := xorg (R.f A.s i) (fun s => s (R.f A.t i)) s4
    xorg (R.f A.s i) (fun s => s (R.f A.c i)) s5

def addStepB (A : Add T) (i : ℕ) (v : T → ℕ → Bool) : T → ℕ → Bool :=
  let v1 := bx v A.t i (v A.x i)
  let v2 := bx v1 A.t i (v1 A.y i)
  let v3 := bx v2 A.c (i + 1) (v2 A.x i && v2 A.y i)
  let v4 := bx v3 A.c (i + 1) (v3 A.c i && v3 A.t i)
  let v5 := bx v4 A.s i (v4 A.t i)
  bx v5 A.s i (v5 A.c i)

def addF (R : Reg Φ T w) (A : Add T) (n : ℕ) : (I → Bool) → (I → Bool) :=
  runList (addStep R A) (List.range n)

lemma Reg.addCl (hΦ : Function.Injective Φ) (R : Reg Φ T w) (A : Add T) (hA : A.Good) (n : ℕ)
    (hn : n < w) : Cl Φ R.W (n * 42) (addF R A n) := by
  have := Cl.list' hΦ (addStep R A) 42 (W := R.W) (List.range n) (by
      intro i hi
      have hi' := List.mem_range.1 hi
      have c1 := Reg.cnot hΦ R A.x A.t i i (by omega) (by omega) (by omega) (by omega)
        (Or.inl hA.xt)
      have c2 := Reg.cnot hΦ R A.y A.t i i (by omega) (by omega) (by omega) (by omega)
        (Or.inl hA.yt)
      have c3 := Reg.toff hΦ R A.x A.y A.c i i (i + 1) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (Or.inl hA.xy) (Or.inl hA.yc)
        (Or.inl hA.xc)
      have c4 := Reg.toff hΦ R A.c A.t A.c i i (i + 1) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (Or.inl hA.tc.symm) (Or.inl hA.tc)
        (Or.inr (by omega))
      have c5 := Reg.cnot hΦ R A.t A.s i i (by omega) (by omega) (by omega) (by omega)
        (Or.inl hA.ts)
      have c6 := Reg.cnot hΦ R A.c A.s i i (by omega) (by omega) (by omega) (by omega)
        (Or.inl hA.cs)
      exact (Cl.comp hΦ (Cl.comp hΦ (Cl.comp hΦ (Cl.comp hΦ (Cl.comp hΦ c1 c2) c3) c4) c5)
        c6).mono subset_rfl (by omega))
  rwa [List.length_range] at this

lemma acts_addStep (R : Reg Φ T w) (A : Add T) (i : ℕ) (hi : i + 1 < w) :
    Acts R (addStep R A i) (addStepB A i) := by
  have h1 := acts_cnot R A.x A.t i i (by omega) (by omega)
  have h2 := acts_cnot R A.y A.t i i (by omega) (by omega)
  have h3 := acts_toff R A.x A.y A.c i i (i + 1) (by omega) (by omega) hi
  have h4 := acts_toff R A.c A.t A.c i i (i + 1) (by omega) (by omega) hi
  have h5 := acts_cnot R A.t A.s i i (by omega) (by omega)
  have h6 := acts_cnot R A.c A.s i i (by omega) (by omega)
  exact acts_comp (acts_comp (acts_comp (acts_comp (acts_comp h1 h2) h3) h4) h5) h6

/-- The carry into position `i`. -/
def carry (X Y i : ℕ) : Bool := decide (2 ^ i ≤ X % 2 ^ i + Y % 2 ^ i)

lemma carry_zero (X Y : ℕ) : carry X Y 0 = false := by
  simp [carry, Nat.mod_one]

lemma mod_two_pow_succ (X i : ℕ) : X % 2 ^ (i + 1) = X % 2 ^ i + 2 ^ i * (X.testBit i).toNat := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit]

lemma carry_succ (X Y i : ℕ) : carry X Y (i + 1) =
    xor (X.testBit i && Y.testBit i) (carry X Y i && xor (X.testBit i) (Y.testBit i)) := by
  have hx := Nat.mod_lt X (Nat.two_pow_pos i)
  have hy := Nat.mod_lt Y (Nat.two_pow_pos i)
  unfold carry
  rw [mod_two_pow_succ X, mod_two_pow_succ Y, pow_succ]
  generalize X % 2 ^ i = a at *
  generalize Y % 2 ^ i = b at *
  generalize 2 ^ i = P at *
  cases X.testBit i <;> cases Y.testBit i <;>
    simp [Bool.toNat_true, Bool.toNat_false] <;> omega

lemma testBit_add_carry (X Y i : ℕ) :
    (X + Y).testBit i = xor (xor (X.testBit i) (Y.testBit i)) (carry X Y i) := by
  have hx := Nat.mod_lt X (Nat.two_pow_pos i)
  have hy := Nat.mod_lt Y (Nat.two_pow_pos i)
  have h1 : (X + Y) % 2 ^ (i + 1) = (X % 2 ^ (i + 1) + Y % 2 ^ (i + 1)) % 2 ^ (i + 1) :=
    Nat.add_mod _ _ _
  have h2 : (X + Y).testBit i = ((X + Y) % 2 ^ (i + 1)).testBit i := by
    rw [Nat.testBit_mod_two_pow]; simp
  rw [h2, h1, Nat.testBit_mod_two_pow]
  simp only [Nat.lt_succ_self, decide_true, Bool.true_and]
  rw [mod_two_pow_succ X, mod_two_pow_succ Y]
  unfold carry
  rw [Nat.testBit_eq_decide_div_mod_eq]
  generalize X % 2 ^ i = a at *
  generalize Y % 2 ^ i = b at *
  have hP := Nat.two_pow_pos i
  generalize 2 ^ i = P at *
  have key : ∀ k : ℕ, ∀ c : ℕ, c < P → (c + P * k) / P = k := by
    intro k c hc
    rw [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hc, Nat.zero_add]
  by_cases hc : P ≤ a + b
  · have e : a + b = (a + b - P) + P * 1 := by omega
    have hlt : a + b - P < P := by omega
    have e2 : ∀ u v : ℕ, a + P * u + (b + P * v) = (a + b - P) + P * (u + v + 1) := by
      intro u v
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
    rw [e2, decide_eq_true hc]
    cases X.testBit i <;> cases Y.testBit i <;>
      simp only [Bool.toNat_true, Bool.toNat_false] <;> simp only [key _ _ hlt] <;> rfl
  · have e2 : ∀ u v : ℕ, a + P * u + (b + P * v) = (a + b) + P * (u + v) := by
      intro u v
      rw [Nat.mul_add]; omega
    have hlt : a + b < P := by omega
    rw [e2, decide_eq_false hc]
    cases X.testBit i <;> cases Y.testBit i <;>
      simp only [Bool.toNat_true, Bool.toNat_false] <;> simp only [key _ _ hlt] <;> rfl

lemma acts_add (R : Reg Φ T w) (A : Add T) (hA : A.Good) (n : ℕ) (hn : n < w) :
    ∃ f, Acts R (addF R A n) f ∧
      ∀ v : T → ℕ → Bool, (∀ i ≤ n, v A.t i = false ∧ v A.c i = false ∧ v A.s i = false) →
        (∀ i < n, f v A.s i = (bval v A.x n + bval v A.y n).testBit i) ∧
        (∀ t i, t ≠ A.t → t ≠ A.c → t ≠ A.s → f v t i = v t i) ∧
        (∀ i, n ≤ i → f v A.s i = v A.s i) := by
  have main : ∀ k ≤ n, ∃ f, Acts R (addF R A k) f ∧
      ∀ v : T → ℕ → Bool, (∀ i ≤ n, v A.t i = false ∧ v A.c i = false ∧ v A.s i = false) →
        (∀ i < k, f v A.s i = (bval v A.x n + bval v A.y n).testBit i) ∧
        (∀ t i, t ≠ A.t → t ≠ A.c → t ≠ A.s → f v t i = v t i) ∧
        (∀ i, k ≤ i → f v A.s i = v A.s i) ∧ (∀ i, k ≤ i → f v A.t i = v A.t i) ∧
        f v A.c k = carry (bval v A.x n) (bval v A.y n) k ∧
        (∀ i, k < i → f v A.c i = v A.c i) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨_root_.id, acts_id R, fun v hz => ⟨fun i hi => absurd hi (Nat.not_lt_zero _),
        fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        by rw [carry_zero]; exact (hz 0 (Nat.zero_le _)).2.1, fun _ _ => rfl⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨f, hf, hv⟩ := ih (by omega)
      refine ⟨addStepB A k ∘ f, ?_, fun v hz => ?_⟩
      · have e : addF R A (k + 1) = addStep R A k ∘ addF R A k := by
          funext s
          simp only [addF, List.range_succ, runList_append, runList, Function.comp_apply]
        rw [e]
        exact acts_comp hf (acts_addStep R A k (by omega))
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv v hz
        have hx : f v A.x k = (bval v A.x n).testBit k := by
          rw [h2 _ _ hA.xt hA.xc hA.xs, testBit_bval]
          simp [show k < n by omega]
        have hy : f v A.y k = (bval v A.y n).testBit k := by
          rw [h2 _ _ hA.yt hA.yc hA.ys, testBit_bval]
          simp [show k < n by omega]
        have ht : f v A.t k = false := (h4 k le_rfl).trans (hz k (by omega)).1
        have hs : f v A.s k = false := (h3 k le_rfl).trans (hz k (by omega)).2.2
        have hc : f v A.c (k + 1) = false := (h6 _ (by omega)).trans (hz _ (by omega)).2.1
        have nk : k ≠ k + 1 := by omega
        have nk' : k + 1 ≠ k := by omega
        have key : ∀ t i, addStepB A k (f v) t i =
            if t = A.s ∧ i = k then
              xor (xor (f v A.x k) (f v A.y k)) (f v A.c k)
            else if t = A.t ∧ i = k then xor (f v A.x k) (f v A.y k)
            else if t = A.c ∧ i = k + 1 then
              xor (f v A.x k && f v A.y k) (f v A.c k && xor (f v A.x k) (f v A.y k))
            else f v t i := by
          intro t i
          have n1 := hA.xt.symm
          have n2 := hA.yt.symm
          have n3 := hA.tc.symm
          have n4 := hA.ts.symm
          have n5 := hA.cs.symm
          have n6 := hA.xc.symm
          have n7 := hA.yc.symm
          have n8 := hA.xs.symm
          have n9 := hA.ys.symm
          simp only [addStepB, bx]
          by_cases e1 : t = A.s ∧ i = k
          · obtain ⟨rfl, rfl⟩ := e1
            simp only [n1, n2, n3, n4, n5, n6, n7, n8, n9, hA.xt, hA.xc, hA.xs, hA.yt, hA.yc,
              hA.ys, hA.tc, hA.ts, hA.cs, nk, nk', and_true, and_false, false_and, true_and,
              and_self, if_true, if_false, ht, hs, hc, Bool.false_xor]
          · by_cases e2 : t = A.t ∧ i = k
            · obtain ⟨rfl, rfl⟩ := e2
              simp only [n1, n2, n3, n4, n5, n6, n7, n8, n9, hA.xt, hA.xc, hA.xs, hA.yt, hA.yc,
                hA.ys, hA.tc, hA.ts, hA.cs, nk, nk', and_true, and_false, false_and, true_and,
                and_self, if_true, if_false, ht, hs, hc, Bool.false_xor]
            · by_cases e3 : t = A.c ∧ i = k + 1
              · obtain ⟨rfl, rfl⟩ := e3
                simp only [n1, n2, n3, n4, n5, n6, n7, n8, n9, hA.xt, hA.xc, hA.xs, hA.yt,
                  hA.yc, hA.ys, hA.tc, hA.ts, hA.cs, nk, nk', and_true, and_false, false_and,
                  true_and, and_self, if_true, if_false, ht, hs, hc, Bool.false_xor]
              · simp only [if_neg e1, if_neg e2, if_neg e3]
        refine ⟨fun i hi => ?_, fun t i a b c => ?_, fun i hi => ?_, fun i hi => ?_, ?_,
          fun i hi => ?_⟩
        · rw [Function.comp_apply, key]
          by_cases e : i = k
          · rw [if_pos ⟨rfl, e⟩, e, testBit_add_carry, hx, hy, h5]
          · rw [if_neg (fun h => e h.2), if_neg (fun h => hA.ts h.1.symm),
              if_neg (fun h => hA.cs h.1.symm)]
            exact h1 i (by omega)
        · rw [Function.comp_apply, key, if_neg (fun h => c h.1), if_neg (fun h => a h.1),
            if_neg (fun h => b h.1)]
          exact h2 t i a b c
        · rw [Function.comp_apply, key, if_neg (fun h => by omega),
            if_neg (fun h => hA.ts h.1.symm), if_neg (fun h => hA.cs h.1.symm)]
          exact h3 i (by omega)
        · rw [Function.comp_apply, key, if_neg (fun h => hA.ts h.1),
            if_neg (fun h => by omega), if_neg (fun h => hA.tc h.1)]
          exact h4 i (by omega)
        · rw [Function.comp_apply, key, if_neg (fun h => hA.cs h.1),
            if_neg (fun h => hA.tc h.1.symm), if_pos ⟨rfl, rfl⟩, carry_succ, hx, hy, h5]
        · rw [Function.comp_apply, key, if_neg (fun h => hA.cs h.1),
            if_neg (fun h => hA.tc h.1.symm), if_neg (fun h => by omega)]
          exact h6 i (by omega)
  obtain ⟨f, hf, hv⟩ := main n le_rfl
  exact ⟨f, hf, fun v hz => ⟨(hv v hz).1, (hv v hz).2.1, (hv v hz).2.2.1⟩⟩

/-! #### Position-wise operations -/

/-- Do `op i` for every position `i` in `S`, all at once. -/
noncomputable def atEach (R : Reg Φ T w) (S : Finset ℕ) (op : ℕ → (I → Bool) → (I → Bool)) :
    (I → Bool) → (I → Bool) :=
  runList op S.toList

lemma Reg.W_at (R : Reg Φ T w) {i : ℕ} (hi : i < w) : {x | ∃ t, x = R.f t i} ⊆ R.W := by
  rintro x ⟨t, rfl⟩
  exact R.mem t hi

/-- Position-wise operations run in parallel. -/
lemma Reg.eachCl (hΦ : Function.Injective Φ) (R : Reg Φ T w) (S : Finset ℕ) (hS : ∀ i ∈ S, i < w)
    (op : ℕ → (I → Bool) → (I → Bool)) (d : ℕ)
    (h : ∀ i ∈ S, Cl Φ {x | ∃ t, x = R.f t i} d (op i)) :
    Cl Φ R.W d (atEach R S op) := by
  classical
  have hdis : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      Disjoint {x | ∃ t, x = R.f t a} {x | ∃ t, x = R.f t b} := by
    intro a ha b hb hab
    refine Set.disjoint_left.2 ?_
    rintro x ⟨t, rfl⟩ ⟨t', e⟩
    exact hab (R.inj _ _ _ _ (hS a ha) (hS b hb) e).2
  have hp := Cl.par hΦ S (fun i => {x | ∃ t, x = R.f t i}) op d hdis h
  have hsub : (⋃ a ∈ S, {x | ∃ t, x = R.f t a}) ⊆ R.W :=
    Set.iUnion₂_subset fun a ha => R.W_at (hS a ha)
  refine (hp.mono hsub le_rfl).congr (fun s => ?_) (fun _ => rfl)
  unfold atEach
  have key : ∀ l : List ℕ, l.Nodup → (∀ i ∈ l, i ∈ S) → ∀ s,
      runList op l s = parF l.toFinset (fun i => {x | ∃ t, x = R.f t i}) op s := by
    intro l
    induction l with
    | nil =>
      intro _ _ s
      funext x
      rw [parF_off s (by simp)]
      rfl
    | cons a l ih =>
      intro hnd hsub s
      have hal := (List.nodup_cons.1 hnd).1
      have haS := hsub a List.mem_cons_self
      have hlS : ∀ i ∈ l, i ∈ S := fun i hi => hsub i (List.mem_cons_of_mem _ hi)
      have d1 : ∀ x ∈ l.toFinset, ∀ y ∈ l.toFinset, x ≠ y →
          Disjoint {z | ∃ t, z = R.f t x} {z | ∃ t, z = R.f t y} := fun x hx y hy =>
        hdis x (hlS x (List.mem_toFinset.1 hx)) y (hlS y (List.mem_toFinset.1 hy))
      have d2 : ∀ x ∈ (a :: l).toFinset, ∀ y ∈ (a :: l).toFinset, x ≠ y →
          Disjoint {z | ∃ t, z = R.f t x} {z | ∃ t, z = R.f t y} := fun x hx y hy =>
        hdis x (hsub x (List.mem_toFinset.1 hx)) y (hsub y (List.mem_toFinset.1 hy))
      show runList op l (op a s) = _
      rw [ih (List.nodup_cons.1 hnd).2 hlS]
      funext x
      by_cases hxa : ∃ t, x = R.f t a
      · rw [parF_mem d2 (a := a) (by simp) s hxa, parF_off]
        intro b hb
        have hbl := List.mem_toFinset.1 hb
        exact Set.disjoint_left.1 (hdis a haS b (hlS b hbl) fun e => hal (e ▸ hbl)) hxa
      · by_cases hxl : ∃ b ∈ l.toFinset, ∃ t, x = R.f t b
        · obtain ⟨b, hb, hxb⟩ := hxl
          have hbl := List.mem_toFinset.1 hb
          rw [parF_mem d1 hb _ hxb, parF_mem d2 (a := b) (by simp [hbl]) s hxb]
          exact ((h b (hlS b hbl)).loc (op a s) s fun j hj =>
            (h a haS).keep s j fun hja =>
              Set.disjoint_left.1 (hdis a haS b (hlS b hbl) fun e => hal (e ▸ hbl)) hja hj).1
            x hxb
        · push Not at hxl
          rw [parF_off, parF_off]
          · exact (h a haS).keep s x hxa
          · intro b hb
            rcases List.mem_cons.1 (List.mem_toFinset.1 hb) with rfl | hb
            · exact hxa
            · rintro ⟨t, ht⟩
              exact hxl b (List.mem_toFinset.2 hb) t ht
          · intro b hb
            rintro ⟨t, ht⟩
            exact hxl b hb t ht
  rw [key S.toList S.nodup_toList (fun i hi => Finset.mem_toList.1 hi), Finset.toList_toFinset]

lemma acts_each (R : Reg Φ T w) (S : Finset ℕ) (op : ℕ → (I → Bool) → (I → Bool))
    (f : ℕ → (T → ℕ → Bool) → (T → ℕ → Bool)) (g : ℕ → (T → Bool) → (T → Bool))
    (h : ∀ i ∈ S, Acts R (op i) (f i))
    (hf : ∀ i ∈ S, ∀ v t i', f i v t i' = if i' = i then g i (fun t => v t i) t else v t i') :
    Acts R (atEach R S op) (fun v t i => if i ∈ S then g i (fun t => v t i) t else v t i) := by
  classical
  have key : ∀ l : List ℕ, l.Nodup → (∀ i ∈ l, i ∈ S) → ∀ v : T → ℕ → Bool,
      l.foldl (fun v a => f a v) v =
        fun t i => if i ∈ l then g i (fun t => v t i) t else v t i := by
    intro l
    induction l with
    | nil => intro _ _ v; simp
    | cons a l ih =>
      intro hnd hsub v
      have hal := (List.nodup_cons.1 hnd).1
      have haS := hsub a List.mem_cons_self
      rw [List.foldl_cons, ih (List.nodup_cons.1 hnd).2
        (fun i hi => hsub i (List.mem_cons_of_mem _ hi))]
      funext t i
      by_cases hia : i = a
      · subst hia
        rw [if_neg hal, if_pos List.mem_cons_self, hf _ haS, if_pos rfl]
      · have e : (fun t => f a v t i) = fun t => v t i := by
          funext t'
          rw [hf a haS, if_neg hia]
        by_cases hil : i ∈ l
        · rw [if_pos hil, if_pos (List.mem_cons_of_mem _ hil), e]
        · rw [if_neg hil, if_neg (by simp [hia, hil]), hf a haS, if_neg hia]
  have := acts_runList op f S.toList (R := R) fun i hi => h i (Finset.mem_toList.1 hi)
  have e : (fun v => S.toList.foldl (fun v a => f a v) v) =
      fun (v : T → ℕ → Bool) t i => if i ∈ S then g i (fun t => v t i) t else v t i := by
    funext v
    rw [key _ S.nodup_toList (fun i hi => Finset.mem_toList.1 hi)]
    simp only [Finset.mem_toList]
  rw [e] at this
  exact this

/-- Copy (XOR) register `a` into register `b` at all positions of `S`. -/
noncomputable def copyF (R : Reg Φ T w) (S : Finset ℕ) (a b : T) : (I → Bool) → (I → Bool) :=
  atEach R S fun i => xorg (R.f b i) fun s => s (R.f a i)

lemma Reg.copyCl (hΦ : Function.Injective Φ) (R : Reg Φ T w) (S : Finset ℕ) (hS : ∀ i ∈ S, i < w)
    (a b : T) (hab : a ≠ b) : Cl Φ R.W 1 (copyF R S a b) := by
  refine Reg.eachCl hΦ R S hS _ 1 fun i hi => ?_
  have hiw := hS i hi
  exact Cl.cnot hΦ _ _ (R.ne hiw hiw (Or.inl hab)) (R.adj _ _ _ _ hiw hiw (by omega) (by omega))
    ⟨a, rfl⟩ ⟨b, rfl⟩

lemma acts_copy (R : Reg Φ T w) (S : Finset ℕ) (hS : ∀ i ∈ S, i < w) (a b : T) :
    Acts R (copyF R S a b)
      (fun v t i => if i ∈ S ∧ t = b then xor (v t i) (v a i) else v t i) := by
  have := acts_each R S (fun i => xorg (R.f b i) fun s => s (R.f a i))
    (fun i v => bx v b i (v a i)) (fun _ c t => if t = b then xor (c t) (c a) else c t)
    (fun i hi => acts_cnot R a b i i (hS i hi) (hS i hi)) (by
      intro i _ v t i'
      unfold bx
      by_cases h : i' = i
      · subst h; simp
      · simp [h])
  have e : (fun (v : T → ℕ → Bool) t i => if i ∈ S then
        (if t = b then xor (v t i) (v a i) else v t i) else v t i) =
      fun v t i => if i ∈ S ∧ t = b then xor (v t i) (v a i) else v t i := by
    funext v t i
    rw [ite_and]
  rw [e] at this
  exact this

/-- Exchange the registers `a` and `b` at all positions of `S`. -/
noncomputable def swapF (R : Reg Φ T w) (S : Finset ℕ) (a b : T) : (I → Bool) → (I → Bool) :=
  atEach R S fun i s => s ∘ Equiv.swap (R.f a i) (R.f b i)

lemma Reg.swapCl (hΦ : Function.Injective Φ) (R : Reg Φ T w) (S : Finset ℕ) (hS : ∀ i ∈ S, i < w)
    (a b : T) (hab : a ≠ b) : Cl Φ R.W 3 (swapF R S a b) := by
  refine Reg.eachCl hΦ R S hS _ 3 fun i hi => ?_
  have hiw := hS i hi
  exact Cl.swap hΦ _ _ (R.ne hiw hiw (Or.inl hab))
    (R.adj _ _ _ _ hiw hiw (by omega) (by omega)) (R.adj _ _ _ _ hiw hiw (by omega) (by omega))
    ⟨a, rfl⟩ ⟨b, rfl⟩

lemma acts_swap (R : Reg Φ T w) (S : Finset ℕ) (hS : ∀ i ∈ S, i < w) (a b : T) :
    Acts R (swapF R S a b)
      (fun v t i => if i ∈ S then v (Equiv.swap a b t) i else v t i) := by
  refine acts_each R S _ (fun i v t i' => if i' = i then v (Equiv.swap a b t) i else v t i')
    (fun _ c t => c (Equiv.swap a b t)) (fun i hi => ?_) (fun i _ v t i' => rfl)
  have hiw := hS i hi
  refine ⟨fun s x hx => ?_, fun s v h t i' hi' => ?_⟩
  · show s (Equiv.swap (R.f a i) (R.f b i) x) = s x
    rw [Equiv.swap_apply_of_ne_of_ne (hx a i hiw) (hx b i hiw)]
  · show s (Equiv.swap (R.f a i) (R.f b i) (R.f t i')) = _
    dsimp only
    by_cases e : i' = i
    · rw [if_pos e, e]
      have : Equiv.swap (R.f a i) (R.f b i) (R.f t i) = R.f (Equiv.swap a b t) i := by
        have inj : Function.Injective fun t => R.f t i := fun x y h => (R.inj _ _ _ _ hiw hiw h).1
        exact inj.swap_apply a b t
      rw [this, h _ _ hiw]
    · rw [if_neg e]
      have n1 : R.f t i' ≠ R.f a i := R.ne hi' hiw (Or.inr e)
      have n2 : R.f t i' ≠ R.f b i := R.ne hi' hiw (Or.inr e)
      rw [Equiv.swap_apply_of_ne_of_ne n1 n2, h _ _ hi']

end OptLocalHamSim.Dev.Ctl
end

section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace OptLocalHamSim.Dev.Ctl

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T5 OptLocalHamSim.Dev.T16

/-- The register names. -/
inductive Tp (m B : ℕ)
  | sX | sA | sJ | sP | sY | sZ
  | rI | rA | rJ | rY | rZ | rC (k : Fin m)
  | cJ | cD | cB | cQ
  | tmp (i : Fin 18)
  | wB
  | acc | pacc | s1 | s2 | uJ | vJ | uZ | vZ
  | F (b : Fin B) | busU (b : Fin B) | busV (b : Fin B) | fc (k : Fin m)
  deriving DecidableEq, Fintype

/-- The numerical parameters of the machine. -/
structure Prm where
  w : ℕ
  Nr : ℕ
  G : ℕ
  a : ℕ
  mj : ℕ
  nb : ℕ
  nt : ℕ
  N : ℕ
  r : ℕ
  p : ℕ

abbrev Prm.n (P : Prm) : ℕ := P.Nr * P.w

structure Prm.Good (P : Prm) (m : ℕ) : Prop where
  w0 : 0 < P.w
  a_lt : P.a < P.w
  mj_lt : P.mj < P.w
  nb_lt : P.nb < P.w
  nt_lt : P.nt < P.w
  mj_le : P.mj ≤ P.nt
  nb0 : 0 < P.nb
  nt0 : 0 < P.nt
  N_lt : P.N < 2 ^ P.nb
  r_le : P.r ≤ P.N
  r0 : 0 < P.r
  Nr_ge : 2 * (P.N * (m + 1)) + 1 ≤ P.Nr
  G_le : P.G ≤ P.Nr

variable {D q K : ℕ} {L : Fin D → ℕ} {m B : ℕ} {H : Type} [Fintype H] [DecidableEq H]
variable {P : Prm} [NeZero P.n]

abbrev Ix (m B : ℕ) (H : Type) (P : Prm) : Type := Tp m B × H × ZMod P.n

/-- A placement of the registers on the lattice: ring neighbours are lattice neighbours. -/
structure Mach (Φ : Ix m B H P → Wire L q K) : Prop where
  inj : Function.Injective Φ
  near : ∀ t t' h (r r' : ZMod P.n),
    (r' = r ∨ r' = r + 1 ∨ r' = r - 1 ∨ r' = -1 - r ∨ r' = -r) → Adj Φ (t, h, r) (t', h, r')

variable {Φ : Ix m B H P → Wire L q K}

lemma cast_inj_lt {n i j : ℕ} (hi : i < n) (hj : j < n) (h : (i : ZMod n) = j) : i = j := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at this

lemma w_le_n (hP : P.Good m) : P.w ≤ P.n :=
  Nat.le_mul_of_pos_left _ (by have := hP.Nr_ge; omega)

/-- The block of `w` ring positions starting at `c` on the line `h`. -/
def blk (hM : Mach Φ) (hP : P.Good m) (h : H) (c : ZMod P.n) : Reg Φ (Tp m B) P.w where
  f t i := (t, h, c + (i : ZMod P.n))
  inj t t' i j hi hj e := by
    simp only [Prod.mk.injEq, true_and, add_right_inj] at e
    exact ⟨e.1, cast_inj_lt (lt_of_lt_of_le hi (w_le_n hP)) (lt_of_lt_of_le hj (w_le_n hP)) e.2⟩
  adj t t' i j _ _ h1 h2 := by
    refine hM.near _ _ _ _ _ ?_
    have : j = i ∨ j = i + 1 ∨ i = j + 1 := by omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by push_cast; ring))
    · exact Or.inr (Or.inr (Or.inl (by push_cast; ring)))

lemma blk_f (hM : Mach Φ) (hP : P.Good m) (h : H) (c : ZMod P.n) (t : Tp m B) (i : ℕ) :
    (blk hM hP h c).f t i = (t, h, c + (i : ZMod P.n)) := rfl

/-! ### Records -/

/-- The position of offset `i` of record `τ`. -/
def rec (P : Prm) (τ i : ℕ) : ZMod P.n := -((τ * P.w : ℕ) : ZMod P.n) + (i : ZMod P.n)

def rbase (P : Prm) (τ : ℕ) : ZMod P.n := -((τ * P.w : ℕ) : ZMod P.n)

lemma rec_eq (τ i : ℕ) : rec P τ i = rbase P τ + (i : ZMod P.n) := rfl

lemma rec_inj {τ τ' i i' : ℕ} (hτ : τ < P.Nr) (hτ' : τ' < P.Nr) (hi : i < P.w) (hi' : i' < P.w)
    (h : rec P τ i = rec P τ' i') : τ = τ' ∧ i = i' := by
  have e : ((i + τ' * P.w : ℕ) : ZMod P.n) = ((i' + τ * P.w : ℕ) : ZMod P.n) := by
    unfold rec at h
    push_cast at h ⊢
    linear_combination h
  have hb : ∀ j σ, j < P.w → σ < P.Nr → j + σ * P.w < P.n := by
    intro j σ hj hσ
    have h2 : (σ + 1) * P.w ≤ P.Nr * P.w := Nat.mul_le_mul_right _ hσ
    rw [Nat.add_mul, one_mul] at h2
    show j + σ * P.w < P.Nr * P.w
    omega
  have e' := cast_inj_lt (hb i τ' hi hτ') (hb i' τ hi' hτ) e
  have h1 := congrArg (· % P.w) e'
  have h2 := congrArg (· / P.w) e'
  have hw : 0 < P.w := by omega
  simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at h1
  simp only [Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hi',
    Nat.zero_add] at h2
  exact ⟨h2.symm, h1⟩

/-! ### Rotating tapes -/

/-- Move the content of the tapes in `S` forward by `k` positions. -/
def trot (S : Finset (Tp m B)) (k : ℕ) (s : Ix m B H P → Bool) : Ix m B H P → Bool :=
  fun x => if x.1 ∈ S then s (x.1, x.2.1, x.2.2 - (k : ZMod P.n)) else s x

lemma trot_zero (S : Finset (Tp m B)) (s : Ix m B H P → Bool) : trot S 0 s = s := by
  funext x
  simp [trot]

lemma trot_add (S : Finset (Tp m B)) (k l : ℕ) (s : Ix m B H P → Bool) :
    trot S l (trot S k s) = trot S (k + l) s := by
  funext x
  unfold trot
  by_cases h : x.1 ∈ S
  · simp only [if_pos h]
    congr 3
    push_cast; ring
  · simp only [if_neg h]

lemma trotCl (hM : Mach Φ) (S : Finset (Tp m B)) : ∀ k : ℕ,
    Cl Φ Set.univ (k * 6) (trot S k : (Ix m B H P → Bool) → _) := by
  have one : Cl Φ Set.univ 6 (trot S 1 : (Ix m B H P → Bool) → _) := by
    let ρ : Tp m B × H → ZMod P.n → Ix m B H P := fun a r => (a.1, a.2, r)
    have hρ : ∀ a, Function.Injective (ρ a) := fun a x y h =>
      (Prod.mk.inj (Prod.mk.inj h).2).2
    let A : Finset (Tp m B × H) := S ×ˢ Finset.univ
    have hdis : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint (Set.range (ρ a)) (Set.range (ρ b)) := by
      intro a _ b _ hab
      refine Set.disjoint_left.2 ?_
      rintro x ⟨r, rfl⟩ ⟨r', h⟩
      simp only [ρ, Prod.mk.injEq] at h
      exact hab (Prod.ext h.1.symm h.2.1.symm)
    have each : ∀ a ∈ A, Cl Φ (Set.range (ρ a)) 6 (rot (ρ a)) := by
      intro a _
      refine Cl.rot hM.inj (hρ a) (fun r => ?_) (fun r => ?_)
      · exact hM.near _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact hM.near _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    refine ((Cl.par hM.inj A _ _ 6 hdis each).mono (Set.subset_univ _) le_rfl).congr
      (fun s => ?_) (fun _ => rfl)
    funext x
    obtain ⟨t, h, r⟩ := x
    unfold trot
    by_cases ht : t ∈ S
    · rw [if_pos ht, parF_mem hdis (a := (t, h)) (by simp [A, ht]) s ⟨r, rfl⟩,
        show (t, h, r) = ρ (t, h) r from rfl, rot_img (hρ _)]
      simp [ρ]
    · rw [if_neg ht, parF_off]
      intro a ha
      rintro ⟨r', e⟩
      simp only [ρ, Prod.mk.injEq] at e
      exact ht (e.1 ▸ (Finset.mem_product.1 ha).1)
  intro k
  induction k with
  | zero =>
    refine (Run.id hM.inj _ _).congr (fun s => ?_) (fun _ => rfl)
    rw [trot_zero]; rfl
  | succ k ih =>
    refine ((Cl.comp hM.inj ih one).mono subset_rfl (by omega)).congr (fun s => ?_)
      (fun _ => rfl)
    rw [Function.comp_apply, trot_add]

/-- The inverse rotation. -/
def trotInv (S : Finset (Tp m B)) (k : ℕ) (s : Ix m B H P → Bool) : Ix m B H P → Bool :=
  fun x => if x.1 ∈ S then s (x.1, x.2.1, x.2.2 + (k : ZMod P.n)) else s x

lemma trotInvCl (hM : Mach Φ) (S : Finset (Tp m B)) (k : ℕ) :
    Cl Φ Set.univ (k * 6) (trotInv S k : (Ix m B H P → Bool) → _) := by
  refine Cl.inv hM.inj (trotCl hM S k) (fun s => ?_) (fun s => ?_)
  all_goals
    funext x
    unfold trot trotInv
    by_cases h : x.1 ∈ S
    · simp [h]
    · simp [h]

/-! ### Column operations -/

/-- XOR a function of the column into register `tg` at all positions of `S`. -/
noncomputable def eachXor {w : ℕ} {T : Type} [DecidableEq T] (R : Reg Φ T w) (S : Finset ℕ)
    (tg : T) (h : ℕ → (T → Bool) → Bool) : (Ix m B H P → Bool) → (Ix m B H P → Bool) :=
  atEach R S fun i => xorg (R.f tg i) fun s => h i fun t => s (R.f t i)

lemma eachXor_val {w : ℕ} {T : Type} [DecidableEq T] (R : Reg Φ T w) (S : Finset ℕ)
    (hS : ∀ i ∈ S, i < w) (tg : T) (h : ℕ → (T → Bool) → Bool) (s : Ix m B H P → Bool) :
    (∀ t i, i < w → eachXor R S tg h s (R.f t i) =
      if i ∈ S ∧ t = tg then xor (s (R.f t i)) (h i fun t => s (R.f t i)) else s (R.f t i)) ∧
    (∀ x, (∀ i ∈ S, x ≠ R.f tg i) → eachXor R S tg h s x = s x) := by
  have key : ∀ l : List ℕ, l.Nodup → (∀ i ∈ l, i < w) → ∀ s : Ix m B H P → Bool,
      (∀ t i, i < w → runList (fun i => xorg (R.f tg i) fun s => h i fun t => s (R.f t i)) l s
        (R.f t i) = if i ∈ l ∧ t = tg then xor (s (R.f t i)) (h i fun t => s (R.f t i))
          else s (R.f t i)) ∧
      (∀ x, (∀ i ∈ l, x ≠ R.f tg i) →
        runList (fun i => xorg (R.f tg i) fun s => h i fun t => s (R.f t i)) l s x = s x) := by
    intro l
    induction l with
    | nil => intro _ _ s; exact ⟨fun t i _ => by simp [runList], fun _ _ => rfl⟩
    | cons a l ih =>
      intro hnd hlt s
      have hal := (List.nodup_cons.1 hnd).1
      have haw := hlt a List.mem_cons_self
      obtain ⟨h1, h2⟩ := ih (List.nodup_cons.1 hnd).2
        (fun i hi => hlt i (List.mem_cons_of_mem _ hi))
        (xorg (R.f tg a) (fun s => h a fun t => s (R.f t a)) s)
      refine ⟨fun t i hi => ?_, fun x hx => ?_⟩
      · simp only [runList]
        rw [h1 t i hi]
        have off : i ≠ a → ∀ t' : T, xorg (R.f tg a) (fun s => h a fun t => s (R.f t a)) s
            (R.f t' i) = s (R.f t' i) := by
          intro hne t'
          rw [xorg_apply, if_neg (R.ne hi haw (Or.inr hne))]
        by_cases hia : i = a
        · subst hia
          rw [if_neg (fun hh => hal hh.1), xorg_apply]
          by_cases ht : t = tg
          · rw [ht, if_pos rfl, if_pos ⟨List.mem_cons_self, rfl⟩]
          · rw [if_neg (R.ne hi hi (Or.inl ht)), if_neg (fun hh => ht hh.2)]
        · have e : (fun t' => xorg (R.f tg a) (fun s => h a fun t => s (R.f t a)) s (R.f t' i)) =
              fun t' => s (R.f t' i) := funext (off hia)
          rw [e, off hia]
          exact if_congr (by simp [hia]) rfl rfl
      · simp only [runList]
        rw [h2 x (fun i hi => hx i (List.mem_cons_of_mem _ hi)), xorg_apply,
          if_neg (hx a List.mem_cons_self)]
  obtain ⟨h1, h2⟩ := key S.toList S.nodup_toList (fun i hi => hS i (Finset.mem_toList.1 hi)) s
  refine ⟨fun t i hi => ?_, fun x hx => h2 x fun i hi => hx i (Finset.mem_toList.1 hi)⟩
  rw [show eachXor R S tg h s = _ from rfl]
  unfold eachXor atEach
  rw [h1 t i hi]
  simp only [Finset.mem_toList]

lemma eachXorCl {w : ℕ} {T : Type} [DecidableEq T] (hM : Mach Φ) (R : Reg Φ T w) (S : Finset ℕ)
    (hS : ∀ i ∈ S, i < w) (tg : T) (h : ℕ → (T → Bool) → Bool) (d : ℕ)
    (hc : ∀ i ∈ S, Cl Φ {x | ∃ t, x = R.f t i} d
      (xorg (R.f tg i) fun s => h i fun t => s (R.f t i))) :
    Cl Φ Set.univ d (eachXor R S tg h) :=
  (Reg.eachCl hM.inj R S hS _ d hc).mono (Set.subset_univ _) le_rfl

/-! ### Block steps, as programs on the whole register state

Each lemma gives the new value of every register in terms of the old ones. -/

section Steps

variable (hM : Mach Φ) (hP : P.Good m) (h : H) (c : ZMod P.n)

/-- `F` is a program of depth `d` which, on the block `(h, c)`, acts by `f` provided `Q` holds, and
changes nothing outside the block. -/
def Does (F : (Ix m B H P → Bool) → (Ix m B H P → Bool)) (d : ℕ)
    (Q : (Tp m B → ℕ → Bool) → Prop)
    (R : (Tp m B → ℕ → Bool) → (Tp m B → ℕ → Bool) → Prop) : Prop :=
  Cl Φ Set.univ d F ∧
  (∀ s x, (∀ t i, i < P.w → x ≠ (blk hM hP h c).f t i) → F s x = s x) ∧
  (∀ s, Q (fun t i => s ((blk hM hP h c).f t i)) →
    R (fun t i => s ((blk hM hP h c).f t i)) (fun t i => F s ((blk hM hP h c).f t i)))

lemma Does.comp {F G : (Ix m B H P → Bool) → (Ix m B H P → Bool)} {d e : ℕ}
    {Q1 Q2 : (Tp m B → ℕ → Bool) → Prop}
    {R1 R2 R : (Tp m B → ℕ → Bool) → (Tp m B → ℕ → Bool) → Prop}
    (hF : Does hM hP h c F d Q1 R1) (hG : Does hM hP h c G e Q2 R2)
    (hQ : ∀ v v', Q1 v → R1 v v' → Q2 v')
    (hR : ∀ v v' v'', Q1 v → R1 v v' → R2 v' v'' → R v v'') :
    Does hM hP h c (G ∘ F) (d + e) Q1 R := by
  refine ⟨Cl.comp hM.inj hF.1 hG.1, fun s x hx => ?_, fun s hs => ?_⟩
  · exact (hG.2.1 _ x hx).trans (hF.2.1 s x hx)
  · have h1 := hF.2.2 s hs
    have h2 := hG.2.2 (F s) (hQ _ _ hs h1)
    exact hR _ _ _ hs h1 h2

/-- Facts about register values only for offsets `< w`. -/
lemma does_of_acts {F : (Ix m B H P → Bool) → (Ix m B H P → Bool)} {d : ℕ}
    {f : (Tp m B → ℕ → Bool) → (Tp m B → ℕ → Bool)}
    {Q : (Tp m B → ℕ → Bool) → Prop}
    {R : (Tp m B → ℕ → Bool) → (Tp m B → ℕ → Bool) → Prop}
    (hc : Cl Φ (blk hM hP h c).W d F) (ha : Acts (blk hM hP h c) F f)
    (hR : ∀ v v', Q v → (∀ t i, i < P.w → v' t i = f v t i) → R v v') :
    Does hM hP h c F d Q R :=
  ⟨hc.mono (Set.subset_univ _) le_rfl, ha.1, fun s hs => hR _ _ hs fun t i hi =>
    ha.2 s _ (fun _ _ _ => rfl) t i hi⟩

/-- Position-wise XOR. -/
lemma does_each (S : Finset ℕ) (hS : ∀ i ∈ S, i < P.w) (tg : Tp m B)
    (g : ℕ → (Tp m B → Bool) → Bool) (d : ℕ)
    (hc : ∀ i ∈ S, Cl Φ {x | ∃ t, x = (blk hM hP h c).f t i} d
      (xorg ((blk hM hP h c).f tg i) fun s => g i fun t => s ((blk hM hP h c).f t i))) :
    Does hM hP h c (eachXor (blk hM hP h c) S tg g) d (fun _ => True)
      (fun v v' => ∀ t i, i < P.w → v' t i =
        if i ∈ S ∧ t = tg then xor (v t i) (g i fun t => v t i) else v t i) := by
  refine ⟨eachXorCl hM _ S hS tg g d hc, fun s x hx => ?_, fun s _ t i hi => ?_⟩
  · exact (eachXor_val _ S hS tg g s).2 x fun i hi => hx _ _ (hS i hi)
  · exact (eachXor_val _ S hS tg g s).1 t i hi

end Steps

end OptLocalHamSim.Dev.Ctl
end

section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace OptLocalHamSim.Dev.Ctl

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T5 OptLocalHamSim.Dev.T16

variable {D q K : ℕ} {L : Fin D → ℕ} {m B : ℕ} {H : Type} [Fintype H] [DecidableEq H]
variable {P : Prm} [NeZero P.n] {Φ : Ix m B H P → Wire L q K}
variable (hM : Mach Φ) (hP : P.Good m) (h : H) (c : ZMod P.n)

/-- The view of the block `(h, c)` in the state `s`. -/
def view (s : Ix m B H P → Bool) : Tp m B → ℕ → Bool := fun t i => s (t, h, c + (i : ZMod P.n))

lemma view_def (s : Ix m B H P → Bool) (t : Tp m B) (i : ℕ) :
    view h c s t i = s (t, h, c + (i : ZMod P.n)) := rfl

/-- A block program: depth `d`, changes nothing outside the block, and has the effect `R` under the
precondition `Q`. -/
structure Blk (F : (Ix m B H P → Bool) → (Ix m B H P → Bool)) (d : ℕ)
    (Q : (Tp m B → ℕ → Bool) → Prop)
    (R : (Tp m B → ℕ → Bool) → (Tp m B → ℕ → Bool) → Prop) : Prop where
  cl : Cl Φ Set.univ d F
  frame : ∀ s x, (∀ t i, i < P.w → x ≠ (t, h, c + (i : ZMod P.n))) → F s x = s x
  eff : ∀ s, Q (view h c s) → R (view h c s) (view h c (F s))

lemma blk_of_does {F : (Ix m B H P → Bool) → (Ix m B H P → Bool)} {d : ℕ}
    {Q : (Tp m B → ℕ → Bool) → Prop}
    {R : (Tp m B → ℕ → Bool) → (Tp m B → ℕ → Bool) → Prop}
    (hd : Does hM hP h c F d Q R) : Blk (Φ := Φ) h c F d Q R :=
  ⟨hd.1, hd.2.1, hd.2.2⟩

/-- Registers outside `S × ts` are unchanged. -/
def Same (ts : List (Tp m B)) (v v' : Tp m B → ℕ → Bool) : Prop :=
  ∀ t i, i < P.w → t ∉ ts → v' t i = v t i

include hM hP in
lemma b_cnot (S : Finset ℕ) (hS : ∀ i ∈ S, i < P.w) (a b : Tp m B) (hab : a ≠ b) :
    Blk (Φ := Φ) h c (eachXor (blk hM hP h c) S b fun _ col => col a) 1 (fun _ => True)
      (fun v v' => (∀ i < P.w, v' b i = if i ∈ S then xor (v b i) (v a i) else v b i) ∧
        Same (P := P) [b] v v') := by
  have d := blk_of_does hM hP h c (does_each hM hP h c S hS b (fun _ col => col a) 1 (by
    intro i hi
    have hiw := hS i hi
    exact Cl.cnot hM.inj _ _ ((blk hM hP h c).ne hiw hiw (Or.inl hab))
      ((blk hM hP h c).adj _ _ _ _ hiw hiw (by omega) (by omega)) ⟨a, rfl⟩ ⟨b, rfl⟩))
  refine ⟨d.cl, d.frame, fun s _ => ?_⟩
  have e := d.eff s trivial
  refine ⟨fun i hi => ?_, fun t i hi ht => ?_⟩
  · rw [e b i hi]
    exact if_congr (by simp) rfl rfl
  · rw [e t i hi, if_neg]
    rintro ⟨_, rfl⟩
    exact ht (List.mem_singleton_self _)

include hM hP in
lemma b_not (S : Finset ℕ) (hS : ∀ i ∈ S, i < P.w) (b : Tp m B) :
    Blk (Φ := Φ) h c (eachXor (blk hM hP h c) S b fun _ _ => true) 1 (fun _ => True)
      (fun v v' => (∀ i < P.w, v' b i = if i ∈ S then !(v b i) else v b i) ∧
        Same (P := P) [b] v v') := by
  have d := blk_of_does hM hP h c (does_each hM hP h c S hS b (fun _ _ => true) 1 (by
    intro i hi
    exact Cl.notg hM.inj _ ⟨b, rfl⟩))
  refine ⟨d.cl, d.frame, fun s _ => ?_⟩
  have e := d.eff s trivial
  refine ⟨fun i hi => ?_, fun t i hi ht => ?_⟩
  · rw [e b i hi]
    exact if_congr (by simp) (Bool.xor_true _) rfl
  · rw [e t i hi, if_neg]
    rintro ⟨_, rfl⟩
    exact ht (List.mem_singleton_self _)

include hM hP in
lemma b_toff (S : Finset ℕ) (hS : ∀ i ∈ S, i < P.w) (a a' b : Tp m B) (haa : a ≠ a')
    (hab : a ≠ b) (ha'b : a' ≠ b) :
    Blk (Φ := Φ) h c (eachXor (blk hM hP h c) S b fun _ col => col a && col a') 19
      (fun _ => True)
      (fun v v' => (∀ i < P.w, v' b i = if i ∈ S then xor (v b i) (v a i && v a' i)
        else v b i) ∧ Same (P := P) [b] v v') := by
  have d := blk_of_does hM hP h c (does_each hM hP h c S hS b (fun _ col => col a && col a') 19
    (by
      intro i hi
      have hiw := hS i hi
      exact Cl.toff hM.inj _ _ _ ((blk hM hP h c).ne hiw hiw (Or.inl haa))
        ((blk hM hP h c).ne hiw hiw (Or.inl ha'b)) ((blk hM hP h c).ne hiw hiw (Or.inl hab))
        ((blk hM hP h c).adj _ _ _ _ hiw hiw (by omega) (by omega))
        ((blk hM hP h c).adj _ _ _ _ hiw hiw (by omega) (by omega)) ⟨a, rfl⟩ ⟨a', rfl⟩ ⟨b, rfl⟩))
  refine ⟨d.cl, d.frame, fun s _ => ?_⟩
  have e := d.eff s trivial
  refine ⟨fun i hi => ?_, fun t i hi ht => ?_⟩
  · rw [e b i hi]
    exact if_congr (by simp) rfl rfl
  · rw [e t i hi, if_neg]
    rintro ⟨_, rfl⟩
    exact ht (List.mem_singleton_self _)

include hM hP in
lemma b_swap (S : Finset ℕ) (hS : ∀ i ∈ S, i < P.w) (a b : Tp m B) (hab : a ≠ b) :
    Blk (Φ := Φ) h c (swapF (blk hM hP h c) S a b) 3 (fun _ => True)
      (fun v v' => (∀ i < P.w, v' a i = if i ∈ S then v b i else v a i) ∧
        (∀ i < P.w, v' b i = if i ∈ S then v a i else v b i) ∧
        Same (P := P) [a, b] v v') := by
  have hc := Reg.swapCl hM.inj (blk hM hP h c) S hS a b hab
  have ha := acts_swap (blk hM hP h c) S hS a b
  refine ⟨hc.mono (Set.subset_univ _) le_rfl, ha.1, fun s _ => ?_⟩
  have e : ∀ t i, i < P.w → view h c (swapF (blk hM hP h c) S a b s) t i =
      if i ∈ S then view h c s (Equiv.swap a b t) i else view h c s t i := fun t i hi =>
    ha.2 s (view h c s) (fun _ _ _ => rfl) t i hi
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun t i hi ht => ?_⟩
  · rw [e a i hi, Equiv.swap_apply_left]
  · rw [e b i hi, Equiv.swap_apply_right]
  · rw [e t i hi, Equiv.swap_apply_of_ne_of_ne (fun h => ht (by simp [h]))
      (fun h => ht (by simp [h])), ite_self]

include hM hP in
lemma b_bcast (a b : Tp m B) (hab : a ≠ b) :
    Blk (Φ := Φ) h c (bcastF (blk hM hP h c) a b P.w) P.w
      (fun v => ∀ i < P.w, v b i = false)
      (fun v v' => (∀ i < P.w, v' b i = v a 0) ∧ Same (P := P) [b] v v') := by
  have hc := Reg.bcastCl hM.inj (blk hM hP h c) a b hab P.w le_rfl
  obtain ⟨f, ha, hf⟩ := acts_bcast (blk hM hP h c) a b hab P.w le_rfl
  refine ⟨hc.mono (Set.subset_univ _) le_rfl, ha.1, fun s hz => ?_⟩
  have e : ∀ t i, i < P.w → view h c (bcastF (blk hM hP h c) a b P.w s) t i =
      f (view h c s) t i := fun t i hi => ha.2 s (view h c s) (fun _ _ _ => rfl) t i hi
  obtain ⟨h1, h2⟩ := hf (view h c s) hz
  refine ⟨fun i hi => ?_, fun t i hi ht => ?_⟩
  · rw [e b i hi, h1 i hi]
  · rw [e t i hi, h2]
    exact Or.inl fun h => ht (by simp [h])

include hM hP in
lemma b_add (A : Add (Tp m B)) (hA : A.Good) (n : ℕ) (hn : n < P.w) :
    Blk (Φ := Φ) h c (addF (blk hM hP h c) A n) (n * 42)
      (fun v => ∀ i ≤ n, v A.t i = false ∧ v A.c i = false ∧ v A.s i = false)
      (fun v v' => (∀ i < n, v' A.s i = (bval v A.x n + bval v A.y n).testBit i) ∧
        (∀ i < P.w, n ≤ i → v' A.s i = v A.s i) ∧ Same (P := P) [A.t, A.c, A.s] v v') := by
  have hc := Reg.addCl hM.inj (blk hM hP h c) A hA n hn
  obtain ⟨f, ha, hf⟩ := acts_add (blk hM hP h c) A hA n hn
  refine ⟨hc.mono (Set.subset_univ _) le_rfl, ha.1, fun s hz => ?_⟩
  have e : ∀ t i, i < P.w → view h c (addF (blk hM hP h c) A n s) t i =
      f (view h c s) t i := fun t i hi => ha.2 s (view h c s) (fun _ _ _ => rfl) t i hi
  obtain ⟨h1, h2, h3⟩ := hf (view h c s) hz
  refine ⟨fun i hi => ?_, fun i hi hni => ?_, fun t i hi ht => ?_⟩
  · rw [e _ i (by omega), h1 i hi]
  · rw [e _ i hi, h3 i hni]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
    rw [e t i hi, h2 t i ht.1 ht.2.1 ht.2.2]

include hM hP in
/-- Filling the chain computes the equality test with `c0`. -/
lemma b_chain (acc inp : Tp m B) (hai : acc ≠ inp) (n : ℕ) (hn : n < P.w) (c0 : ℕ) :
    Blk (Φ := Φ) h c (downList (blk hM hP h c) acc inp c0 n) (n * 21)
      (fun v => ∀ i < n, v acc i = false)
      (fun v v' => (v' acc 0 = (v acc n && decide (∀ j < n, v inp j = c0.testBit j))) ∧
        Same (P := P) [acc] v v') := by
  have hc := Reg.downCl (blk hM hP h c) acc inp n hn hai hM.inj c0 n le_rfl
  have key : ∀ s : Ix m B H P → Bool, (∀ i < n, view h c s acc i = false) →
      downList (blk hM hP h c) acc inp c0 n s = chn (blk hM hP h c) acc inp n s c0 0 :=
    fun s hz => init_chn (blk hM hP h c) acc inp n hn hai s c0 hz
  refine ⟨hc.mono (Set.subset_univ _) le_rfl, fun s x hx => ?_, fun s hz => ?_⟩
  · have : ∀ l : List ℕ, (∀ i ∈ l, i < n) → ∀ s : Ix m B H P → Bool,
        runList (fun i => stepF (blk hM hP h c) acc inp c0 i) l s x = s x := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons a l ih =>
        intro hl s
        rw [runList, ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))]
        unfold stepF
        rw [xorg_apply, if_neg]
        exact hx acc a (lt_trans (hl a List.mem_cons_self) hn)
    exact this _ (fun i hi => List.mem_range.1 (List.mem_reverse.1 hi)) s
  · rw [key s hz]
    refine ⟨?_, fun t i hi ht => ?_⟩
    · by_cases h0 : 0 < n
      · have := chn_acc (blk hM hP h c) acc inp n hn s c0 0 0 h0
        rw [view_def]
        refine this.trans ?_
        rw [decide_eq_true le_rfl, Bool.true_and]
        unfold chainVal
        congr 1
        refine decide_eq_decide.2 ⟨fun h j hj => h j (Nat.zero_le _) hj, fun h j _ hj => h j hj⟩
      · have e : n = 0 := by omega
        subst e
        rw [view_def]
        have := chn_root (blk hM hP h c) acc inp 0 hn s c0 0
        refine this.trans ?_
        rw [decide_eq_true (fun j hj => absurd hj (Nat.not_lt_zero _)), Bool.and_true]
        rfl
    · refine chn_off _ _ _ _ _ _ _ fun j hj e => ?_
      exact ht (List.mem_singleton.2 ((blk hM hP h c).inj _ _ _ _ hi (lt_trans hj hn) e).1)

end OptLocalHamSim.Dev.Ctl
end

section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace OptLocalHamSim.Dev.Ctl

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T5 OptLocalHamSim.Dev.T16

variable {D q K : ℕ} {L : Fin D → ℕ} {m B : ℕ} {H : Type} [Fintype H] [DecidableEq H]
variable {P : Prm} [NeZero P.n] {Φ : Ix m B H P → Wire L q K}
variable (hM : Mach Φ) (hP : P.Good m) (h : H) (c : ZMod P.n)

/-! ### The block program of one slot -/

/-- The tape holding the bits `i < k` of the number `x`. -/
def bits (k x i : ℕ) : Bool := decide (i < k) && x.testBit i

/-- The tape holding `b` at position `0` only. -/
def at0 (b : Bool) (i : ℕ) : Bool := decide (i = 0) && b

def A1 : Add (Tp m B) := ⟨.cJ, .tmp 0, .tmp 1, .tmp 2, .tmp 3⟩
def A2 : Add (Tp m B) := ⟨.cB, .tmp 8, .tmp 9, .tmp 10, .tmp 11⟩
def A3 : Add (Tp m B) := ⟨.tmp 11, .tmp 12, .tmp 13, .tmp 14, .tmp 15⟩

lemma tmp_ne {i j : Fin 18} (h : i ≠ j) : (Tp.tmp i : Tp m B) ≠ Tp.tmp j := fun e =>
  h (Tp.tmp.inj e)

lemma A1_good : (A1 : Add (Tp m B)).Good := by
  constructor <;> simp [A1]
lemma A2_good : (A2 : Add (Tp m B)).Good := by
  constructor <;> simp [A2]
lemma A3_good : (A3 : Add (Tp m B)).Good := by
  constructor <;> simp [A3]

/-- The precondition of the slot program. -/
structure SlotPre (P : Prm) (j b J : ℕ) (dead q0 : Bool) (v : Tp m B → ℕ → Bool) : Prop where
  tmp : ∀ k i, i < P.w → v (.tmp k) i = false
  rI : ∀ i < P.w, v .rI i = false
  wB : ∀ i < P.w, v .wB i = false
  pacc : ∀ i < P.w, v .pacc i = false
  cJ : ∀ i < P.w, v .cJ i = bits P.nb j i
  cD : ∀ i < P.w, v .cD i = at0 dead i
  cQ : ∀ i < P.w, v .cQ i = at0 q0 i
  cB : ∀ i < P.w, v .cB i = bits P.nt b i
  rJ : ∀ i < P.w, v .rJ i = bits P.mj J i
  hj : j < 2 ^ P.nb
  hb : b < 2 ^ P.nt
  hJ : J < 2 ^ P.mj

def jnext (P : Prm) (j : ℕ) (X : Bool) : ℕ := (j + (!X).toNat) % 2 ^ P.nb

def bnext (P : Prm) (b J : ℕ) (X : Bool) : ℕ := if X then (b + J + P.p + 1) % 2 ^ P.nt else 0

/-- The effect of the slot program. -/
structure SlotPost (P : Prm) (j b J : ℕ) (dead : Bool) (v v' : Tp m B → ℕ → Bool) : Prop where
  cJ : ∀ i < P.w, v' .cJ i = bits P.nb (jnext P j (v .sX 0)) i
  cD : ∀ i < P.w, v' .cD i = at0 (dead || decide (jnext P j (v .sX 0) = P.r)) i
  cQ : ∀ i < P.w, v' .cQ i = at0 (!dead && !(v .sX 0)) i
  cB : ∀ i < P.w, v' .cB i = bits P.nt (bnext P b J (v .sX 0)) i
  rI : ∀ i < P.w, v' .rI i = (!dead && v .sX 0)
  wB : ∀ i < P.w, v' .wB i = bits P.nt (bnext P b J (v .sX 0)) i
  same : ∀ t i, i < P.w → t ≠ .cJ → t ≠ .cD → t ≠ .cQ → t ≠ .cB → t ≠ .rI → t ≠ .wB →
    (∀ k, t ≠ .tmp k) → t ≠ .pacc → v' t i = v t i

noncomputable def ST (P : Prm) : Finset ℕ := Finset.range P.nt

noncomputable def slotF (s : Ix m B H P → Bool) : Ix m B H P → Bool :=
  let R := blk hM hP h c
  let s := eachXor R {0} (.tmp 0) (fun _ col => col .sX) s
  let s := eachXor R {0} (.tmp 0) (fun _ _ => true) s
  let s := addF R A1 P.nb s
  let s := swapF R (Finset.range P.nb) .cJ (.tmp 3) s
  let s := eachXor R {P.nb} .pacc (fun _ _ => true) s
  let s := downList R .pacc .cJ P.r P.nb s
  let s := eachXor R {0} .cD (fun _ _ => true) s
  let s := eachXor R {0} (.tmp 5) (fun _ col => col .cD && col .sX) s
  let s := eachXor R {0} (.tmp 6) (fun _ col => col .cD) s
  let s := eachXor R {0} (.tmp 6) (fun _ col => col .cD && col .sX) s
  let s := eachXor R {0} (.tmp 7) (fun _ col => col .cD && col .pacc) s
  let s := eachXor R {0} .cD (fun _ _ => true) s
  let s := eachXor R {0} (.tmp 7) (fun _ col => col .cD) s
  let s := swapF R {0} .cD (.tmp 7) s
  let s := swapF R {0} .cQ (.tmp 6) s
  let s := bcastF R (.tmp 5) .rI P.w s
  let s := eachXor R (Finset.range P.mj) (.tmp 8) (fun _ col => col .rJ) s
  let s := addF R A2 P.nt s
  let s := eachXor R ((Finset.range P.nt).filter fun i => (P.p + 1).testBit i) (.tmp 12)
    (fun _ _ => true) s
  let s := addF R A3 P.nt s
  let s := bcastF R .sX (.tmp 16) P.w s
  let s := eachXor R (Finset.range P.nt) (.tmp 17) (fun _ col => col (.tmp 16) && col (.tmp 15)) s
  let s := swapF R (Finset.range P.nt) .cB (.tmp 17) s
  eachXor R (Finset.range P.nt) .wB (fun _ col => col .cB) s

def slotD (P : Prm) : ℕ := 400 * P.w + 400

include hP in
lemma lt_w_of_range {n i : ℕ} (hn : n < P.w) (hi : i ∈ Finset.range n) : i < P.w :=
  lt_trans (Finset.mem_range.1 hi) hn

set_option maxHeartbeats 4000000 in
lemma slot_spec (hr : P.r < 2 ^ P.nb) (j b J : ℕ) (dead q0 : Bool) :
    Blk (Φ := Φ) h c (slotF hM hP h c) (slotD P) (SlotPre P j b J dead q0)
      (SlotPost P j b J dead) := by
  have hw := hP.w0
  have h0w : ∀ i ∈ ({0} : Finset ℕ), i < P.w := fun i hi => by
    rw [Finset.mem_singleton] at hi; omega
  have hnbw : ∀ i ∈ ({P.nb} : Finset ℕ), i < P.w := fun i hi => by
    rw [Finset.mem_singleton] at hi; have := hP.nb_lt; omega
  have rnb : ∀ i ∈ Finset.range P.nb, i < P.w := fun i hi => lt_trans (Finset.mem_range.1 hi) hP.nb_lt
  have rnt : ∀ i ∈ Finset.range P.nt, i < P.w := fun i hi => lt_trans (Finset.mem_range.1 hi) hP.nt_lt
  have rmj : ∀ i ∈ Finset.range P.mj, i < P.w := fun i hi => lt_trans (Finset.mem_range.1 hi) hP.mj_lt
  have rfl' : ∀ i ∈ (Finset.range P.nt).filter (fun i => (P.p + 1).testBit i), i < P.w :=
    fun i hi => rnt i (Finset.mem_filter.1 hi).1
  have d1 := b_cnot (Φ := Φ) hM hP h c {0} h0w .sX (.tmp 0) (by simp)
  have d2 := b_not (Φ := Φ) hM hP h c {0} h0w (.tmp 0)
  have d3 := b_add (Φ := Φ) hM hP h c A1 A1_good P.nb hP.nb_lt
  have d4 := b_swap (Φ := Φ) hM hP h c (Finset.range P.nb) rnb .cJ (.tmp 3) (by simp)
  have d5 := b_not (Φ := Φ) hM hP h c {P.nb} hnbw .pacc
  have d6 := b_chain (Φ := Φ) hM hP h c .pacc .cJ (by simp) P.nb hP.nb_lt P.r
  have d7 := b_not (Φ := Φ) hM hP h c {0} h0w .cD
  have d8 := b_toff (Φ := Φ) hM hP h c {0} h0w .cD .sX (.tmp 5) (by simp) (by simp) (by simp)
  have d9 := b_cnot (Φ := Φ) hM hP h c {0} h0w .cD (.tmp 6) (by simp)
  have d10 := b_toff (Φ := Φ) hM hP h c {0} h0w .cD .sX (.tmp 6) (by simp) (by simp) (by simp)
  have d11 := b_toff (Φ := Φ) hM hP h c {0} h0w .cD .pacc (.tmp 7) (by simp) (by simp)
    (by simp)
  have d12 := b_not (Φ := Φ) hM hP h c {0} h0w .cD
  have d13 := b_cnot (Φ := Φ) hM hP h c {0} h0w .cD (.tmp 7) (by simp)
  have d14 := b_swap (Φ := Φ) hM hP h c {0} h0w .cD (.tmp 7) (by simp)
  have d15 := b_swap (Φ := Φ) hM hP h c {0} h0w .cQ (.tmp 6) (by simp)
  have d16 := b_bcast (Φ := Φ) hM hP h c (.tmp 5) .rI (by simp)
  have d17 := b_cnot (Φ := Φ) hM hP h c (Finset.range P.mj) rmj .rJ (.tmp 8) (by simp)
  have d18 := b_add (Φ := Φ) hM hP h c A2 A2_good P.nt hP.nt_lt
  have d19 := b_not (Φ := Φ) hM hP h c _ rfl' (.tmp 12)
  have d20 := b_add (Φ := Φ) hM hP h c A3 A3_good P.nt hP.nt_lt
  have d21 := b_bcast (Φ := Φ) hM hP h c .sX (.tmp 16) (by simp)
  have d22 := b_toff (Φ := Φ) hM hP h c (Finset.range P.nt) rnt (.tmp 16) (.tmp 15) (.tmp 17)
    (tmp_ne (by decide)) (tmp_ne (by decide)) (tmp_ne (by decide))
  have d23 := b_swap (Φ := Φ) hM hP h c (Finset.range P.nt) rnt .cB (.tmp 17) (by simp)
  have d24 := b_cnot (Φ := Φ) hM hP h c (Finset.range P.nt) rnt .cB .wB (by simp)
  constructor
  · have := Cl.comp hM.inj (Cl.comp hM.inj (Cl.comp hM.inj (Cl.comp hM.inj (Cl.comp hM.inj
      (Cl.comp hM.inj (Cl.comp hM.inj (Cl.comp hM.inj (Cl.comp hM.inj (Cl.comp hM.inj
      (Cl.comp hM.inj (Cl.comp hM.inj (Cl.comp hM.inj (Cl.comp hM.inj (Cl.comp hM.inj
      (Cl.comp hM.inj (Cl.comp hM.inj (Cl.comp hM.inj (Cl.comp hM.inj (Cl.comp hM.inj
      (Cl.comp hM.inj (Cl.comp hM.inj (Cl.comp hM.inj d1.cl d2.cl) d3.cl) d4.cl) d5.cl) d6.cl)
      d7.cl) d8.cl) d9.cl) d10.cl) d11.cl) d12.cl) d13.cl) d14.cl) d15.cl) d16.cl) d17.cl)
      d18.cl) d19.cl) d20.cl) d21.cl) d22.cl) d23.cl) d24.cl
    refine (this.mono subset_rfl ?_).congr (fun s => rfl) (fun _ => rfl)
    have a := hP.nb_lt
    have b := hP.nt_lt
    unfold slotD
    omega
  · intro s x hx
    unfold slotF
    rw [d24.frame _ _ hx, d23.frame _ _ hx, d22.frame _ _ hx, d21.frame _ _ hx,
      d20.frame _ _ hx, d19.frame _ _ hx, d18.frame _ _ hx, d17.frame _ _ hx,
      d16.frame _ _ hx, d15.frame _ _ hx, d14.frame _ _ hx, d13.frame _ _ hx,
      d12.frame _ _ hx, d11.frame _ _ hx, d10.frame _ _ hx, d9.frame _ _ hx,
      d8.frame _ _ hx, d7.frame _ _ hx, d6.frame _ _ hx, d5.frame _ _ hx, d4.frame _ _ hx,
      d3.frame _ _ hx, d2.frame _ _ hx, d1.frame _ _ hx]
  · intro s0 pre
    unfold slotF
    dsimp only
    have e1 := d1.eff s0 trivial
    generalize eachXor (blk hM hP h c) {0} (.tmp 0) (fun _ col => col .sX) s0 = s1 at *
    have e2 := d2.eff s1 trivial
    generalize eachXor (blk hM hP h c) {0} (.tmp 0) (fun _ _ => true) s1 = s2 at *
    obtain ⟨e1v, e1s⟩ := e1
    obtain ⟨e2v, e2s⟩ := e2
    set X := view h c s0 .sX 0 with hX
    -- values after the first two gates
    have s2tmp0 : ∀ i < P.w, view h c s2 (.tmp 0) i = at0 (!X) i := by
      intro i hi
      rw [e2v i hi, e1v i hi, pre.tmp 0 i hi]
      unfold at0
      by_cases h0 : i = 0
      · subst h0; simp [← hX]
      · simp [h0]
    have s2o : ∀ t i, i < P.w → t ≠ .tmp 0 → view h c s2 t i = view h c s0 t i := by
      intro t i hi ht
      rw [e2s t i hi (by simpa using ht), e1s t i hi (by simpa using ht)]
    have pre3 : ∀ i ≤ P.nb, view h c s2 (A1 : Add (Tp m B)).t i = false ∧
        view h c s2 (A1 : Add (Tp m B)).c i = false ∧
        view h c s2 (A1 : Add (Tp m B)).s i = false := by
      intro i hi
      have hiw : i < P.w := by have := hP.nb_lt; omega
      refine ⟨?_, ?_, ?_⟩ <;>
        exact (s2o _ i hiw (tmp_ne (by decide))).trans (pre.tmp _ i hiw)
    have e3 := d3.eff s2 pre3
    generalize addF (blk hM hP h c) A1 P.nb s2 = s3 at *
    obtain ⟨e3v, e3hi, e3s⟩ := e3
    have hsum : bval (view h c s2) (A1 : Add (Tp m B)).x P.nb +
        bval (view h c s2) (A1 : Add (Tp m B)).y P.nb = j + (!X).toNat := by
      have h1 : bval (view h c s2) (A1 : Add (Tp m B)).x P.nb = j := by
        rw [bval_testBit (view h c s2) _ P.nb j, Nat.mod_eq_of_lt pre.hj]
        intro i hi
        have hiw : i < P.w := lt_trans hi hP.nb_lt
        show view h c s2 .cJ i = _
        rw [s2o _ i hiw (by simp), pre.cJ i hiw]
        simp [bits, hi]
      have h2 : bval (view h c s2) (A1 : Add (Tp m B)).y P.nb = (!X).toNat := by
        rw [bval_testBit (view h c s2) _ P.nb (!X).toNat, Nat.mod_eq_of_lt]
        · have : 2 ^ 1 ≤ 2 ^ P.nb := Nat.pow_le_pow_right (by omega) hP.nb0
          have := Bool.toNat_le (!X)
          omega
        · intro i hi
          have hiw : i < P.w := lt_trans hi hP.nb_lt
          show view h c s2 (.tmp 0) i = _
          rw [s2tmp0 i hiw]
          unfold at0
          by_cases h0 : i = 0
          · subst h0
            cases X <;> rfl
          · rw [decide_eq_false h0, Bool.false_and]
            refine (Nat.testBit_eq_false_of_lt ?_).symm
            have := Bool.toNat_le (!X)
            have : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
            omega
      rw [h1, h2]
    have e4 := d4.eff s3 trivial
    generalize swapF (blk hM hP h c) (Finset.range P.nb) .cJ (.tmp 3) s3 = s4 at *
    obtain ⟨e4a, _, e4s⟩ := e4
    have s4cJ : ∀ i < P.w, view h c s4 .cJ i = bits P.nb (jnext P j X) i := by
      intro i hi
      rw [e4a i hi]
      unfold bits jnext
      by_cases hb2 : i < P.nb
      · rw [if_pos (Finset.mem_range.2 hb2)]
        show view h c s3 (A1 : Add (Tp m B)).s i = _
        rw [e3v i hb2, hsum, Nat.testBit_mod_two_pow]
        simp [hb2]
      · rw [if_neg (by simpa using hb2), decide_eq_false hb2, Bool.false_and,
          e3s _ i hi (by simp [A1]), s2o _ i hi (by simp), pre.cJ i hi]
        simp [bits, hb2]
    have s4o : ∀ t i, i < P.w → t ≠ .cJ → (∀ k, t ≠ .tmp k) → view h c s4 t i = view h c s0 t i := by
      intro t i hi h1 h2
      rw [e4s t i hi (by simp [h1, h2]), e3s t i hi (by simp [A1, h2]), s2o t i hi (h2 _)]
    have s4tmp : ∀ k : Fin 18, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → ∀ i < P.w,
        view h c s4 (.tmp k) i = false := by
      intro k k0 k1 k2 k3 i hi
      rw [e4s _ i hi (by simp [k3]), e3s _ i hi (by simp [A1, k1, k2, k3]),
        s2o _ i hi (tmp_ne k0), pre.tmp k i hi]
    -- the test `j' = r`
    have e5 := d5.eff s4 trivial
    generalize eachXor (blk hM hP h c) {P.nb} .pacc (fun _ _ => true) s4 = s5 at *
    obtain ⟨e5v, e5s⟩ := e5
    have s5pacc : ∀ i < P.w, view h c s5 .pacc i = decide (i = P.nb) := by
      intro i hi
      have z : view h c s4 .pacc i = false := by
        rw [s4o _ i hi (by simp) (fun k => by simp), pre.pacc i hi]
      rw [e5v i hi, z]
      by_cases hb2 : i = P.nb <;> simp [hb2]
    have e6 := d6.eff s5 (fun i hi => by
      rw [s5pacc i (lt_trans hi hP.nb_lt), decide_eq_false (by omega)])
    generalize downList (blk hM hP h c) .pacc .cJ P.r P.nb s5 = s6 at *
    obtain ⟨e6v, e6s⟩ := e6
    have hjn : jnext P j X < 2 ^ P.nb := Nat.mod_lt _ (Nat.two_pow_pos _)
    have s6pacc : view h c s6 .pacc 0 = decide (jnext P j X = P.r) := by
      rw [e6v, s5pacc _ hP.nb_lt, decide_eq_true rfl, Bool.true_and]
      refine decide_eq_decide.2 ?_
      have key : ∀ i < P.nb, view h c s5 .cJ i = (jnext P j X).testBit i := by
        intro i hi
        have hiw : i < P.w := lt_trans hi hP.nb_lt
        rw [e5s _ i hiw (by simp), s4cJ i hiw]
        simp [bits, hi]
      constructor
      · intro hh
        have h1 := bval_testBit (view h c s5) .cJ P.nb (jnext P j X) key
        have h2 := bval_testBit (view h c s5) .cJ P.nb P.r hh
        rw [h1, Nat.mod_eq_of_lt hjn, Nat.mod_eq_of_lt hr] at h2
        exact h2
      · intro hh i hi
        rw [key i hi, hh]
    -- registers untouched so far
    have s6o : ∀ t i, i < P.w → t ≠ .cJ → (∀ k, t ≠ .tmp k) → t ≠ .pacc →
        view h c s6 t i = view h c s0 t i := by
      intro t i hi h1 h2 h3
      rw [e6s t i hi (by simpa using h3), e5s t i hi (by simpa using h3), s4o t i hi h1 h2]
    have s6tmp : ∀ k : Fin 18, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → ∀ i < P.w,
        view h c s6 (.tmp k) i = false := by
      intro k k0 k1 k2 k3 i hi
      rw [e6s _ i hi (by simp), e5s _ i hi (by simp), s4tmp k k0 k1 k2 k3 i hi]
    have s6cJ : ∀ i < P.w, view h c s6 .cJ i = bits P.nb (jnext P j X) i := by
      intro i hi
      rw [e6s _ i hi (by simp), e5s _ i hi (by simp), s4cJ i hi]
    -- ins, q, dead
    have e7 := (d7.eff s6 trivial)
    generalize eachXor (blk hM hP h c) {0} .cD (fun _ _ => true) s6 = s7 at *
    have e8 := (d8.eff s7 trivial)
    generalize eachXor (blk hM hP h c) {0} (.tmp 5) (fun _ col => col .cD && col .sX) s7 = s8 at *
    have e9 := (d9.eff s8 trivial)
    generalize eachXor (blk hM hP h c) {0} (.tmp 6) (fun _ col => col .cD) s8 = s9 at *
    have e10 := (d10.eff s9 trivial)
    generalize eachXor (blk hM hP h c) {0} (.tmp 6) (fun _ col => col .cD && col .sX) s9 = s10 at *
    have e11 := (d11.eff s10 trivial)
    generalize eachXor (blk hM hP h c) {0} (.tmp 7) (fun _ col => col .cD && col .pacc) s10
      = s11 at *
    have e12 := (d12.eff s11 trivial)
    generalize eachXor (blk hM hP h c) {0} .cD (fun _ _ => true) s11 = s12 at *
    have e13 := (d13.eff s12 trivial)
    generalize eachXor (blk hM hP h c) {0} (.tmp 7) (fun _ col => col .cD) s12 = s13 at *
    have e14 := (d14.eff s13 trivial)
    generalize swapF (blk hM hP h c) {0} .cD (.tmp 7) s13 = s14 at *
    have e15 := (d15.eff s14 trivial)
    generalize swapF (blk hM hP h c) {0} .cQ (.tmp 6) s14 = s15 at *
    obtain ⟨e7v, e7s⟩ := e7
    obtain ⟨e8v, e8s⟩ := e8
    obtain ⟨e9v, e9s⟩ := e9
    obtain ⟨e10v, e10s⟩ := e10
    obtain ⟨e11v, e11s⟩ := e11
    obtain ⟨e12v, e12s⟩ := e12
    obtain ⟨e13v, e13s⟩ := e13
    obtain ⟨e14a, e14b, e14s⟩ := e14
    obtain ⟨e15a, e15b, e15s⟩ := e15
    have t56 : (Tp.tmp 5 : Tp m B) ≠ .tmp 6 := tmp_ne (by decide)
    have t57 : (Tp.tmp 5 : Tp m B) ≠ .tmp 7 := tmp_ne (by decide)
    have t67 : (Tp.tmp 6 : Tp m B) ≠ .tmp 7 := tmp_ne (by decide)
    have w0 : (0 : ℕ) < P.w := hw
    have s15o : ∀ t i, i < P.w → t ≠ .cD → t ≠ .cQ → t ≠ .tmp 5 → t ≠ .tmp 6 → t ≠ .tmp 7 →
        view h c s15 t i = view h c s6 t i := by
      intro t i hi h1 h2 h3 h4 h5
      rw [e15s t i hi (by simp [h2, h4]), e14s t i hi (by simp [h1, h5]),
        e13s t i hi (by simp [h5]), e12s t i hi (by simp [h1]), e11s t i hi (by simp [h5]),
        e10s t i hi (by simp [h4]), e9s t i hi (by simp [h4]), e8s t i hi (by simp [h3]),
        e7s t i hi (by simp [h1])]
    have cD6 : ∀ i < P.w, view h c s6 .cD i = at0 dead i := fun i hi => by
      rw [s6o _ i hi (by simp) (fun k => by simp) (by simp), pre.cD i hi]
    have sX6 : view h c s6 .sX 0 = X := by
      rw [s6o _ 0 w0 (by simp) (fun k => by simp) (by simp)]
    have mem0 : (0 : ℕ) ∈ ({0} : Finset ℕ) := Finset.mem_singleton_self 0
    -- values at position 0
    have v7D : view h c s7 .cD 0 = !dead := by
      rw [e7v 0 w0, if_pos mem0, cD6 0 w0]; simp [at0]
    have v7X : view h c s7 .sX 0 = X := by rw [e7s _ 0 w0 (by simp), sX6]
    have v8_5 : view h c s8 (.tmp 5) 0 = (!dead && X) := by
      rw [e8v 0 w0, if_pos mem0, v7D, v7X, e7s _ 0 w0 (by simp),
        s6tmp 5 (by decide) (by decide) (by decide) (by decide) 0 w0, Bool.false_xor]
    have v8D : view h c s8 .cD 0 = !dead := by rw [e8s _ 0 w0 (by simp), v7D]
    have v8X : view h c s8 .sX 0 = X := by rw [e8s _ 0 w0 (by simp), v7X]
    have v9_6 : view h c s9 (.tmp 6) 0 = !dead := by
      rw [e9v 0 w0, if_pos mem0, v8D, e8s _ 0 w0 (by simp [t56.symm]), e7s _ 0 w0 (by simp),
        s6tmp 6 (by decide) (by decide) (by decide) (by decide) 0 w0, Bool.false_xor]
    have v9D : view h c s9 .cD 0 = !dead := by rw [e9s _ 0 w0 (by simp), v8D]
    have v9X : view h c s9 .sX 0 = X := by rw [e9s _ 0 w0 (by simp), v8X]
    have v10_6 : view h c s10 (.tmp 6) 0 = (!dead && !X) := by
      rw [e10v 0 w0, if_pos mem0, v9_6, v9D, v9X]
      cases dead <;> cases X <;> rfl
    have v10D : view h c s10 .cD 0 = !dead := by rw [e10s _ 0 w0 (by simp), v9D]
    have v10P : view h c s10 .pacc 0 = decide (jnext P j X = P.r) := by
      rw [e10s _ 0 w0 (by simp), e9s _ 0 w0 (by simp), e8s _ 0 w0 (by simp),
        e7s _ 0 w0 (by simp), s6pacc]
    have v11_7 : view h c s11 (.tmp 7) 0 = (!dead && decide (jnext P j X = P.r)) := by
      rw [e11v 0 w0, if_pos mem0, v10D, v10P, e10s _ 0 w0 (by simp [t67.symm]),
        e9s _ 0 w0 (by simp [t67.symm]), e8s _ 0 w0 (by simp [t57.symm]), e7s _ 0 w0 (by simp),
        s6tmp 7 (by decide) (by decide) (by decide) (by decide) 0 w0, Bool.false_xor]
    have v11D : view h c s11 .cD 0 = !dead := by rw [e11s _ 0 w0 (by simp), v10D]
    have v12D : view h c s12 .cD 0 = dead := by
      rw [e12v 0 w0, if_pos mem0, v11D, Bool.not_not]
    have v13_7 : view h c s13 (.tmp 7) 0 = (dead || decide (jnext P j X = P.r)) := by
      rw [e13v 0 w0, if_pos mem0, v12D, e12s _ 0 w0 (by simp), v11_7]
      cases dead <;> cases decide (jnext P j X = P.r) <;> rfl
    have s15cD : ∀ i < P.w, view h c s15 .cD i = at0 (dead || decide (jnext P j X = P.r)) i := by
      intro i hi
      rw [e15s _ i hi (by simp), e14a i hi]
      by_cases h0 : i = 0
      · subst h0
        rw [if_pos mem0, v13_7]; simp [at0]
      · have nm : i ∉ ({0} : Finset ℕ) := by simpa using h0
        rw [if_neg nm, e13s _ i hi (by simp), e12v i hi, if_neg nm, e11s _ i hi (by simp),
          e10s _ i hi (by simp), e9s _ i hi (by simp), e8s _ i hi (by simp), e7v i hi,
          if_neg nm, cD6 i hi]
        simp [at0, h0]
    have v14_6 : ∀ i < P.w, view h c s14 (.tmp 6) i = at0 (!dead && !X) i := by
      intro i hi
      rw [e14s _ i hi (by simp [t67]), e13s _ i hi (by simp [t67]), e12s _ i hi (by simp),
        e11s _ i hi (by simp [t67])]
      by_cases h0 : i = 0
      · subst h0
        rw [v10_6]; simp [at0]
      · have nm : i ∉ ({0} : Finset ℕ) := by simpa using h0
        rw [e10v i hi, if_neg nm, e9v i hi, if_neg nm, e8s _ i hi (by simp [t56.symm]),
          e7s _ i hi (by simp), s6tmp 6 (by decide) (by decide) (by decide) (by decide) i hi]
        simp [at0, h0]
    have s15cQ : ∀ i < P.w, view h c s15 .cQ i = at0 (!dead && !X) i := by
      intro i hi
      rw [e15a i hi]
      by_cases h0 : i = 0
      · subst h0
        rw [if_pos mem0, v14_6 0 w0]
      · have nm : i ∉ ({0} : Finset ℕ) := by simpa using h0
        rw [if_neg nm, e14s _ i hi (by simp), e13s _ i hi (by simp), e12s _ i hi (by simp),
          e11s _ i hi (by simp), e10s _ i hi (by simp), e9s _ i hi (by simp),
          e8s _ i hi (by simp), e7s _ i hi (by simp),
          s6o _ i hi (by simp) (fun k => by simp) (by simp), pre.cQ i hi]
        simp [at0, h0]
    have v15_5 : view h c s15 (.tmp 5) 0 = (!dead && X) := by
      rw [e15s _ 0 w0 (by simp [t56]), e14s _ 0 w0 (by simp [t57]),
        e13s _ 0 w0 (by simp [t57]), e12s _ 0 w0 (by simp), e11s _ 0 w0 (by simp [t57]),
        e10s _ 0 w0 (by simp [t56]), e9s _ 0 w0 (by simp [t56]), v8_5]
    have s15tmp : ∀ k : Fin 18, 8 ≤ k.val → ∀ i < P.w, view h c s15 (.tmp k) i = false := by
      intro k hk i hi
      have ne : ∀ j : Fin 18, j.val < 8 → k ≠ j := fun j hj e => by rw [e] at hk; omega
      rw [s15o _ i hi (by simp) (by simp) (tmp_ne (ne 5 (by decide)))
        (tmp_ne (ne 6 (by decide))) (tmp_ne (ne 7 (by decide)))]
      exact s6tmp k (ne 0 (by decide)) (ne 1 (by decide)) (ne 2 (by decide)) (ne 3 (by decide))
        i hi
    -- broadcast of `ins`
    have e16 := d16.eff s15 (fun i hi => by
      rw [s15o _ i hi (by simp) (by simp) (by simp) (by simp) (by simp),
        s6o _ i hi (by simp) (fun k => by simp) (by simp), pre.rI i hi])
    generalize bcastF (blk hM hP h c) (.tmp 5) .rI P.w s15 = s16 at *
    obtain ⟨e16v, e16s⟩ := e16
    -- the adders
    have e17 := d17.eff s16 trivial
    generalize eachXor (blk hM hP h c) (Finset.range P.mj) (.tmp 8) (fun _ col => col .rJ) s16
      = s17 at *
    obtain ⟨e17v, e17s⟩ := e17
    have s17tmp : ∀ k : Fin 18, 9 ≤ k.val → ∀ i < P.w, view h c s17 (.tmp k) i = false := by
      intro k hk i hi
      have ne : k ≠ 8 := fun e => by rw [e] at hk; exact absurd hk (by decide)
      rw [e17s _ i hi (by simpa using tmp_ne (m := m) (B := B) ne), e16s _ i hi (by simp),
        s15tmp k (by omega) i hi]
    have s17o : ∀ t i, i < P.w → t ≠ .rI → (∀ k, t ≠ .tmp k) →
        view h c s17 t i = view h c s15 t i := by
      intro t i hi h1 h2
      rw [e17s t i hi (by simpa using h2 8), e16s t i hi (by simpa using h1)]
    have s17_8 : ∀ i < P.w, view h c s17 (.tmp 8) i = bits P.mj J i := by
      intro i hi
      have z : view h c s16 (.tmp 8) i = false := by
        rw [e16s _ i hi (by simp), s15tmp 8 (by decide) i hi]
      have r : view h c s16 .rJ i = bits P.mj J i := by
        rw [e16s _ i hi (by simp), s15o _ i hi (by simp) (by simp) (by simp) (by simp) (by simp),
          s6o _ i hi (by simp) (fun k => by simp) (by simp), pre.rJ i hi]
      rw [e17v i hi, z, r, Bool.false_xor]
      by_cases hb2 : i < P.mj
      · rw [if_pos (Finset.mem_range.2 hb2)]
      · rw [if_neg (by simpa using hb2)]
        simp [bits, hb2]
    have s17cB : ∀ i < P.w, view h c s17 .cB i = bits P.nt b i := by
      intro i hi
      rw [s17o _ i hi (by simp) (fun k => by simp),
        s15o _ i hi (by simp) (by simp) (by simp) (by simp) (by simp),
        s6o _ i hi (by simp) (fun k => by simp) (by simp), pre.cB i hi]
    have e18 := d18.eff s17 (fun i hi => by
      have hiw : i < P.w := by have := hP.nt_lt; omega
      exact ⟨s17tmp 9 (by decide) i hiw, s17tmp 10 (by decide) i hiw,
        s17tmp 11 (by decide) i hiw⟩)
    generalize addF (blk hM hP h c) A2 P.nt s17 = s18 at *
    obtain ⟨e18v, _, e18s⟩ := e18
    have sum2 : ∀ i < P.nt, view h c s18 (.tmp 11) i = (b + J).testBit i := by
      intro i hi
      show view h c s18 (A2 : Add (Tp m B)).s i = _
      rw [e18v i hi]
      have h1 : bval (view h c s17) (A2 : Add (Tp m B)).x P.nt = b := by
        rw [bval_testBit (view h c s17) _ P.nt b, Nat.mod_eq_of_lt pre.hb]
        intro k hk
        have hkw : k < P.w := lt_trans hk hP.nt_lt
        show view h c s17 .cB k = _
        rw [s17cB k hkw]; simp [bits, hk]
      have h2 : bval (view h c s17) (A2 : Add (Tp m B)).y P.nt = J := by
        rw [bval_testBit (view h c s17) _ P.nt J, Nat.mod_eq_of_lt]
        · exact lt_of_lt_of_le pre.hJ (Nat.pow_le_pow_right (by omega) hP.mj_le)
        · intro k hk
          have hkw : k < P.w := lt_trans hk hP.nt_lt
          show view h c s17 (.tmp 8) k = _
          rw [s17_8 k hkw]
          unfold bits
          by_cases hb2 : k < P.mj
          · simp [hb2]
          · rw [decide_eq_false hb2, Bool.false_and]
            refine (Nat.testBit_eq_false_of_lt ?_).symm
            exact lt_of_lt_of_le pre.hJ (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, h2]
    have e19 := d19.eff s18 trivial
    generalize eachXor (blk hM hP h c) ((Finset.range P.nt).filter fun i => (P.p + 1).testBit i)
      (.tmp 12) (fun _ _ => true) s18 = s19 at *
    obtain ⟨e19v, e19s⟩ := e19
    have s18tmp : ∀ k : Fin 18, 12 ≤ k.val → ∀ i < P.w, view h c s18 (.tmp k) i = false := by
      intro k hk i hi
      have ne : ∀ j : Fin 18, j.val < 12 → k ≠ j := fun j hj e => by rw [e] at hk; omega
      rw [e18s _ i hi (by
        simp only [A2, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨tmp_ne (ne 9 (by decide)), tmp_ne (ne 10 (by decide)),
          tmp_ne (ne 11 (by decide))⟩), s17tmp k (by omega) i hi]
    have s19_12 : ∀ i < P.w, view h c s19 (.tmp 12) i = (decide (i < P.nt) && (P.p + 1).testBit i) := by
      intro i hi
      rw [e19v i hi, s18tmp 12 (by decide) i hi]
      by_cases hb2 : i ∈ (Finset.range P.nt).filter fun i => (P.p + 1).testBit i
      · rw [if_pos hb2]
        rw [Finset.mem_filter, Finset.mem_range] at hb2
        simp [hb2.1, hb2.2]
      · rw [if_neg hb2]
        rw [Finset.mem_filter, Finset.mem_range] at hb2
        by_cases h1 : i < P.nt
        · have : (P.p + 1).testBit i = false := by
            rcases hb : (P.p + 1).testBit i
            · rfl
            · exact absurd ⟨h1, hb⟩ hb2
          rw [this, Bool.and_false]
        · rw [decide_eq_false h1, Bool.false_and]
    have s19o : ∀ t i, i < P.w → t ≠ .tmp 12 → view h c s19 t i = view h c s18 t i :=
      fun t i hi ht => e19s t i hi (by simpa using ht)
    have e20 := d20.eff s19 (fun i hi => by
      have hiw : i < P.w := by have := hP.nt_lt; omega
      refine ⟨?_, ?_, ?_⟩
      · show view h c s19 (.tmp 13) i = false
        rw [s19o _ i hiw (tmp_ne (by decide)), s18tmp 13 (by decide) i hiw]
      · show view h c s19 (.tmp 14) i = false
        rw [s19o _ i hiw (tmp_ne (by decide)), s18tmp 14 (by decide) i hiw]
      · show view h c s19 (.tmp 15) i = false
        rw [s19o _ i hiw (tmp_ne (by decide)), s18tmp 15 (by decide) i hiw])
    generalize addF (blk hM hP h c) A3 P.nt s19 = s20 at *
    obtain ⟨e20v, _, e20s⟩ := e20
    have sum3 : ∀ i < P.nt, view h c s20 (.tmp 15) i =
        ((b + J + P.p + 1) % 2 ^ P.nt).testBit i := by
      intro i hi
      show view h c s20 (A3 : Add (Tp m B)).s i = _
      rw [e20v i hi]
      have h1 : bval (view h c s19) (A3 : Add (Tp m B)).x P.nt = (b + J) % 2 ^ P.nt := by
        rw [bval_testBit (view h c s19) _ P.nt (b + J)]
        intro k hk
        have hkw : k < P.w := lt_trans hk hP.nt_lt
        show view h c s19 (.tmp 11) k = _
        rw [s19o _ k hkw (tmp_ne (by decide)), sum2 k hk]
      have h2 : bval (view h c s19) (A3 : Add (Tp m B)).y P.nt = (P.p + 1) % 2 ^ P.nt := by
        rw [bval_testBit (view h c s19) _ P.nt (P.p + 1)]
        intro k hk
        have hkw : k < P.w := lt_trans hk hP.nt_lt
        show view h c s19 (.tmp 12) k = _
        rw [s19_12 k hkw]
        simp [hk]
      have key : ∀ x y : ℕ, (x % 2 ^ P.nt + y % 2 ^ P.nt).testBit i =
          ((x + y) % 2 ^ P.nt).testBit i := by
        intro x y
        have e : ∀ z : ℕ, z.testBit i = (z % 2 ^ P.nt).testBit i := fun z => by
          rw [Nat.testBit_mod_two_pow]; simp [hi]
        rw [e (x % 2 ^ P.nt + y % 2 ^ P.nt), ← Nat.add_mod]
      rw [h1, h2, key, show b + J + (P.p + 1) = b + J + P.p + 1 by omega]
    have s20o : ∀ t i, i < P.w → t ≠ .rI → (∀ k, t ≠ .tmp k) →
        view h c s20 t i = view h c s15 t i := by
      intro t i hi h1 h2
      rw [e20s t i hi (by simp [A3, h2]), s19o t i hi (h2 _), e18s t i hi (by simp [A2, h2]),
        s17o t i hi h1 h2]
    have s20tmp : ∀ k : Fin 18, 16 ≤ k.val → ∀ i < P.w, view h c s20 (.tmp k) i = false := by
      intro k hk i hi
      have ne : ∀ j : Fin 18, j.val < 16 → k ≠ j := fun j hj e => by rw [e] at hk; omega
      rw [e20s _ i hi (by
        simp only [A3, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨tmp_ne (ne 13 (by decide)), tmp_ne (ne 14 (by decide)),
          tmp_ne (ne 15 (by decide))⟩), s19o _ i hi (tmp_ne (ne 12 (by decide))),
        s18tmp k (by omega) i hi]
    have e21 := d21.eff s20 (fun i hi => s20tmp 16 (by decide) i hi)
    generalize bcastF (blk hM hP h c) .sX (.tmp 16) P.w s20 = s21 at *
    obtain ⟨e21v, e21s⟩ := e21
    have sX20 : view h c s20 .sX 0 = X := by
      rw [s20o _ 0 w0 (by simp) (fun k => by simp),
        s15o _ 0 w0 (by simp) (by simp) (by simp) (by simp) (by simp), sX6]
    have e22 := d22.eff s21 trivial
    generalize eachXor (blk hM hP h c) (Finset.range P.nt) (.tmp 17)
      (fun _ col => col (.tmp 16) && col (.tmp 15)) s21 = s22 at *
    obtain ⟨e22v, e22s⟩ := e22
    have s22_17 : ∀ i < P.w, view h c s22 (.tmp 17) i = bits P.nt (bnext P b J X) i := by
      intro i hi
      have z : view h c s21 (.tmp 17) i = false := by
        rw [e21s _ i hi (by simpa using tmp_ne (by decide)), s20tmp 17 (by decide) i hi]
      rw [e22v i hi, z, Bool.false_xor]
      by_cases hb2 : i < P.nt
      · rw [if_pos (Finset.mem_range.2 hb2), e21v i hi, sX20,
          e21s _ i hi (by simpa using tmp_ne (by decide)), sum3 i hb2]
        unfold bits bnext
        cases X <;> simp [hb2]
      · rw [if_neg (by simpa using hb2)]
        simp [bits, hb2]
    have e23 := d23.eff s22 trivial
    generalize swapF (blk hM hP h c) (Finset.range P.nt) .cB (.tmp 17) s22 = s23 at *
    obtain ⟨e23a, _, e23s⟩ := e23
    have s22o : ∀ t i, i < P.w → t ≠ .rI → (∀ k, t ≠ .tmp k) →
        view h c s22 t i = view h c s15 t i := by
      intro t i hi h1 h2
      rw [e22s t i hi (by simpa using h2 17), e21s t i hi (by simpa using h2 16),
        s20o t i hi h1 h2]
    have s23cB : ∀ i < P.w, view h c s23 .cB i = bits P.nt (bnext P b J X) i := by
      intro i hi
      rw [e23a i hi]
      by_cases hb2 : i < P.nt
      · rw [if_pos (Finset.mem_range.2 hb2), s22_17 i hi]
      · rw [if_neg (by simpa using hb2), s22o _ i hi (by simp) (fun k => by simp),
          s15o _ i hi (by simp) (by simp) (by simp) (by simp) (by simp),
          s6o _ i hi (by simp) (fun k => by simp) (by simp), pre.cB i hi]
        simp [bits, hb2]
    have e24 := d24.eff s23 trivial
    generalize eachXor (blk hM hP h c) (Finset.range P.nt) .wB (fun _ col => col .cB) s23 = s24 at *
    obtain ⟨e24v, e24s⟩ := e24
    have s24o : ∀ t i, i < P.w → t ≠ .rI → (∀ k, t ≠ .tmp k) → t ≠ .cB → t ≠ .wB →
        view h c s24 t i = view h c s15 t i := by
      intro t i hi h1 h2 h3 h4
      rw [e24s t i hi (by simpa using h4), e23s t i hi (by simp [h3, h2]), s22o t i hi h1 h2]
    constructor
    · intro i hi
      rw [← hX, s24o _ i hi (by simp) (fun k => by simp) (by simp) (by simp),
        s15o _ i hi (by simp) (by simp) (by simp) (by simp) (by simp), s6cJ i hi]
    · intro i hi
      rw [← hX, s24o _ i hi (by simp) (fun k => by simp) (by simp) (by simp), s15cD i hi]
    · intro i hi
      rw [← hX, s24o _ i hi (by simp) (fun k => by simp) (by simp) (by simp), s15cQ i hi]
    · intro i hi
      rw [← hX, e24s _ i hi (by simp), s23cB i hi]
    · intro i hi
      rw [← hX, e24s _ i hi (by simp), e23s _ i hi (by simp), e22s _ i hi (by simp),
        e21s _ i hi (by simp), e20s _ i hi (by simp [A3]), s19o _ i hi (by simp),
        e18s _ i hi (by simp [A2]), e17s _ i hi (by simp), e16v i hi, v15_5]
    · intro i hi
      have z : view h c s23 .wB i = false := by
        rw [e23s _ i hi (by simp), s22o _ i hi (by simp) (fun k => by simp),
          s15o _ i hi (by simp) (by simp) (by simp) (by simp) (by simp),
          s6o _ i hi (by simp) (fun k => by simp) (by simp), pre.wB i hi]
      rw [← hX, e24v i hi, z, Bool.false_xor]
      by_cases hb2 : i < P.nt
      · rw [if_pos (Finset.mem_range.2 hb2), s23cB i hi]
      · rw [if_neg (by simpa using hb2)]
        simp [bits, hb2]
    · intro t i hi h1 h2 h3 h4 h5 h6 h7 h8
      rw [s24o t i hi h5 h7 h4 h6, s15o t i hi h2 h3 (h7 _) (h7 _) (h7 _),
        s6o t i hi h1 h7 h8]

end OptLocalHamSim.Dev.Ctl
end

section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace OptLocalHamSim.Dev.Ctl

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T5 OptLocalHamSim.Dev.T16

variable {D q K : ℕ} {L : Fin D → ℕ} {m B : ℕ} {H : Type} [Fintype H] [DecidableEq H]
variable {P : Prm} [NeZero P.n] {Φ : Ix m B H P → Wire L q K}

/-! ### Parallel XOR-copies between adjacent wires -/

section GCopy

variable {I : Type} [Fintype I] [DecidableEq I] {Ψ : I → Wire L q K}

/-- XOR the wire `src x` into the wire `x`, for all `x` in `X`. -/
def gcopy (X : Finset I) (src : I → I) (s : I → Bool) : I → Bool :=
  fun x => if x ∈ X then xor (s x) (s (src x)) else s x

lemma gcopyCl (hΨ : Function.Injective Ψ) (X : Finset I) (src : I → I)
    (hinj : Set.InjOn src X) (hout : ∀ x ∈ X, src x ∉ X) (hadj : ∀ x ∈ X, Adj Ψ (src x) x) :
    Cl Ψ Set.univ 1 (gcopy X src) := by
  classical
  let W : I → Set I := fun x => {x, src x}
  have hdis : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → Disjoint (W a) (W b) := by
    intro a ha b hb hab
    have h1 : a ≠ src b := fun h => hout b hb (by rw [← h]; exact ha)
    have h2 : src a ≠ b := fun h => hout a ha (by rw [h]; exact hb)
    have h3 : src a ≠ src b := fun h => hab (hinj ha hb h)
    simp only [W, Set.disjoint_insert_left, Set.disjoint_singleton_left, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    exact ⟨⟨hab, h1⟩, h2, h3⟩
  have each : ∀ a ∈ X, Cl Ψ (W a) 1 (xorg a fun s => s (src a)) := by
    intro a ha
    exact Cl.cnot hΨ _ _ (fun h => hout a ha (by rw [h]; exact ha)) (hadj a ha) (Set.mem_insert_of_mem _ rfl)
      (Set.mem_insert _ _)
  refine ((Cl.par hΨ X W _ 1 hdis each).mono (Set.subset_univ _) le_rfl).congr
    (fun s => ?_) (fun _ => rfl)
  funext x
  unfold gcopy
  by_cases hx : x ∈ X
  · rw [if_pos hx, parF_mem hdis hx s (Set.mem_insert _ _), xorg_apply, if_pos rfl]
  · rw [if_neg hx]
    by_cases h : ∃ a ∈ X, x ∈ W a
    · obtain ⟨a, ha, hxa⟩ := h
      rw [parF_mem hdis ha s hxa, xorg_apply, if_neg]
      exact fun e => hx (e ▸ ha)
    · push Not at h
      rw [parF_off s h]

end GCopy

/-! ### Positions -/

lemma rec_surj (hP : P.Good m) (x : ZMod P.n) :
    ∃ τ i, τ < P.Nr ∧ i < P.w ∧ x = rec P τ i := by
  let f : Fin P.Nr × Fin P.w → ZMod P.n := fun a => rec P a.1 a.2
  have hf : Function.Injective f := by
    intro a b h
    obtain ⟨h1, h2⟩ := rec_inj a.1.isLt b.1.isLt a.2.isLt b.2.isLt h
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hs : Function.Surjective f := by
    refine ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, ?_⟩).2
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card]
  obtain ⟨a, ha⟩ := hs x
  exact ⟨a.1, a.2, a.1.isLt, a.2.isLt, ha.symm⟩

lemma rec_add_w (τ i : ℕ) : rec P (τ + 1) i + ((P.w : ℕ) : ZMod P.n) = rec P τ i := by
  unfold rec
  push_cast
  ring

lemma rec_zero_add_w (hP : P.Good m) (i : ℕ) :
    rec P 0 i + ((P.w : ℕ) : ZMod P.n) = rec P (P.Nr - 1) i := by
  have hN : 1 ≤ P.Nr := by have := hP.Nr_ge; omega
  have h0 : ((P.Nr : ℕ) : ZMod P.n) * (P.w : ZMod P.n) = 0 := by
    rw [← Nat.cast_mul]
    exact ZMod.natCast_self _
  unfold rec
  rw [Nat.cast_mul (P.Nr - 1), Nat.cast_sub hN, Nat.cast_mul 0]
  push_cast
  linear_combination h0

/-! ### The data of the slot recursion -/

section Values

variable (X : ℕ → Bool) (J : ℕ → ℕ)

def cnt (P : Prm) (X : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | v + 1 => jnext P (cnt P X v) (X v)

def dd (P : Prm) (X : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | v + 1 => dd P X v || decide (cnt P X (v + 1) = P.r)

def bt (P : Prm) (X : ℕ → Bool) (J : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | v + 1 => bnext P (bt P X J v) (J v) (X v)

def qq (P : Prm) (X : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | v + 1 => !(dd P X v) && !(X v)

lemma cnt_lt (v : ℕ) : cnt P X v < 2 ^ P.nb := by
  cases v with
  | zero => exact Nat.two_pow_pos _
  | succ v => exact Nat.mod_lt _ (Nat.two_pow_pos _)

lemma bt_lt (v : ℕ) : bt P X J v < 2 ^ P.nt := by
  cases v with
  | zero => exact Nat.two_pow_pos _
  | succ v =>
    show bnext P _ _ _ < _
    unfold bnext
    split_ifs
    · exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact Nat.two_pow_pos _

end Values

/-! ### The precomputation loop -/

variable (hM : Mach Φ) (hP : P.Good m) (h0 : H)

/-- The number of records of a slot. -/
abbrev per (m : ℕ) : ℕ := 2 * (m + 1)

/-- The number of slots started before record `k`. -/
def vs (m k : ℕ) : ℕ := (k + (2 * m + 1)) / per m

def carryTapes : Finset (Tp m B) := {Tp.cJ, Tp.cD, Tp.cB, Tp.cQ}

noncomputable def recF (k : ℕ) (s : Ix m B H P → Bool) : Ix m B H P → Bool :=
  if k % per m = 0 then slotF hM hP h0 (rbase P k) s
  else if hk : k % per m % 2 = 0 ∧ k % per m / 2 - 1 < m then
    bcastF (blk hM hP h0 (rbase P k)) .cQ (.rC ⟨k % per m / 2 - 1, hk.2⟩) P.w s
  else s

noncomputable def loopStep (k : ℕ) (s : Ix m B H P → Bool) : Ix m B H P → Bool :=
  trotInv carryTapes P.w (recF hM hP h0 k s)

noncomputable def loopF (n : ℕ) : (Ix m B H P → Bool) → (Ix m B H P → Bool) :=
  runList (loopStep hM hP h0) (List.range n)

lemma loopStepCl (hr : P.r < 2 ^ P.nb) (k : ℕ) :
    Cl Φ Set.univ (slotD P + P.w + P.w * 6) (loopStep hM hP h0 k) := by
  have h2 := trotInvCl hM (H := H) (P := P) (carryTapes (m := m) (B := B)) P.w
  have h1 : Cl Φ Set.univ (slotD P + P.w) (recF hM hP h0 k) := by
    unfold recF
    split_ifs with a b
    · exact (slot_spec (Φ := Φ) hM hP h0 (rbase P k) hr 0 0 0 false false).cl.mono subset_rfl
        (by omega)
    · exact (Reg.bcastCl hM.inj (blk hM hP h0 (rbase P k)) Tp.cQ (Tp.rC ⟨k % per m / 2 - 1, b.2⟩)
        (by simp) P.w le_rfl).mono (Set.subset_univ _)
        (by omega)
    · exact Run.id hM.inj _ _
  exact Cl.comp hM.inj h1 h2

lemma loopCl (hr : P.r < 2 ^ P.nb) (n : ℕ) :
    Cl Φ Set.univ (n * (slotD P + P.w + P.w * 6)) (loopF hM hP h0 n) := by
  have := Cl.list' hM.inj (loopStep hM hP h0) _ (List.range n) (W := Set.univ)
    fun k _ => loopStepCl hM hP h0 hr k
  rwa [List.length_range] at this

/-- The tapes written by the loop. -/
def Wr : Tp m B → Prop
  | .cJ | .cD | .cB | .cQ | .tmp _ | .rI | .rC _ | .wB | .pacc => True
  | _ => False

structure Inv (s1 : Ix m B H P → Bool) (X : ℕ → Bool) (J : ℕ → ℕ) (k : ℕ)
    (s : Ix m B H P → Bool) : Prop where
  keep : ∀ t h x, ¬ Wr t → s (t, h, x) = s1 (t, h, x)
  other : ∀ t h x, Wr t → h ≠ h0 → s (t, h, x) = false
  fresh : ∀ τ i, k ≤ τ → τ < P.Nr → i < P.w →
    (∀ j, s (.tmp j, h0, rec P τ i) = false) ∧ s (.rI, h0, rec P τ i) = false ∧
    (∀ κ, s (.rC κ, h0, rec P τ i) = false) ∧ s (.wB, h0, rec P τ i) = false ∧
    s (.pacc, h0, rec P τ i) = false
  carry : ∀ τ i, τ < P.Nr → i < P.w →
    s (.cJ, h0, rec P τ i) = (decide (τ = k) && bits P.nb (cnt P X (vs m k)) i) ∧
    s (.cD, h0, rec P τ i) = (decide (τ = k) && at0 (dd P X (vs m k)) i) ∧
    s (.cB, h0, rec P τ i) = (decide (τ = k) && bits P.nt (bt P X J (vs m k)) i) ∧
    s (.cQ, h0, rec P τ i) = (decide (τ = k) && at0 (qq P X (vs m k)) i)
  done : ∀ τ i, τ < k → τ < P.Nr → i < P.w →
    s (.rI, h0, rec P τ i) =
      (decide (τ % per m = 0) && (!(dd P X (τ / per m)) && X (τ / per m))) ∧
    (∀ κ : Fin m, s (.rC κ, h0, rec P τ i) =
      (decide (τ % per m = 2 * κ.val + 2) && qq P X (τ / per m + 1))) ∧
    s (.wB, h0, rec P τ i) =
      (decide (τ % per m = 0) && bits P.nt (bt P X J (τ / per m + 1)) i)

lemma vs_main (v : ℕ) : vs m (per m * v) = v := by
  unfold vs per
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]

lemma vs_off (k : ℕ) (hk : k % per m ≠ 0) : vs m k = k / per m + 1 := by
  unfold vs
  have h1 := Nat.div_add_mod k (per m)
  have h2 := Nat.mod_lt k (show 0 < per m by unfold per; omega)
  have e : k + (2 * m + 1) = per m * (k / per m + 1) + (k % per m - 1) := by
    have hp : 2 * m + 1 + 1 = per m := by unfold per; omega
    rw [Nat.mul_add, Nat.mul_one]
    generalize per m * (k / per m) = u at h1 ⊢
    omega
  rw [e, Nat.mul_add_div (by unfold per; omega),
    Nat.div_eq_of_lt (show k % per m - 1 < per m by omega), Nat.add_zero]

lemma vs_succ_main (v : ℕ) : vs m (per m * v + 1) = v + 1 := by
  have h1 : (per m * v + 1) % per m = 1 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by unfold per; omega)]
  have h2 : (per m * v + 1) / per m = v := by
    rw [Nat.mul_add_div (by unfold per; omega), Nat.div_eq_of_lt (by unfold per; omega),
      Nat.add_zero]
  rw [vs_off _ (by omega), h2]

lemma vs_succ_off (k : ℕ) (hk : k % per m ≠ 0) : vs m (k + 1) = vs m k := by
  rw [vs_off k hk]
  have h1 := Nat.div_add_mod k (per m)
  have h2 := Nat.mod_lt k (show 0 < per m by unfold per; omega)
  unfold vs
  have e : k + 1 + (2 * m + 1) = per m * (k / per m + 1) + (k % per m) := by
    have hp : 2 * m + 1 + 1 = per m := by unfold per; omega
    rw [Nat.mul_add, Nat.mul_one]
    generalize per m * (k / per m) = u at h1 ⊢
    omega
  rw [e, Nat.mul_add_div (by unfold per; omega),
    Nat.div_eq_of_lt (show k % per m < per m by omega), Nat.add_zero]

lemma trotInv_carry (s : Ix m B H P → Bool) (t : Tp m B) (h : H) (x : ZMod P.n)
    (ht : t ∈ carryTapes (m := m) (B := B)) :
    trotInv carryTapes P.w s (t, h, x) = s (t, h, x + (P.w : ZMod P.n)) := by
  unfold trotInv
  rw [if_pos ht]

lemma trotInv_else (s : Ix m B H P → Bool) (t : Tp m B) (h : H) (x : ZMod P.n)
    (ht : t ∉ carryTapes (m := m) (B := B)) :
    trotInv carryTapes P.w s (t, h, x) = s (t, h, x) := by
  unfold trotInv
  rw [if_neg ht]

/-- Moving the carry one record on. -/
lemma carry_move (hP : P.Good m) (s : Ix m B H P → Bool) (t : Tp m B) (k : ℕ)
    (hk : k + 1 < P.Nr) (val : ℕ → Bool) (ht : t ∈ carryTapes (m := m) (B := B))
    (hs : ∀ τ i, τ < P.Nr → i < P.w → s (t, h0, rec P τ i) = (decide (τ = k) && val i))
    (τ i : ℕ) (hτ : τ < P.Nr) (hi : i < P.w) :
    trotInv carryTapes P.w s (t, h0, rec P τ i) = (decide (τ = k + 1) && val i) := by
  rw [trotInv_carry s t h0 _ ht]
  cases τ with
  | zero =>
    rw [rec_zero_add_w hP, hs _ i (by omega) hi, decide_eq_false (by omega),
      decide_eq_false (by omega)]
  | succ τ =>
    rw [rec_add_w, hs τ i (by omega) hi]
    congr 1
    exact decide_eq_decide.2 (by omega)

lemma blk_ne_rec {τ τ' i j : ℕ} (hτ : τ < P.Nr) (hτ' : τ' < P.Nr) (hi : i < P.w) (hj : j < P.w)
    (h : τ ≠ τ') : rec P τ i ≠ rbase P τ' + (j : ZMod P.n) := fun e =>
  h (rec_inj hτ hτ' hi hj e).1

lemma inv_step (hr : P.r < 2 ^ P.nb) (s1 : Ix m B H P → Bool) (X : ℕ → Bool) (J : ℕ → ℕ)
    (k : ℕ) (hk : k < per m * P.N) (s : Ix m B H P → Bool) (hs : Inv h0 s1 X J k s)
    (hX : ∀ v < P.N, s1 (.sX, h0, rec P (per m * v) 0) = X v)
    (hJ : ∀ v < P.N, ∀ i < P.w, s1 (.rJ, h0, rec P (per m * v) i) = bits P.mj (J v) i)
    (hJlt : ∀ v, J v < 2 ^ P.mj) :
    Inv h0 s1 X J (k + 1) (loopStep hM hP h0 k s) := by
  have hNr : k + 1 < P.Nr := by
    have h1 := hP.Nr_ge
    have e : per m * P.N = 2 * (P.N * (m + 1)) := by unfold per; ring
    omega
  have hkN : k < P.Nr := by omega
  have hw0 := hP.w0
  -- it suffices to describe the record program
  suffices key : ∀ s' : Ix m B H P → Bool, s' = recF hM hP h0 k s →
      (∀ t h x, (∀ i < P.w, h = h0 → x ≠ rec P k i) → s' (t, h, x) = s (t, h, x)) ∧
      (∀ t i, i < P.w → ¬ Wr t → s' (t, h0, rec P k i) = s (t, h0, rec P k i)) ∧
      (∀ i < P.w,
        s' (.cJ, h0, rec P k i) = bits P.nb (cnt P X (vs m (k + 1))) i ∧
        s' (.cD, h0, rec P k i) = at0 (dd P X (vs m (k + 1))) i ∧
        s' (.cB, h0, rec P k i) = bits P.nt (bt P X J (vs m (k + 1))) i ∧
        s' (.cQ, h0, rec P k i) = at0 (qq P X (vs m (k + 1))) i ∧
        s' (.rI, h0, rec P k i) =
          (decide (k % per m = 0) && (!(dd P X (k / per m)) && X (k / per m))) ∧
        (∀ κ : Fin m, s' (.rC κ, h0, rec P k i) =
          (decide (k % per m = 2 * κ.val + 2) && qq P X (k / per m + 1))) ∧
        s' (.wB, h0, rec P k i) =
          (decide (k % per m = 0) && bits P.nt (bt P X J (k / per m + 1)) i)) by
    obtain ⟨fr, kp, val⟩ := key _ rfl
    unfold loopStep
    generalize recF hM hP h0 k s = s' at fr kp val ⊢
    have other_rec : ∀ t h τ i, τ < P.Nr → i < P.w → (h = h0 → τ ≠ k) →
        s' (t, h, rec P τ i) = s (t, h, rec P τ i) := by
      intro t h τ i hτ hi hne
      refine fr t h _ fun j hj hh e => hne hh (rec_inj hτ hkN hi hj e).1
    have notCarry : ∀ t : Tp m B, ¬ Wr t → t ∉ carryTapes (m := m) (B := B) := by
      intro t ht hc
      simp only [carryTapes, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> exact ht trivial
    refine ⟨fun t h x ht => ?_, fun t h x ht hh => ?_, fun τ i h1 h2 hi => ?_,
      fun τ i hτ hi => ?_, fun τ i h1 h2 hi => ?_⟩
    · rw [trotInv_else _ _ _ _ (notCarry t ht), ← hs.keep t h x ht]
      by_cases hx : ∀ i < P.w, h = h0 → x ≠ rec P k i
      · exact fr t h x hx
      · push Not at hx
        obtain ⟨i, hi, rfl, rfl⟩ := hx
        exact kp t i hi ht
    · by_cases hc : t ∈ carryTapes (m := m) (B := B)
      · rw [trotInv_carry _ _ _ _ hc, fr _ _ _ fun _ _ e => absurd e hh]
        exact hs.other t h _ ht hh
      · rw [trotInv_else _ _ _ _ hc, fr _ _ _ fun _ _ e => absurd e hh]
        exact hs.other t h _ ht hh
    · have hne : τ ≠ k := by omega
      have o := fun t => other_rec t h0 τ i h2 hi fun _ => hne
      obtain ⟨f1, f2, f3, f4, f5⟩ := hs.fresh τ i (by omega) h2 hi
      have nc : ∀ t : Tp m B, t ≠ .cJ → t ≠ .cD → t ≠ .cB → t ≠ .cQ →
          t ∉ carryTapes (m := m) (B := B) := fun t a b c d => by
        simp [carryTapes, a, b, c, d]
      refine ⟨fun j => ?_, ?_, fun κ => ?_, ?_, ?_⟩
      · rw [trotInv_else _ _ _ _ (nc _ (by simp) (by simp) (by simp) (by simp)), o]; exact f1 j
      · rw [trotInv_else _ _ _ _ (nc _ (by simp) (by simp) (by simp) (by simp)), o]; exact f2
      · rw [trotInv_else _ _ _ _ (nc _ (by simp) (by simp) (by simp) (by simp)), o]; exact f3 κ
      · rw [trotInv_else _ _ _ _ (nc _ (by simp) (by simp) (by simp) (by simp)), o]; exact f4
      · rw [trotInv_else _ _ _ _ (nc _ (by simp) (by simp) (by simp) (by simp)), o]; exact f5
    · have cm : ∀ (t : Tp m B) (val' : ℕ → Bool), t ∈ carryTapes (m := m) (B := B) →
          (∀ i < P.w, s' (t, h0, rec P k i) = val' i) →
          (∀ τ i, τ < P.Nr → i < P.w → τ ≠ k → s (t, h0, rec P τ i) = false) →
          trotInv carryTapes P.w s' (t, h0, rec P τ i) = (decide (τ = k + 1) && val' i) := by
        intro t val' ht hv hz
        refine carry_move h0 hP s' t k hNr val' ht (fun σ j hσ hj => ?_) τ i hτ hi
        by_cases e : σ = k
        · subst e; rw [hv j hj, decide_eq_true rfl, Bool.true_and]
        · rw [other_rec t h0 σ j hσ hj fun _ => e, hz σ j hσ hj e, decide_eq_false e,
            Bool.false_and]
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine cm .cJ _ (by simp [carryTapes]) (fun i hi => (val i hi).1) fun σ j hσ hj e => ?_
        rw [(hs.carry σ j hσ hj).1, decide_eq_false e, Bool.false_and]
      · refine cm .cD _ (by simp [carryTapes]) (fun i hi => (val i hi).2.1) fun σ j hσ hj e => ?_
        rw [(hs.carry σ j hσ hj).2.1, decide_eq_false e, Bool.false_and]
      · refine cm .cB _ (by simp [carryTapes]) (fun i hi => (val i hi).2.2.1)
          fun σ j hσ hj e => ?_
        rw [(hs.carry σ j hσ hj).2.2.1, decide_eq_false e, Bool.false_and]
      · refine cm .cQ _ (by simp [carryTapes]) (fun i hi => (val i hi).2.2.2.1)
          fun σ j hσ hj e => ?_
        rw [(hs.carry σ j hσ hj).2.2.2, decide_eq_false e, Bool.false_and]
    · have nc : ∀ t : Tp m B, t ≠ .cJ → t ≠ .cD → t ≠ .cB → t ≠ .cQ →
          t ∉ carryTapes (m := m) (B := B) := fun t a b c d => by
        simp [carryTapes, a, b, c, d]
      have n1 := nc .rI (by simp) (by simp) (by simp) (by simp)
      have n2 := fun κ => nc (.rC κ) (by simp) (by simp) (by simp) (by simp)
      have n3 := nc .wB (by simp) (by simp) (by simp) (by simp)
      simp only [trotInv_else _ _ _ _ n1, trotInv_else _ _ _ _ (n2 _), trotInv_else _ _ _ _ n3]
      by_cases e : τ = k
      · subst e
        obtain ⟨_, _, _, _, v5, v6, v7⟩ := val i hi
        exact ⟨v5, v6, v7⟩
      · have o := fun t => other_rec t h0 τ i h2 hi fun _ => e
        simp only [o]
        exact hs.done τ i (by omega) h2 hi
  -- the record program
  intro s' es'
  have hview : ∀ t i, view h0 (rbase P k) s t i = s (t, h0, rec P k i) := fun _ _ => rfl
  have hfresh := fun i (hi : i < P.w) => hs.fresh k i le_rfl hkN hi
  have hcarry := fun i (hi : i < P.w) => hs.carry k i hkN hi
  by_cases hmain : k % per m = 0
  · obtain ⟨v, hv⟩ := Nat.dvd_of_mod_eq_zero hmain
    have hvN : v < P.N := by
      rw [hv] at hk
      exact Nat.lt_of_mul_lt_mul_left hk
    have hdiv : k / per m = v := by
      rw [hv]; exact Nat.mul_div_cancel_left v (by unfold per; omega)
    have hvsk : vs m k = v := by rw [hv]; exact vs_main v
    have hvs1 : vs m (k + 1) = v + 1 := by rw [hv]; exact vs_succ_main v
    have es : s' = slotF hM hP h0 (rbase P k) s := by
      rw [es']; unfold recF; rw [if_pos hmain]
    have spec := slot_spec (Φ := Φ) hM hP h0 (rbase P k) hr (cnt P X v) (bt P X J v) (J v)
      (dd P X v) (qq P X v)
    have hXk : view h0 (rbase P k) s .sX 0 = X v := by
      rw [hview, hs.keep .sX _ _ (by simp [Wr]), hv, hX v hvN]
    have pre : SlotPre P (cnt P X v) (bt P X J v) (J v) (dd P X v) (qq P X v)
        (view h0 (rbase P k) s) := by
      refine ⟨fun j i hi => (hfresh i hi).1 j, fun i hi => (hfresh i hi).2.1,
        fun i hi => (hfresh i hi).2.2.2.1, fun i hi => (hfresh i hi).2.2.2.2,
        fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
        cnt_lt X v, bt_lt X J v, hJlt v⟩
      · rw [hview, (hcarry i hi).1, decide_eq_true rfl, Bool.true_and, hvsk]
      · rw [hview, (hcarry i hi).2.1, decide_eq_true rfl, Bool.true_and, hvsk]
      · rw [hview, (hcarry i hi).2.2.2, decide_eq_true rfl, Bool.true_and, hvsk]
      · rw [hview, (hcarry i hi).2.2.1, decide_eq_true rfl, Bool.true_and, hvsk]
      · rw [hview, hs.keep .rJ _ _ (by simp [Wr]), hv, hJ v hvN i hi]
    have post := spec.eff s pre
    rw [← es] at post
    refine ⟨fun t h x hx => ?_, fun t i hi ht => ?_, fun i hi => ?_⟩
    · rw [es]
      refine spec.frame s _ fun t' i hi e => ?_
      obtain ⟨_, e2⟩ := Prod.mk.inj e
      obtain ⟨e2, e3⟩ := Prod.mk.inj e2
      exact hx i hi e2 e3
    · have := post.same t i hi (fun e => ht (e ▸ trivial)) (fun e => ht (e ▸ trivial))
        (fun e => ht (e ▸ trivial)) (fun e => ht (e ▸ trivial)) (fun e => ht (e ▸ trivial))
        (fun e => ht (e ▸ trivial)) (fun j e => ht (e ▸ trivial)) (fun e => ht (e ▸ trivial))
      exact this
    · refine ⟨?_, ?_, ?_, ?_, ?_, fun κ => ?_, ?_⟩
      · rw [hvs1]; have := post.cJ i hi; rw [hXk] at this; exact this
      · rw [hvs1]; have := post.cD i hi; rw [hXk] at this; exact this
      · rw [hvs1]; have := post.cB i hi; rw [hXk] at this; exact this
      · rw [hvs1]; have := post.cQ i hi; rw [hXk] at this; exact this
      · rw [decide_eq_true hmain, Bool.true_and, hdiv]
        have := post.rI i hi; rw [hXk] at this; exact this
      · rw [decide_eq_false (by omega), Bool.false_and]
        have := post.same (.rC κ) i hi (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (fun _ => by simp) (by simp)
        exact this.trans ((hfresh i hi).2.2.1 κ)
      · rw [decide_eq_true hmain, Bool.true_and, hdiv]
        have := post.wB i hi; rw [hXk] at this; exact this
  · have hvs1 : vs m (k + 1) = vs m k := vs_succ_off k hmain
    have hvsk : vs m k = k / per m + 1 := vs_off k hmain
    have hmod := Nat.mod_lt k (show 0 < per m by unfold per; omega)
    have cv : ∀ i < P.w,
        s (.cJ, h0, rec P k i) = bits P.nb (cnt P X (vs m (k + 1))) i ∧
        s (.cD, h0, rec P k i) = at0 (dd P X (vs m (k + 1))) i ∧
        s (.cB, h0, rec P k i) = bits P.nt (bt P X J (vs m (k + 1))) i ∧
        s (.cQ, h0, rec P k i) = at0 (qq P X (vs m (k + 1))) i := by
      intro i hi
      obtain ⟨a, b, c, d⟩ := hcarry i hi
      rw [decide_eq_true rfl, Bool.true_and] at a b c d
      rw [hvs1]
      exact ⟨a, b, c, d⟩
    by_cases hctl : k % per m % 2 = 0 ∧ k % per m / 2 - 1 < m
    · let κ0 : Fin m := ⟨k % per m / 2 - 1, hctl.2⟩
      have hκ : k % per m = 2 * κ0.val + 2 := by
        show k % per m = 2 * (k % per m / 2 - 1) + 2
        omega
      have es : s' = bcastF (blk hM hP h0 (rbase P k)) .cQ (.rC κ0) P.w s := by
        rw [es']; unfold recF; rw [if_neg hmain, dif_pos hctl]
      have spec := b_bcast (Φ := Φ) hM hP h0 (rbase P k) .cQ (.rC κ0) (by simp)
      have post := spec.eff s (fun i hi => (hfresh i hi).2.2.1 κ0)
      rw [← es] at post
      obtain ⟨pv, ps⟩ := post
      refine ⟨fun t h x hx => ?_, fun t i hi ht => ?_, fun i hi => ?_⟩
      · rw [es]
        refine spec.frame s _ fun t' i hi e => ?_
        obtain ⟨_, e2⟩ := Prod.mk.inj e
        obtain ⟨e2, e3⟩ := Prod.mk.inj e2
        exact hx i hi e2 e3
      · exact ps t i hi (by
          rw [List.mem_singleton]
          exact fun e => ht (e ▸ trivial))
      · have same : ∀ t : Tp m B, t ≠ .rC κ0 → s' (t, h0, rec P k i) = s (t, h0, rec P k i) :=
          fun t ht => ps t i hi (by simpa using ht)
        obtain ⟨a, b, c, d⟩ := cv i hi
        refine ⟨(same _ (by simp)).trans a, (same _ (by simp)).trans b,
          (same _ (by simp)).trans c, (same _ (by simp)).trans d, ?_, fun κ => ?_, ?_⟩
        · rw [same _ (by simp), (hfresh i hi).2.1, decide_eq_false hmain, Bool.false_and]
        · by_cases e : κ = κ0
          · rw [e, decide_eq_true hκ, Bool.true_and]
            refine (pv i hi).trans ?_
            show s (.cQ, h0, rec P k 0) = _
            rw [(hcarry 0 hw0).2.2.2, decide_eq_true rfl, Bool.true_and, hvsk]
            simp [at0]
          · rw [same _ (fun h => e (Tp.rC.inj h)), (hfresh i hi).2.2.1 κ,
              decide_eq_false (fun h => e (Fin.ext (by omega))), Bool.false_and]
        · rw [same _ (by simp), (hfresh i hi).2.2.2.1, decide_eq_false hmain, Bool.false_and]
    · have es : s' = s := by
        rw [es']; unfold recF; rw [if_neg hmain, dif_neg hctl]
      rw [es]
      refine ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun i hi => ?_⟩
      obtain ⟨a, b, c, d⟩ := cv i hi
      refine ⟨a, b, c, d, ?_, fun κ => ?_, ?_⟩
      · rw [(hfresh i hi).2.1, decide_eq_false hmain, Bool.false_and]
      · rw [(hfresh i hi).2.2.1 κ, decide_eq_false, Bool.false_and]
        intro h
        have := κ.isLt
        exact hctl ⟨by omega, by omega⟩
      · rw [(hfresh i hi).2.2.2.1, decide_eq_false hmain, Bool.false_and]

lemma inv_zero (s1 : Ix m B H P → Bool) (X : ℕ → Bool) (J : ℕ → ℕ)
    (hz : ∀ t h x, Wr t → s1 (t, h, x) = false) : Inv h0 s1 X J 0 s1 := by
  have hv : vs m 0 = 0 := by
    unfold vs per
    rw [Nat.zero_add]
    exact Nat.div_eq_of_lt (by omega)
  refine ⟨fun _ _ _ _ => rfl, fun t h x ht _ => hz t h x ht, fun τ i _ _ _ => ?_,
    fun τ i _ _ => ?_, fun τ i h _ _ => absurd h (Nat.not_lt_zero _)⟩
  · exact ⟨fun j => hz (.tmp j) _ _ trivial, hz .rI _ _ trivial,
      fun κ => hz (.rC κ) _ _ trivial, hz .wB _ _ trivial, hz .pacc _ _ trivial⟩
  · rw [hv, hz .cJ _ _ trivial, hz .cD _ _ trivial, hz .cB _ _ trivial, hz .cQ _ _ trivial]
    simp [bits, at0, cnt, dd, bt, qq]

lemma inv_loop (hr : P.r < 2 ^ P.nb) (s1 : Ix m B H P → Bool) (X : ℕ → Bool) (J : ℕ → ℕ)
    (hz : ∀ t h x, Wr t → s1 (t, h, x) = false)
    (hX : ∀ v < P.N, s1 (.sX, h0, rec P (per m * v) 0) = X v)
    (hJ : ∀ v < P.N, ∀ i < P.w, s1 (.rJ, h0, rec P (per m * v) i) = bits P.mj (J v) i)
    (hJlt : ∀ v, J v < 2 ^ P.mj) :
    Inv h0 s1 X J (per m * P.N) (loopF hM hP h0 (per m * P.N) s1) := by
  have key : ∀ k ≤ per m * P.N, Inv h0 s1 X J k (loopF hM hP h0 k s1) := by
    intro k
    induction k with
    | zero => intro _; exact inv_zero h0 s1 X J hz
    | succ k ih =>
      intro hk
      have e : loopF hM hP h0 (k + 1) s1 = loopStep hM hP h0 k (loopF hM hP h0 k s1) := by
        unfold loopF
        rw [List.range_succ, runList_append]
        rfl
      rw [e]
      exact inv_step hM hP h0 hr s1 X J k (by omega) _ (ih (by omega)) hX hJ hJlt
  exact key _ le_rfl

end OptLocalHamSim.Dev.Ctl
end

section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace OptLocalHamSim.Dev.Ctl

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T5 OptLocalHamSim.Dev.T16

variable {D q K : ℕ} {L : Fin D → ℕ} {m B : ℕ} {H : Type} [Fintype H] [DecidableEq H]
variable {P : Prm} [NeZero P.n] {Φ : Ix m B H P → Wire L q K}
variable (hM : Mach Φ) (hP : P.Good m) (h0 : H)

/-- XOR tape `a` into tape `b` at the places `X`. -/
def tcopy (a b : Tp m B) (X : Finset (H × ZMod P.n)) (s : Ix m B H P → Bool) :
    Ix m B H P → Bool :=
  fun x => if x.1 = b ∧ x.2 ∈ X then xor (s x) (s (a, x.2)) else s x

include hM in
lemma tcopyCl (a b : Tp m B) (hab : a ≠ b) (X : Finset (H × ZMod P.n)) :
    Cl Φ Set.univ 1 (tcopy a b X) := by
  classical
  let T : Finset (Ix m B H P) := {b} ×ˢ X
  have memT : ∀ x, x ∈ T ↔ x.1 = b ∧ x.2 ∈ X := fun x => by
    simp only [T, Finset.mem_product, Finset.mem_singleton]
  refine (gcopyCl hM.inj T (fun x => (a, x.2)) ?_ ?_ ?_).congr (fun s => ?_) (fun _ => rfl)
  · intro x hx y hy h
    have h2 : x.2 = y.2 := (Prod.mk.inj h).2
    exact Prod.ext (((memT x).1 hx).1.trans ((memT y).1 hy).1.symm) h2
  · intro x _ h
    exact hab ((memT _).1 h).1
  · intro x _
    obtain ⟨t, h, r⟩ := x
    exact hM.near _ _ _ _ _ (Or.inl rfl)
  · funext x
    unfold gcopy tcopy
    exact if_congr (memT x) rfl rfl

/-- The offsets `< k` of the main records. -/
noncomputable def mainPos (m : ℕ) (P : Prm) [NeZero P.n] (h0 : H) (S : Finset ℕ) :
    Finset (H × ZMod P.n) :=
  (Finset.range P.N ×ˢ S).image fun a => (h0, rec P (per m * a.1) a.2)

lemma mem_mainPos {S : Finset ℕ} {h : H} {x : ZMod P.n} :
    (h, x) ∈ mainPos m P h0 S ↔ h = h0 ∧ ∃ v < P.N, ∃ i ∈ S, x = rec P (per m * v) i := by
  unfold mainPos
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨v, i⟩, hm, e⟩
    rw [Finset.mem_product, Finset.mem_range] at hm
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact ⟨e1.symm, v, hm.1, i, hm.2, e2.symm⟩
  · rintro ⟨rfl, v, hv, i, hi, rfl⟩
    exact ⟨(v, i), Finset.mem_product.2 ⟨Finset.mem_range.2 hv, hi⟩, rfl⟩

include hP in
lemma per_lt {v : ℕ} (hv : v < P.N) : per m * v < P.Nr := by
  have h1 := hP.Nr_ge
  have h2 : (v + 1) * (m + 1) ≤ P.N * (m + 1) := Nat.mul_le_mul_right _ hv
  have e : per m * v = 2 * (v * (m + 1)) := by unfold per; ring
  have e2 : (v + 1) * (m + 1) = v * (m + 1) + (m + 1) := by ring
  omega

include hP in
lemma mem_mainPos_rec {S : Finset ℕ} (hS : ∀ i ∈ S, i < P.w) {h : H} {τ i : ℕ} (hτ : τ < P.Nr)
    (hi : i < P.w) : (h, rec P τ i) ∈ mainPos m P h0 S ↔
      h = h0 ∧ τ % per m = 0 ∧ τ / per m < P.N ∧ i ∈ S := by
  rw [mem_mainPos]
  constructor
  · rintro ⟨e, v, hv, j, hj, ex⟩
    obtain ⟨e1, e2⟩ := rec_inj hτ (per_lt hP hv) hi (hS j hj) ex
    refine ⟨e, ?_, ?_, e2 ▸ hj⟩
    · rw [e1]; exact Nat.mul_mod_right _ _
    · rw [e1, Nat.mul_div_cancel_left v (by unfold per; omega)]; exact hv
  · rintro ⟨e, h1, h2, h3⟩
    refine ⟨e, τ / per m, h2, i, h3, ?_⟩
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h1)]

/-- One step of the broadcast of `rY` along the slot blocks. -/
noncomputable def yStep (i : ℕ) (s : Ix m B H P → Bool) : Ix m B H P → Bool :=
  gcopy ((mainPos m P h0 {i + 1}).image fun a => ((Tp.rY : Tp m B), a))
    (fun x => (x.1, x.2.1, x.2.2 - 1)) s

lemma rec_succ (τ i : ℕ) : rec P τ (i + 1) - 1 = rec P τ i := by
  unfold rec
  push_cast
  ring

include hM hP in
lemma yStepCl (i : ℕ) (hi : i + 1 < P.w) :
    Cl Φ Set.univ 1 (yStep (m := m) (B := B) (P := P) h0 i) := by
  have mem : ∀ x, x ∈ (mainPos m P h0 {i + 1}).image (fun a => ((Tp.rY : Tp m B), a)) →
      x.1 = Tp.rY ∧ x.2.1 = h0 ∧ ∃ v < P.N, x.2.2 = rec P (per m * v) (i + 1) := by
    intro x hx
    obtain ⟨⟨h, y⟩, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨e, v, hv, j, hj, ex⟩ := (mem_mainPos h0).1 hy
    rw [Finset.mem_singleton.1 hj] at ex
    exact ⟨rfl, e, v, hv, ex⟩
  refine gcopyCl hM.inj _ _ ?_ ?_ ?_
  · intro x _ y _ e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain ⟨e2, e3⟩ := Prod.mk.inj e2
    exact Prod.ext e1 (Prod.ext e2 (sub_left_injective e3))
  · intro x hx h
    obtain ⟨_, _, v, hv, e⟩ := mem x hx
    obtain ⟨_, _, v', hv', e'⟩ := mem _ h
    dsimp only at e'
    rw [e, rec_succ] at e'
    have := (rec_inj (per_lt hP hv) (per_lt hP hv') (by omega) hi e').2
    omega
  · intro x _
    obtain ⟨t, h, r⟩ := x
    exact hM.near _ _ _ _ _ (Or.inr (Or.inl (by ring)))

noncomputable def copySig (s : Ix m B H P → Bool) : Ix m B H P → Bool :=
  let s := tcopy .sA .rA (mainPos m P h0 (Finset.range P.a)) s
  let s := tcopy .sJ .rJ (mainPos m P h0 (Finset.range P.mj)) s
  let s := tcopy .sZ .rZ (mainPos m P h0 (Finset.range P.mj)) s
  let s := tcopy .sY .rY (mainPos m P h0 {0}) s
  runList (yStep h0) (List.range (P.w - 1)) s

include hM hP in
lemma copySigCl : Cl Φ Set.univ (4 + (P.w - 1)) (copySig (m := m) (B := B) (P := P) h0) := by
  have c1 := tcopyCl hM (.sA : Tp m B) .rA (by simp) (mainPos m P h0 (Finset.range P.a))
  have c2 := tcopyCl hM (.sJ : Tp m B) .rJ (by simp) (mainPos m P h0 (Finset.range P.mj))
  have c3 := tcopyCl hM (.sZ : Tp m B) .rZ (by simp) (mainPos m P h0 (Finset.range P.mj))
  have c4 := tcopyCl hM (.sY : Tp m B) .rY (by simp) (mainPos m P h0 {0})
  have c5 := Cl.list' hM.inj (yStep (m := m) (B := B) (P := P) h0) 1
    (List.range (P.w - 1)) (W := Set.univ) fun i hi =>
      yStepCl hM hP h0 i (by have := List.mem_range.1 hi; omega)
  rw [List.length_range, mul_one] at c5
  have := Cl.comp hM.inj (Cl.comp hM.inj (Cl.comp hM.inj (Cl.comp hM.inj c1 c2) c3) c4) c5
  exact (this.mono subset_rfl (by omega)).congr (fun _ => rfl) (fun _ => rfl)

include hP in
lemma yRun (k : ℕ) (hk : k < P.w) (s : Ix m B H P → Bool)
    (hz : ∀ v < P.N, ∀ i, 0 < i → i < P.w → s (.rY, h0, rec P (per m * v) i) = false) :
    (∀ x : Ix m B H P, (x.1 ≠ .rY ∨ x.2 ∉ mainPos m P h0 (Finset.range P.w)) →
      runList (yStep h0) (List.range k) s x = s x) ∧
    (∀ v < P.N, ∀ i < P.w, runList (yStep h0) (List.range k) s (.rY, h0, rec P (per m * v) i) =
      if i ≤ k then s (.rY, h0, rec P (per m * v) 0) else false) := by
  induction k with
  | zero =>
    refine ⟨fun _ _ => rfl, fun v hv i hi => ?_⟩
    by_cases h : i = 0
    · subst h; rw [if_pos le_rfl]; rfl
    · rw [if_neg (by omega)]; exact hz v hv i (by omega) hi
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have e : runList (yStep h0) (List.range (k + 1)) s =
        yStep h0 k (runList (yStep h0) (List.range k) s) := by
      rw [List.range_succ, runList_append]; rfl
    rw [e]
    generalize runList (yStep h0) (List.range k) s = s' at h1 h2 ⊢
    have memX : ∀ x : Ix m B H P,
        x ∈ (mainPos m P h0 {k + 1}).image (fun a => ((Tp.rY : Tp m B), a)) ↔
          x.1 = .rY ∧ x.2 ∈ mainPos m P h0 {k + 1} := by
      intro x
      rw [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨rfl, ha⟩
      · rintro ⟨e1, e2⟩; exact ⟨x.2, e2, Prod.ext e1.symm rfl⟩
    constructor
    · intro x hx
      unfold yStep gcopy
      rw [if_neg, h1 x hx]
      rw [memX]
      rintro ⟨e1, e2⟩
      rcases hx with hx | hx
      · exact hx e1
      · obtain ⟨h, y⟩ := x.2
        rcases hx2 : x.2 with ⟨h', y'⟩
        rw [hx2] at e2 hx
        obtain ⟨eh, v, hv, j, hj, ex⟩ := (mem_mainPos h0).1 e2
        rw [Finset.mem_singleton.1 hj] at ex
        exact hx ((mem_mainPos h0).2 ⟨eh, v, hv, k + 1, Finset.mem_range.2 hk, ex⟩)
    · intro v hv i hi
      have hlt := per_lt (m := m) hP hv
      unfold yStep gcopy
      have hmem : ((Tp.rY : Tp m B), h0, rec P (per m * v) i) ∈
          (mainPos m P h0 {k + 1}).image (fun a => ((Tp.rY : Tp m B), a)) ↔ i = k + 1 := by
        rw [memX]
        constructor
        · rintro ⟨_, e2⟩
          have := (mem_mainPos_rec hP h0 (by simpa using hk) hlt hi).1 e2
          simpa using this.2.2.2
        · rintro rfl
          refine ⟨rfl, (mainPos m P h0 _).mem_def.2 ?_⟩
          exact (mem_mainPos h0).2 ⟨rfl, v, hv, k + 1, Finset.mem_singleton_self _, rfl⟩
      by_cases hik : i = k + 1
      · rw [if_pos (hmem.2 hik)]
        dsimp only
        rw [h2 v hv i hi, hik, rec_succ, h2 v hv k (by omega), if_neg (by omega), if_pos le_rfl,
          if_pos le_rfl, Bool.false_xor]
      · rw [if_neg (fun h => hik (hmem.1 h)), h2 v hv i hi]
        exact if_congr (by omega) rfl rfl

/-- The record tapes. -/
def recTapes : Finset (Tp m B) :=
  {Tp.rI, Tp.rA, Tp.rJ, Tp.rY, Tp.rZ} ∪ Finset.univ.image Tp.rC

/-! ### Broadcast to the other lines -/

def lcopy (S : Finset H) (par : H → H) (s : Ix m B H P → Bool) : Ix m B H P → Bool :=
  fun x => if x.1 ∈ recTapes (m := m) (B := B) ∧ x.2.1 ∈ S then
    xor (s x) (s (x.1, par x.2.1, x.2.2)) else s x

/-- A broadcast schedule: every stage informs new lines from adjacent informed lines. -/
def Stages (Φ : Ix m B H P → Wire L q K) : Finset H → List (Finset H × (H → H)) → Prop
  | I, [] => I = Finset.univ
  | I, (S, par) :: l => (∀ h ∈ S, h ∉ I ∧ par h ∈ I) ∧ Set.InjOn par S ∧
      (∀ h ∈ S, ∀ t x, Adj Φ (t, par h, x) (t, h, x)) ∧ Stages Φ (I ∪ S) l

noncomputable def bcF (stages : List (Finset H × (H → H))) :
    (Ix m B H P → Bool) → (Ix m B H P → Bool) :=
  runList (fun a => lcopy a.1 a.2) stages

include hM in
lemma bcCl (stages : List (Finset H × (H → H))) (I : Finset H) (hs : Stages Φ I stages) :
    Cl Φ Set.univ stages.length (bcF (m := m) (B := B) (P := P) stages) := by
  induction stages generalizing I with
  | nil => exact Run.id hM.inj _ _
  | cons a l ih =>
    obtain ⟨S, par⟩ := a
    obtain ⟨h1, h2, h3, h4⟩ := hs
    have c1 : Cl Φ Set.univ 1 (lcopy (m := m) (B := B) (P := P) S par) := by
      classical
      let T : Finset (Ix m B H P) :=
        recTapes (m := m) (B := B) ×ˢ (S ×ˢ (Finset.univ : Finset (ZMod P.n)))
      have memT : ∀ x, x ∈ T ↔ x.1 ∈ recTapes (m := m) (B := B) ∧ x.2.1 ∈ S := fun x => by
        simp only [T, Finset.mem_product, Finset.mem_univ, and_true]
      refine (gcopyCl hM.inj T (fun x => (x.1, par x.2.1, x.2.2)) ?_ ?_ ?_).congr
        (fun s => ?_) (fun _ => rfl)
      · intro x hx y hy e
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        obtain ⟨e2, e3⟩ := Prod.mk.inj e2
        exact Prod.ext e1 (Prod.ext (h2 ((memT x).1 hx).2 ((memT y).1 hy).2 e2) e3)
      · intro x hx h
        exact (h1 _ ((memT _).1 h).2).1 (h1 _ ((memT x).1 hx).2).2
      · intro x hx
        exact h3 _ ((memT x).1 hx).2 _ _
      · funext x
        unfold gcopy lcopy
        exact if_congr (memT x) rfl rfl
    have := Cl.comp hM.inj c1 (ih (I ∪ S) h4)
    exact (this.mono subset_rfl (by simp [Nat.add_comm])).congr (fun _ => rfl) (fun _ => rfl)

lemma bc_spec (stages : List (Finset H × (H → H))) (I : Finset H) (hs : Stages Φ I stages)
    (f : Tp m B → ZMod P.n → Bool) (s : Ix m B H P → Bool)
    (hI : ∀ t ∈ recTapes (m := m) (B := B), ∀ h ∈ I, ∀ x, s (t, h, x) = f t x)
    (hN : ∀ t ∈ recTapes (m := m) (B := B), ∀ h ∉ I, ∀ x, s (t, h, x) = false) :
    (∀ t ∈ recTapes (m := m) (B := B), ∀ h x, bcF stages s (t, h, x) = f t x) ∧
    (∀ t ∉ recTapes (m := m) (B := B), ∀ h x, bcF stages s (t, h, x) = s (t, h, x)) := by
  induction stages generalizing I s with
  | nil =>
    refine ⟨fun t ht h x => hI t ht h ?_ x, fun _ _ _ _ => rfl⟩
    rw [show I = Finset.univ from hs]
    exact Finset.mem_univ _
  | cons a l ih =>
    obtain ⟨S, par⟩ := a
    obtain ⟨h1, h2, h3, h4⟩ := hs
    have e : bcF (m := m) (B := B) (P := P) ((S, par) :: l) s = bcF l (lcopy S par s) := rfl
    rw [e]
    have := ih (I ∪ S) h4 (lcopy S par s) (fun t ht h hh x => ?_) (fun t ht h hh x => ?_)
    · refine ⟨this.1, fun t ht h x => (this.2 t ht h x).trans ?_⟩
      unfold lcopy
      rw [if_neg fun hh => ht hh.1]
    · unfold lcopy
      by_cases hS : h ∈ S
      · rw [if_pos ⟨ht, hS⟩, hN t ht h (h1 h hS).1, hI t ht _ (h1 h hS).2, Bool.false_xor]
      · rw [if_neg fun hh' => hS hh'.2]
        rcases Finset.mem_union.1 hh with hh | hh
        · exact hI t ht h hh x
        · exact absurd hh hS
    · rw [Finset.mem_union, not_or] at hh
      unfold lcopy
      rw [if_neg fun hh' => hh.2 hh'.2]
      exact hN t ht h hh.1 x

/-! ### The whole precomputation -/

noncomputable def preF (stages : List (Finset H × (H → H))) (s : Ix m B H P → Bool) :
    Ix m B H P → Bool :=
  bcF stages (loopF hM hP h0 (per m * P.N) (copySig h0 s))

def preD (m : ℕ) (P : Prm) (nst : ℕ) : ℕ :=
  4 + (P.w - 1) + per m * P.N * (slotD P + P.w + P.w * 6) + nst

lemma preCl (hr : P.r < 2 ^ P.nb) (stages : List (Finset H × (H → H)))
    (hs : Stages Φ {h0} stages) :
    Cl Φ Set.univ (preD m P stages.length) (preF hM hP h0 stages) :=
  Cl.comp hM.inj (Cl.comp hM.inj (copySigCl hM hP h0) (loopCl hM hP h0 hr _))
    (bcCl hM stages {h0} hs)

/-- Signal tapes. -/
def IsSig : Tp m B → Prop
  | .sX | .sA | .sJ | .sP | .sY | .sZ => True
  | _ => False

/-- Tapes that the precomputation leaves clean. -/
def Clean : Tp m B → Prop
  | .acc | .s1 | .s2 | .uJ | .vJ | .uZ | .vZ | .F _ | .busU _ | .busV _ | .fc _ => True
  | _ => False

section Spec

variable (s0 : Ix m B H P → Bool)

def sigX (v : ℕ) : Bool := s0 (.sX, h0, rec P (per m * v) 0)

def sigJ (v : ℕ) : ℕ := bval (fun (_ : Unit) i => s0 (.sJ, h0, rec P (per m * v) i)) () P.mj

lemma sigJ_lt (v : ℕ) : sigJ h0 s0 v < 2 ^ P.mj := bval_lt _ _ _

lemma sigJ_testBit (v i : ℕ) (hi : i < P.mj) :
    (sigJ h0 s0 v).testBit i = s0 (.sJ, h0, rec P (per m * v) i) := by
  unfold sigJ
  rw [testBit_bval, decide_eq_true hi, Bool.true_and]

/-- `τ` is the main record of a slot. -/
def isMain (m : ℕ) (P : Prm) (τ : ℕ) : Bool := decide (τ % per m = 0 ∧ τ / per m < P.N)

/-- The state after the precomputation. -/
structure Rec (s : Ix m B H P → Bool) : Prop where
  sig : ∀ t h x, IsSig t → s (t, h, x) = s0 (t, h, x)
  clean : ∀ t h x, Clean t → s (t, h, x) = false
  rI : ∀ h τ i, τ < P.Nr → i < P.w → s (.rI, h, rec P τ i) =
    (isMain m P τ && (!(dd P (sigX h0 s0) (τ / per m)) && sigX h0 s0 (τ / per m)))
  rC : ∀ κ : Fin m, ∀ h τ i, τ < P.Nr → i < P.w → s (.rC κ, h, rec P τ i) =
    (decide (τ / per m < P.N ∧ τ % per m = 2 * κ.val + 2) && qq P (sigX h0 s0) (τ / per m + 1))
  rA : ∀ h τ i, τ < P.Nr → i < P.w → s (.rA, h, rec P τ i) =
    (isMain m P τ && decide (i < P.a) && s0 (.sA, h0, rec P τ i))
  rJ : ∀ h τ i, τ < P.Nr → i < P.w → s (.rJ, h, rec P τ i) =
    (isMain m P τ && decide (i < P.mj) && s0 (.sJ, h0, rec P τ i))
  rZ : ∀ h τ i, τ < P.Nr → i < P.w → s (.rZ, h, rec P τ i) =
    (isMain m P τ && decide (i < P.mj) && s0 (.sZ, h0, rec P τ i))
  rY : ∀ h τ i, τ < P.Nr → i < P.w → s (.rY, h, rec P τ i) =
    (isMain m P τ && s0 (.sY, h0, rec P τ 0))
  wB : ∀ τ i, τ < P.Nr → i < P.w → s (.wB, h0, rec P τ i) =
    (isMain m P τ && bits P.nt (bt P (sigX h0 s0) (sigJ h0 s0) (τ / per m + 1)) i)

end Spec

lemma tcopy_ne (a b : Tp m B) (X : Finset (H × ZMod P.n)) (s : Ix m B H P → Bool) (t : Tp m B)
    (y : H × ZMod P.n) (ht : t ≠ b) : tcopy a b X s (t, y) = s (t, y) := by
  unfold tcopy
  rw [if_neg fun h => ht h.1]

lemma tcopy_eq (a b : Tp m B) (X : Finset (H × ZMod P.n)) (s : Ix m B H P → Bool)
    (y : H × ZMod P.n) : tcopy a b X s (b, y) =
      if y ∈ X then xor (s (b, y)) (s (a, y)) else s (b, y) := by
  unfold tcopy
  exact if_congr (by simp) rfl rfl

lemma pre_spec (hr : P.r < 2 ^ P.nb) (stages : List (Finset H × (H → H)))
    (hs : Stages Φ {h0} stages) (s0 : Ix m B H P → Bool)
    (hz : ∀ t h x, ¬ IsSig t → s0 (t, h, x) = false) :
    Rec h0 s0 (preF hM hP h0 stages s0) := by
  have hw0 := hP.w0
  -- the copy stage
  have hrange : ∀ k, k < P.w → ∀ i ∈ Finset.range k, i < P.w := fun k hk i hi =>
    lt_trans (Finset.mem_range.1 hi) hk
  let s4 := tcopy .sY .rY (mainPos m P h0 {0})
    (tcopy .sZ .rZ (mainPos m P h0 (Finset.range P.mj))
      (tcopy .sJ .rJ (mainPos m P h0 (Finset.range P.mj))
        (tcopy .sA .rA (mainPos m P h0 (Finset.range P.a)) s0)))
  let s1 := copySig h0 s0
  have es1 : s1 = runList (yStep h0) (List.range (P.w - 1)) s4 := rfl
  have s4o : ∀ t y, t ≠ .rA → t ≠ .rJ → t ≠ .rZ → t ≠ .rY → s4 (t, y) = s0 (t, y) := by
    intro t y a b c d
    simp only [s4]
    rw [tcopy_ne _ _ _ _ _ _ d, tcopy_ne _ _ _ _ _ _ c, tcopy_ne _ _ _ _ _ _ b,
      tcopy_ne _ _ _ _ _ _ a]
  have zrec : ∀ t : Tp m B, ¬ IsSig t → ∀ y : H × ZMod P.n, s0 (t, y) = false :=
    fun t ht y => hz t y.1 y.2 ht
  have s4A : ∀ y, s4 (.rA, y) = if y ∈ mainPos m P h0 (Finset.range P.a) then s0 (.sA, y)
      else false := by
    intro y
    simp only [s4]
    rw [tcopy_ne _ _ _ _ _ _ (by simp), tcopy_ne _ _ _ _ _ _ (by simp),
      tcopy_ne _ _ _ _ _ _ (by simp), tcopy_eq, zrec .rA (by simp [IsSig]), Bool.false_xor]
  have s4J : ∀ y, s4 (.rJ, y) = if y ∈ mainPos m P h0 (Finset.range P.mj) then s0 (.sJ, y)
      else false := by
    intro y
    simp only [s4]
    rw [tcopy_ne _ _ _ _ _ _ (by simp), tcopy_ne _ _ _ _ _ _ (by simp), tcopy_eq,
      tcopy_ne _ _ _ _ _ _ (by simp), tcopy_ne _ _ _ _ _ _ (by simp),
      zrec .rJ (by simp [IsSig]), Bool.false_xor]
  have s4Z : ∀ y, s4 (.rZ, y) = if y ∈ mainPos m P h0 (Finset.range P.mj) then s0 (.sZ, y)
      else false := by
    intro y
    simp only [s4]
    rw [tcopy_ne _ _ _ _ _ _ (by simp), tcopy_eq, tcopy_ne _ _ _ _ _ _ (by simp),
      tcopy_ne _ _ _ _ _ _ (by simp), tcopy_ne _ _ _ _ _ _ (by simp),
      tcopy_ne _ _ _ _ _ _ (by simp), zrec .rZ (by simp [IsSig]), Bool.false_xor]
  have s4Y : ∀ y, s4 (.rY, y) = if y ∈ mainPos m P h0 {0} then s0 (.sY, y) else false := by
    intro y
    simp only [s4]
    rw [tcopy_eq]
    simp only [tcopy_ne _ _ _ _ _ _ (show (Tp.rY : Tp m B) ≠ .rZ by simp),
      tcopy_ne _ _ _ _ _ _ (show (Tp.rY : Tp m B) ≠ .rJ by simp),
      tcopy_ne _ _ _ _ _ _ (show (Tp.rY : Tp m B) ≠ .rA by simp),
      tcopy_ne _ _ _ _ _ _ (show (Tp.sY : Tp m B) ≠ .rZ by simp),
      tcopy_ne _ _ _ _ _ _ (show (Tp.sY : Tp m B) ≠ .rJ by simp),
      tcopy_ne _ _ _ _ _ _ (show (Tp.sY : Tp m B) ≠ .rA by simp),
      zrec .rY (by simp [IsSig]), Bool.false_xor]
  have yz : ∀ v < P.N, ∀ i, 0 < i → i < P.w → s4 (.rY, h0, rec P (per m * v) i) = false := by
    intro v hv i hi hiw
    rw [s4Y, if_neg]
    intro h
    have := (mem_mainPos_rec hP h0 (by simpa using hw0) (per_lt hP hv) hiw).1 h
    simp at this
    omega
  obtain ⟨y1, y2⟩ := yRun hP h0 (P.w - 1) (by omega) s4 yz
  have s1o : ∀ t y, t ≠ .rY → s1 (t, y) = s4 (t, y) := fun t y ht => by
    rw [es1, y1 (t, y) (Or.inl ht)]
  have s1Y : ∀ h τ i, τ < P.Nr → i < P.w → s1 (.rY, h, rec P τ i) =
      (decide (h = h0) && (isMain m P τ && s0 (.sY, h0, rec P τ 0))) := by
    intro h τ i hτ hi
    by_cases hmem : (h, rec P τ i) ∈ mainPos m P h0 (Finset.range P.w)
    · obtain ⟨e1, e2, e3, _⟩ :=
        (mem_mainPos_rec hP h0 (fun i hi => Finset.mem_range.1 hi) hτ hi).1 hmem
      have ev : per m * (τ / per m) = τ := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero e2)
      have := y2 (τ / per m) e3 i hi
      rw [ev, if_pos (by omega)] at this
      rw [es1, e1, this, s4Y, if_pos]
      · simp [isMain, e2, e3]
      · exact (mem_mainPos_rec hP h0 (by simpa using hw0) hτ hw0).2
          ⟨rfl, e2, e3, Finset.mem_singleton_self _⟩
    · rw [es1, y1 _ (Or.inr hmem), s4Y, if_neg]
      · have : ¬ (h = h0 ∧ isMain m P τ = true) := by
          rintro ⟨e1, e2⟩
          simp only [isMain, decide_eq_true_eq] at e2
          exact hmem ((mem_mainPos_rec hP h0 (fun i hi => Finset.mem_range.1 hi) hτ hi).2
            ⟨e1, e2.1, e2.2, Finset.mem_range.2 hi⟩)
        by_cases e : h = h0
        · have e2 : isMain m P τ = false := by
            rcases hb : isMain m P τ
            · rfl
            · exact absurd ⟨e, hb⟩ this
          rw [e2]; simp
        · rw [decide_eq_false e, Bool.false_and]
      · intro hm
        obtain ⟨eh, v, hv, j, hj, ex⟩ := (mem_mainPos h0).1 hm
        rw [Finset.mem_singleton.1 hj] at ex
        exact hmem ((mem_mainPos h0).2 ⟨eh, v, hv, i, Finset.mem_range.2 hi, by
          obtain ⟨a, b⟩ := rec_inj hτ (per_lt hP hv) hi hw0 ex
          rw [a]⟩)
  -- a copied record tape
  have copied : ∀ (k : ℕ), k < P.w → ∀ (src : Tp m B) h τ i, τ < P.Nr → i < P.w →
      (if (h, rec P τ i) ∈ mainPos m P h0 (Finset.range k) then s0 (src, h, rec P τ i)
        else false) =
      (decide (h = h0) && (isMain m P τ && decide (i < k) && s0 (src, h0, rec P τ i))) := by
    intro k hk src h τ i hτ hi
    have e := mem_mainPos_rec hP h0 (m := m) (h := h) (hrange k hk) hτ hi
    rw [Finset.mem_range] at e
    by_cases hm : (h, rec P τ i) ∈ mainPos m P h0 (Finset.range k)
    · obtain ⟨a, b, c, d⟩ := e.1 hm
      rw [if_pos hm, a]
      simp [isMain, b, c, d]
    · rw [if_neg hm]
      symm
      rw [Bool.eq_false_iff]
      intro h'
      simp only [isMain, Bool.and_eq_true, decide_eq_true_eq] at h'
      exact hm (e.2 ⟨h'.1, h'.2.1.1.1, h'.2.1.1.2, h'.2.1.2⟩)
  have s1sig : ∀ t h x, IsSig t → s1 (t, h, x) = s0 (t, h, x) := by
    intro t h x ht
    have : t ≠ .rA ∧ t ≠ .rJ ∧ t ≠ .rZ ∧ t ≠ .rY := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact ht
    rw [s1o _ _ this.2.2.2, s4o _ _ this.1 this.2.1 this.2.2.1 this.2.2.2]
  have s1zero : ∀ t h x, ¬ IsSig t → t ≠ .rA → t ≠ .rJ → t ≠ .rZ → t ≠ .rY →
      s1 (t, h, x) = false := by
    intro t h x h1 a b c d
    rw [s1o _ _ d, s4o _ _ a b c d]
    exact hz t h x h1
  -- the loop
  have hWr : ∀ t h x, Wr t → s1 (t, h, x) = false := by
    intro t h x ht
    refine s1zero t h x ?_ ?_ ?_ ?_ ?_
    · intro hs'; cases t <;> first | exact hs' | exact ht
    all_goals rintro rfl; exact ht
  have inv := inv_loop hM hP h0 hr s1 (sigX h0 s0) (sigJ h0 s0) hWr
    (fun v _ => s1sig _ _ _ trivial) (fun v hv i hi => by
      have hlt := per_lt (m := m) hP hv
      rw [s1o _ _ (by simp), s4J, copied P.mj hP.mj_lt .sJ h0 _ i hlt hi]
      have hm : isMain m P (per m * v) = true := by
        simp only [isMain, decide_eq_true_eq]
        refine ⟨Nat.mul_mod_right _ _, ?_⟩
        rw [Nat.mul_div_cancel_left v (by unfold per; omega)]; exact hv
      rw [decide_eq_true rfl, Bool.true_and, hm, Bool.true_and]
      unfold bits
      by_cases h : i < P.mj
      · rw [sigJ_testBit h0 s0 v i h]
      · rw [decide_eq_false h, Bool.false_and, Bool.false_and]) (sigJ_lt h0 s0)
  have es2 : preF hM hP h0 stages s0 = bcF stages (loopF hM hP h0 (per m * P.N) s1) := rfl
  generalize hs2 : loopF hM hP h0 (per m * P.N) s1 = s2 at inv es2
  -- the broadcast
  have notWr : ∀ t : Tp m B, (t = .rA ∨ t = .rJ ∨ t = .rZ ∨ t = .rY) → ¬ Wr t := by
    rintro t (rfl | rfl | rfl | rfl) h <;> exact h
  have hother : ∀ t ∈ recTapes (m := m) (B := B), ∀ h ≠ h0, ∀ x, s2 (t, h, x) = false := by
    intro t ht h hh x
    by_cases hw : Wr t
    · exact inv.other t h x hw hh
    · rw [inv.keep t h x hw]
      obtain ⟨τ, i, hτ, hi, rfl⟩ := rec_surj hP x
      have hcases : t = .rA ∨ t = .rJ ∨ t = .rZ ∨ t = .rY := by
        simp only [recTapes, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_image, Finset.mem_univ, true_and] at ht
        rcases ht with (rfl | rfl | rfl | rfl | rfl) | ⟨κ, rfl⟩
        · exact absurd trivial hw
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact absurd trivial hw
      rcases hcases with rfl | rfl | rfl | rfl
      · rw [s1o _ _ (by simp), s4A, copied P.a hP.a_lt .sA h τ i hτ hi, decide_eq_false hh,
          Bool.false_and]
      · rw [s1o _ _ (by simp), s4J, copied P.mj hP.mj_lt .sJ h τ i hτ hi, decide_eq_false hh,
          Bool.false_and]
      · rw [s1o _ _ (by simp), s4Z, copied P.mj hP.mj_lt .sZ h τ i hτ hi, decide_eq_false hh,
          Bool.false_and]
      · rw [s1Y h τ i hτ hi, decide_eq_false hh, Bool.false_and]
  obtain ⟨b1, b2⟩ := bc_spec stages {h0} hs (fun t x => s2 (t, h0, x)) s2
    (fun t _ h hh x => by rw [Finset.mem_singleton.1 hh])
    (fun t ht h hh x => hother t ht h (by simpa using hh) x)
  rw [es2]
  have notRec : ∀ t : Tp m B, t ≠ .rI → t ≠ .rA → t ≠ .rJ → t ≠ .rY → t ≠ .rZ →
      (∀ κ, t ≠ .rC κ) → t ∉ recTapes (m := m) (B := B) := by
    intro t a b c d e f
    simp only [recTapes, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    exact ⟨⟨a, b, c, d, e⟩, fun κ h => f κ h.symm⟩
  have inRec : ∀ t : Tp m B, (t = .rI ∨ t = .rA ∨ t = .rJ ∨ t = .rY ∨ t = .rZ ∨ ∃ κ, t = .rC κ) →
      t ∈ recTapes (m := m) (B := B) := by
    rintro t (rfl | rfl | rfl | rfl | rfl | ⟨κ, rfl⟩) <;> simp [recTapes]
  have hlt_per : ∀ τ, τ < per m * P.N ↔ τ / per m < P.N := by
    intro τ
    rw [Nat.div_lt_iff_lt_mul (by unfold per; omega), Nat.mul_comm]
  have hperNr : per m * P.N < P.Nr := by
    have h1 := hP.Nr_ge
    have e : per m * P.N = 2 * (P.N * (m + 1)) := by unfold per; ring
    omega
  constructor
  · intro t h x ht
    rw [b2 t (by
      refine notRec t ?_ ?_ ?_ ?_ ?_ fun κ => ?_ <;> rintro rfl <;> exact ht), inv.keep, s1sig t h x ht]
    intro hw; cases t <;> first | exact ht | exact hw
  · intro t h x ht
    rw [b2 t (by
      refine notRec t ?_ ?_ ?_ ?_ ?_ fun κ => ?_ <;> rintro rfl <;> exact ht), inv.keep, s1zero]
    · intro hs'; cases t <;> first | exact ht | exact hs'
    all_goals first
      | (rintro rfl; exact ht)
      | (intro hw; cases t <;> first | exact ht | exact hw)
  · intro h τ i hτ hi
    rw [b1 _ (inRec _ (Or.inl rfl))]
    by_cases hk : τ < per m * P.N
    · rw [(inv.done τ i hk hτ hi).1]
      simp [isMain, (hlt_per τ).1 hk]
    · rw [(inv.fresh τ i (by omega) hτ hi).2.1]
      simp [isMain, show ¬ τ / per m < P.N from fun h => hk ((hlt_per τ).2 h)]
  · intro κ h τ i hτ hi
    rw [b1 _ (inRec _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨κ, rfl⟩))))))]
    by_cases hk : τ < per m * P.N
    · rw [(inv.done τ i hk hτ hi).2.1 κ]
      simp [(hlt_per τ).1 hk]
    · rw [(inv.fresh τ i (by omega) hτ hi).2.2.1 κ]
      simp [show ¬ τ / per m < P.N from fun h => hk ((hlt_per τ).2 h)]
  · intro h τ i hτ hi
    rw [b1 _ (inRec _ (Or.inr (Or.inl rfl))), inv.keep _ _ _ (notWr _ (Or.inl rfl)),
      s1o _ _ (by simp), s4A, copied P.a hP.a_lt .sA h0 τ i hτ hi, decide_eq_true rfl,
      Bool.true_and]
  · intro h τ i hτ hi
    rw [b1 _ (inRec _ (Or.inr (Or.inr (Or.inl rfl)))),
      inv.keep _ _ _ (notWr _ (Or.inr (Or.inl rfl))), s1o _ _ (by simp), s4J,
      copied P.mj hP.mj_lt .sJ h0 τ i hτ hi, decide_eq_true rfl, Bool.true_and]
  · intro h τ i hτ hi
    rw [b1 _ (inRec _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
      inv.keep _ _ _ (notWr _ (Or.inr (Or.inr (Or.inl rfl)))), s1o _ _ (by simp), s4Z,
      copied P.mj hP.mj_lt .sZ h0 τ i hτ hi, decide_eq_true rfl, Bool.true_and]
  · intro h τ i hτ hi
    rw [b1 _ (inRec _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
      inv.keep _ _ _ (notWr _ (Or.inr (Or.inr (Or.inr rfl)))), s1Y h0 τ i hτ hi,
      decide_eq_true rfl, Bool.true_and]
  · intro τ i hτ hi
    rw [b2 .wB (notRec _ (by simp) (by simp) (by simp) (by simp) (by simp) fun κ => by simp)]
    by_cases hk : τ < per m * P.N
    · rw [(inv.done τ i hk hτ hi).2.2]
      simp [isMain, (hlt_per τ).1 hk]
    · rw [(inv.fresh τ i (by omega) hτ hi).2.2.2.1]
      simp [isMain, show ¬ τ / per m < P.N from fun h => hk ((hlt_per τ).2 h)]

end OptLocalHamSim.Dev.Ctl
end

section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace OptLocalHamSim.Dev.Ctl

open scoped Matrix

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T5 OptLocalHamSim.Dev.T16

/-! ### Classical programs are bijective -/

section Inverse

variable {D q K : ℕ} {L : Fin D → ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {Ψ : I → Wire L q K}

lemma Cl.injective (hΨ : Function.Injective Ψ) {W : Set I} {d : ℕ}
    {F : (I → Bool) → (I → Bool)} (h : Cl Ψ W d F) : Function.Injective F := by
  obtain ⟨C, h1, _, _, h4⟩ := h.circ
  have hu := circ_unitary C (nn_std C h1)
  have hu' : (Circuit.matrix C)ᴴ * Circuit.matrix C = 1 := Unitary.star_mul_self_of_mem hu
  have inj : Function.Injective (ext Ψ F) := by
    intro y y' e
    by_contra hne
    have := congrFun (congrFun hu' y) y'
    rw [Matrix.mul_apply, Matrix.one_apply_ne hne, Finset.sum_eq_single (ext Ψ F y)] at this
    · rw [Matrix.conjTranspose_apply, h4, h4, if_pos rfl, if_pos e, star_one, one_mul] at this
      exact one_ne_zero this
    · intro x _ hx
      rw [Matrix.conjTranspose_apply, h4, if_neg hx, star_zero, zero_mul]
    · simp
  intro s s' e
  have ex : ∀ t : I → Bool, (fun i => Function.extend Ψ t (fun _ => false) (Ψ i)) = t :=
    fun t => funext fun i => hΨ.extend_apply _ _ _
  have : ext Ψ F (Function.extend Ψ s fun _ => false) =
      ext Ψ F (Function.extend Ψ s' fun _ => false) := by
    funext w
    by_cases hw : ∃ i, Ψ i = w
    · obtain ⟨i, rfl⟩ := hw
      rw [ext_img Ψ hΨ, ext_img Ψ hΨ, ex, ex, e]
    · rw [ext_off Ψ _ _ _ (not_exists.1 hw), ext_off Ψ _ _ _ (not_exists.1 hw),
        Function.extend_apply' _ _ _ hw, Function.extend_apply' _ _ _ hw]
  have := inj this
  rw [← ex s, ← ex s', this]

lemma Cl.exists_inv (hΨ : Function.Injective Ψ) {W : Set I} {d : ℕ}
    {F : (I → Bool) → (I → Bool)} (h : Cl Ψ W d F) :
    ∃ G : (I → Bool) → (I → Bool), Cl Ψ W d G ∧ (∀ s, G (F s) = s) ∧ (∀ s, F (G s) = s) := by
  have hb : Function.Bijective F := Finite.injective_iff_bijective.1 (Cl.injective hΨ h)
  let e := Equiv.ofBijective F hb
  exact ⟨e.symm, Cl.inv hΨ h (fun s => e.symm_apply_apply s) (fun s => e.apply_symm_apply s),
    fun s => e.symm_apply_apply s, fun s => e.apply_symm_apply s⟩

/-! #### Programs that never touch a set of wires -/

/-- `F` neither reads nor writes the wires in `Z`. -/
def Ind (Z : I → Prop) (F : (I → Bool) → (I → Bool)) : Prop :=
  ∀ s s' : I → Bool, (∀ x, ¬ Z x → s x = s' x) →
    (∀ x, ¬ Z x → F s x = F s' x) ∧ (∀ x, Z x → F s' x = s' x)

lemma Ind.comp {Z : I → Prop} {F G : (I → Bool) → (I → Bool)} (hF : Ind Z F) (hG : Ind Z G) :
    Ind Z (G ∘ F) := by
  intro s s' h
  have a := hF s s' h
  have b := hG (F s) (F s') a.1
  exact ⟨b.1, fun x hx => (b.2 x hx).trans (a.2 x hx)⟩

lemma Ind.id (Z : I → Prop) : Ind Z (_root_.id : (I → Bool) → _) :=
  fun _ _ h => ⟨h, fun _ _ => rfl⟩

lemma Ind.runList {α : Type} {Z : I → Prop} (F : α → (I → Bool) → (I → Bool)) (l : List α)
    (h : ∀ a ∈ l, Ind Z (F a)) : Ind Z (runList F l) := by
  induction l with
  | nil => exact Ind.id Z
  | cons a l ih =>
    exact Ind.comp (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

lemma Ind.xorg {Z : I → Prop} (t : I) (g : (I → Bool) → Bool) (ht : ¬ Z t)
    (hg : ∀ s s' : I → Bool, (∀ x, ¬ Z x → s x = s' x) → g s = g s') :
    Ind Z (xorg t g) := by
  intro s s' h
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [xorg_apply, xorg_apply, h t ht, hg s s' h, h x hx]
  · rw [xorg_apply, if_neg]
    rintro rfl
    exact ht hx

lemma Ind.rot {Z : I → Prop} {N : ℕ} {ρ : ZMod N → I} (hρ : Function.Injective ρ)
    (hZ : ∀ r, ¬ Z (ρ r)) : Ind Z (rot ρ) := by
  intro s s' h
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hr : ∃ r, ρ r = x
    · obtain ⟨r, rfl⟩ := hr
      rw [rot_img hρ, rot_img hρ]
      exact h _ (hZ _)
    · rw [rot_off _ (not_exists.1 hr), rot_off _ (not_exists.1 hr)]
      exact h x hx
  · rw [rot_off]
    rintro r rfl
    exact hZ r hx

end Inverse

/-! ### The decoder of one segment -/

variable {D q K : ℕ} {L : Fin D → ℕ} {m B : ℕ} {H : Type} [Fintype H] [DecidableEq H]
variable {P : Prm} [NeZero P.n] {Φ : Ix m B H P → Wire L q K}
variable (hM : Mach Φ) (hP : P.Good m) (h : H) (c : ZMod P.n)

/-- The bus ring of the segment `(h, c)` for the slot `b`. -/
def busR (P : Prm) [NeZero P.n] (h : H) (c : ZMod P.n) (b : Fin B) (k : ZMod (2 * P.w)) :
    Ix m B H P :=
  if k.val < P.w then (.busU b, h, c + (k.val : ZMod P.n))
  else (.busV b, h, c + ((2 * P.w - 1 - k.val : ℕ) : ZMod P.n))

include hP in
lemma busR_inj (b : Fin B) [NeZero (2 * P.w)] : Function.Injective (busR (m := m) P h c b) := by
  intro x y e
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have hwn := w_le_n hP
  apply ZMod.val_injective
  unfold busR at e
  split_ifs at e with a b1 b1
  · obtain ⟨_, e2⟩ := Prod.mk.inj e
    exact cast_inj_lt (by omega) (by omega) (add_left_cancel (Prod.mk.inj e2).2)
  · exact absurd (Prod.mk.inj e).1 (by simp)
  · exact absurd (Prod.mk.inj e).1 (by simp)
  · obtain ⟨_, e2⟩ := Prod.mk.inj e
    have := cast_inj_lt (n := P.n) (i := 2 * P.w - 1 - x.val) (j := 2 * P.w - 1 - y.val)
      (by omega) (by omega) (add_left_cancel (Prod.mk.inj e2).2)
    omega

include hM hP in
lemma busR_cl (b : Fin B) :
    Cl Φ (blk hM hP h c).W 6 (rot (busR (m := m) P h c b)) := by
  have hw := hP.w0
  haveI : NeZero (2 * P.w) := ⟨by omega⟩
  have vneg1 : ∀ k : ZMod (2 * P.w), (-1 - k).val = 2 * P.w - 1 - k.val := by
    intro k
    have hk := ZMod.val_lt k
    have e : (-1 - k) = ((2 * P.w - 1 - k.val : ℕ) : ZMod (2 * P.w)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self,
        ZMod.natCast_zmod_val]
      simp
    rw [e, ZMod.val_natCast_of_lt (by omega)]
  have vneg : ∀ k : ZMod (2 * P.w), k.val ≠ 0 → (-k).val = 2 * P.w - k.val := by
    intro k hk0
    have hk := ZMod.val_lt k
    haveI : NeZero k := ⟨fun e => hk0 (by rw [e, ZMod.val_zero])⟩
    exact ZMod.val_neg_of_ne_zero k
  have near : ∀ (t t' : Tp m B) (i j : ℕ), (j = i ∨ j + 1 = i ∨ i + 1 = j) →
      Adj Φ (t, h, c + (i : ZMod P.n)) (t', h, c + (j : ZMod P.n)) := by
    intro t t' i j hij
    refine hM.near _ _ _ _ _ ?_
    rcases hij with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl (by push_cast; ring)))
    · exact Or.inr (Or.inl (by push_cast; ring))
  have h1 : ∀ r, Adj Φ (busR (m := m) P h c b r) (busR (m := m) P h c b (-1 - r)) := by
    intro r
    have hr := ZMod.val_lt r
    unfold busR
    rw [vneg1]
    split_ifs <;> exact near _ _ _ _ (by omega)
  have h2 : ∀ r, Adj Φ (busR (m := m) P h c b r) (busR (m := m) P h c b (-r)) := by
    intro r
    have hr := ZMod.val_lt r
    by_cases h0 : r.val = 0
    · have : r = 0 := (ZMod.val_eq_zero r).1 h0
      subst this
      rw [neg_zero]
      unfold busR
      split_ifs <;> exact near _ _ _ _ (Or.inl rfl)
    · unfold busR
      rw [vneg r h0]
      split_ifs <;> exact near _ _ _ _ (by omega)
  refine (Cl.rot hM.inj (busR_inj hP h c b) h1 h2).mono ?_ le_rfl
  rintro x ⟨r, rfl⟩
  have hr := ZMod.val_lt r
  unfold busR
  split_ifs with a
  · exact ⟨.busU b, r.val, a, rfl⟩
  · exact ⟨.busV b, 2 * P.w - 1 - r.val, by omega, rfl⟩

/-- Shift the buses of all slots of the segment. -/
noncomputable def busShift (s : Ix m B H P → Bool) : Ix m B H P → Bool :=
  runList (fun b : Fin B => rot (busR (m := m) P h c b)) (List.finRange B) s

include hM hP in
lemma busShift_cl : Cl Φ (blk hM hP h c).W (B * 6) (busShift (m := m) (B := B) (P := P) h c) := by
  have := Cl.list' hM.inj (fun b : Fin B => rot (busR (m := m) P h c b)) 6
    (List.finRange B) (W := (blk hM hP h c).W) fun b _ => busR_cl hM hP h c b
  rwa [List.length_finRange] at this

include hP in
/-- The effect of the shift on the buses, when the second lanes are empty. -/
lemma busShift_val (s : Ix m B H P → Bool) (hV : ∀ b : Fin B, ∀ i < P.w,
      s (.busV b, h, c + (i : ZMod P.n)) = false)
    (hlast : ∀ b : Fin B, s (.busU b, h, c + ((P.w - 1 : ℕ) : ZMod P.n)) = false) :
    (∀ x : Ix m B H P, (∀ b : Fin B, ∀ i < P.w, x ≠ (.busU b, h, c + (i : ZMod P.n)) ∧
        x ≠ (.busV b, h, c + (i : ZMod P.n))) → busShift h c s x = s x) ∧
    (∀ b : Fin B, ∀ i < P.w, busShift h c s (.busV b, h, c + (i : ZMod P.n)) = false) ∧
    (∀ b : Fin B, ∀ i < P.w, busShift h c s (.busU b, h, c + (i : ZMod P.n)) =
      if i = 0 then false else s (.busU b, h, c + ((i - 1 : ℕ) : ZMod P.n))) := by
  have hw := hP.w0
  haveI : NeZero (2 * P.w) := ⟨by omega⟩
  have hwn := w_le_n hP
  -- one slot
  have one : ∀ b : Fin B, ∀ s : Ix m B H P → Bool,
      (∀ x : Ix m B H P, (∀ r, busR (m := m) P h c b r ≠ x) →
        rot (busR (m := m) P h c b) s x = s x) ∧
      (∀ i < P.w, rot (busR (m := m) P h c b) s (.busU b, h, c + (i : ZMod P.n)) =
        if i = 0 then s (.busV b, h, c + ((0 : ℕ) : ZMod P.n))
        else s (.busU b, h, c + ((i - 1 : ℕ) : ZMod P.n))) ∧
      (∀ i < P.w, rot (busR (m := m) P h c b) s (.busV b, h, c + (i : ZMod P.n)) =
        if i + 1 = P.w then s (.busU b, h, c + ((P.w - 1 : ℕ) : ZMod P.n))
        else s (.busV b, h, c + ((i + 1 : ℕ) : ZMod P.n))) := by
    intro b s
    have hρ := busR_inj (m := m) hP h c b
    have ofU : ∀ i < P.w, busR (m := m) P h c b (i : ZMod (2 * P.w)) =
        (.busU b, h, c + (i : ZMod P.n)) := by
      intro i hi
      unfold busR
      rw [ZMod.val_natCast_of_lt (show i < 2 * P.w by omega), if_pos hi]
    have ofV : ∀ i < P.w, busR (m := m) P h c b ((2 * P.w - 1 - i : ℕ) : ZMod (2 * P.w)) =
        (.busV b, h, c + (i : ZMod P.n)) := by
      intro i hi
      unfold busR
      rw [ZMod.val_natCast_of_lt (show 2 * P.w - 1 - i < 2 * P.w by omega),
        if_neg (by omega), show 2 * P.w - 1 - (2 * P.w - 1 - i) = i by omega]
    refine ⟨fun x hx => rot_off s hx, fun i hi => ?_, fun i hi => ?_⟩
    · rw [← ofU i hi, rot_img hρ]
      by_cases h0 : i = 0
      · subst h0
        rw [if_pos rfl, ← ofV 0 hw]
        congr 2
        rw [Nat.cast_zero, zero_sub, Nat.sub_zero, Nat.cast_sub (by omega), ZMod.natCast_self]
        simp
      · rw [if_neg h0, ← ofU (i - 1) (by omega)]
        congr 2
        rw [Nat.cast_sub (by omega), Nat.cast_one]
    · rw [← ofV i hi, rot_img hρ]
      have e : ((2 * P.w - 1 - i : ℕ) : ZMod (2 * P.w)) - 1 =
          ((2 * P.w - 1 - (i + 1) : ℕ) : ZMod (2 * P.w)) := by
        rw [show 2 * P.w - 1 - i = (2 * P.w - 1 - (i + 1)) + 1 by omega, Nat.cast_add,
          Nat.cast_one, add_sub_cancel_right]
      rw [e]
      by_cases hl : i + 1 = P.w
      · rw [if_pos hl, show 2 * P.w - 1 - (i + 1) = P.w - 1 by omega, ofU _ (by omega)]
      · rw [if_neg hl, ofV _ (by omega)]
  have off : ∀ b : Fin B, ∀ x : Ix m B H P, (x.1 ≠ .busU b) → (x.1 ≠ .busV b) →
      ∀ r, busR (m := m) P h c b r ≠ x := by
    intro b x h1 h2 r e
    unfold busR at e
    split_ifs at e
    · exact h1 (e ▸ rfl)
    · exact h2 (e ▸ rfl)
  -- all slots
  have all : ∀ l : List (Fin B), l.Nodup → ∀ s : Ix m B H P → Bool,
      (∀ x : Ix m B H P, (∀ b ∈ l, ∀ r, busR (m := m) P h c b r ≠ x) →
        runList (fun b : Fin B => rot (busR (m := m) P h c b)) l s x = s x) ∧
      (∀ b ∈ l, ∀ t : Tp m B, (t = .busU b ∨ t = .busV b) → ∀ i < P.w,
        runList (fun b : Fin B => rot (busR (m := m) P h c b)) l s (t, h, c + (i : ZMod P.n)) =
          rot (busR (m := m) P h c b) s (t, h, c + (i : ZMod P.n))) := by
    intro l
    induction l with
    | nil => intro _ s; exact ⟨fun _ _ => rfl, fun b hb => absurd hb (by simp)⟩
    | cons a l ih =>
      intro hnd s
      have hal := (List.nodup_cons.1 hnd).1
      obtain ⟨i1, i2⟩ := ih (List.nodup_cons.1 hnd).2 (rot (busR (m := m) P h c a) s)
      refine ⟨fun x hx => ?_, fun b hb t ht i hi => ?_⟩
      · simp only [_root_.OptLocalHamSim.Dev.Ctl.runList]
        rw [i1 x fun b hb => hx b (List.mem_cons_of_mem _ hb),
          rot_off s (hx a List.mem_cons_self)]
      · simp only [_root_.OptLocalHamSim.Dev.Ctl.runList]
        have tag : ∀ b' : Fin B, b' ≠ b → ∀ r, busR (m := m) P h c b' r ≠
            (t, h, c + (i : ZMod P.n)) := by
          intro b' hb'
          refine off b' _ ?_ ?_ <;> rcases ht with rfl | rfl <;> simp [hb'.symm]
        rcases List.mem_cons.1 hb with rfl | hbl
        · rw [i1 _ fun b' hb' => tag b' fun e => hal (e ▸ hb')]
        · have hne : a ≠ b := fun e => hal (e ▸ hbl)
          rw [i2 b hbl t ht i hi]
          have hρ := busR_inj (m := m) hP h c b
          have same : ∀ x : Ix m B H P, (x.1 = .busU b ∨ x.1 = .busV b) →
              rot (busR (m := m) P h c a) s x = s x := by
            intro x hx
            refine rot_off s (off a x ?_ ?_) <;> rcases hx with e | e <;> rw [e] <;>
              simp [hne.symm]
          by_cases hr : ∃ r, busR (m := m) P h c b r = (t, h, c + (i : ZMod P.n))
          · obtain ⟨r, hr⟩ := hr
            rw [← hr, rot_img hρ, rot_img hρ]
            refine same _ ?_
            unfold busR
            split_ifs
            exacts [Or.inl rfl, Or.inr rfl]
          · rw [rot_off _ (not_exists.1 hr), rot_off _ (not_exists.1 hr)]
            exact same _ (by rcases ht with rfl | rfl <;> simp)
  obtain ⟨a1, a2⟩ := all (List.finRange B) (List.nodup_finRange B) s
  have e : busShift h c s =
      runList (fun b : Fin B => rot (busR (m := m) P h c b)) (List.finRange B) s := rfl
  refine ⟨fun x hx => ?_, fun b i hi => ?_, fun b i hi => ?_⟩
  · rw [e]
    refine a1 x fun b _ r er => ?_
    have hr := ZMod.val_lt r
    unfold busR at er
    split_ifs at er with q1
    · exact (hx b r.val q1).1 er.symm
    · exact (hx b (2 * P.w - 1 - r.val) (by omega)).2 er.symm
  · rw [e, a2 b (List.mem_finRange b) _ (Or.inr rfl) i hi, (one b s).2.2 i hi]
    split_ifs with hl
    · exact hlast b
    · exact hV b _ (by omega)
  · rw [e, a2 b (List.mem_finRange b) _ (Or.inl rfl) i hi, (one b s).2.1 i hi]
    split_ifs with h0
    · exact hV b 0 hw
    · rfl

/-! #### The walk over the entries of a segment -/

variable (cn : ℕ → ℕ) (Rk : ℕ → ℕ)

/-- The leaf of entry `b`: put the chain value on the bus of slot `b`. -/
def leafF (b : ℕ) (s : Ix m B H P → Bool) : Ix m B H P → Bool :=
  if hb : b < B then
    xorg (.busU ⟨b, hb⟩, h, c + ((0 : ℕ) : ZMod P.n)) (fun s => s (.acc, h, c + ((0 : ℕ) : ZMod P.n))) s
  else s

noncomputable def entryF (i b : ℕ) (s : Ix m B H P → Bool) : Ix m B H P → Bool :=
  leafF h c b (moveF (blk hM hP h c) .acc .rA (Rk i + b + 1) (Rk i + b) (min (kk P.a (Rk i + b)) P.a) s)

noncomputable def posF (i : ℕ) (s : Ix m B H P → Bool) : Ix m B H P → Bool :=
  runList (entryF hM hP h c Rk i) (List.range (cn i)).reverse (busShift h c s)

noncomputable def walkF (s : Ix m B H P → Bool) : Ix m B H P → Bool :=
  let s := xorg (.acc, h, c + (P.a : ZMod P.n)) (fun s => s (.rI, h, c + (P.a : ZMod P.n))) s
  let s := downList (blk hM hP h c) .acc .rA (Rk P.w) P.a s
  runList (posF hM hP h c cn Rk) (List.range P.w).reverse s

def walkD (B : ℕ) (P : Prm) : ℕ := 1 + P.a * 21 + (P.w * (B * 6) + (85 * (B * P.w) + 42 * P.a))

lemma sum_ranks (f : ℕ → ℕ) (w : ℕ) (h : ∀ i < w, Rk (i + 1) = Rk i + cn i) :
    ((List.range w).map fun i => ((List.range (cn i)).map fun b => f (Rk i + b)).sum).sum =
      ∑ j ∈ Finset.range (Rk w - Rk 0), f (Rk 0 + j) ∧ Rk 0 ≤ Rk w := by
  have l : ∀ (g : ℕ → ℕ) n, ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
    intro g n
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
        Finset.sum_range_succ]; simp
  simp only [l]
  induction w with
  | zero => simp
  | succ w ih =>
    obtain ⟨e, hle⟩ := ih fun i hi => h i (by omega)
    have hw := h w (by omega)
    refine ⟨?_, by omega⟩
    rw [Finset.sum_range_succ, e, show Rk (w + 1) - Rk 0 = (Rk w - Rk 0) + cn w by omega,
      Finset.sum_range_add (fun j => f (Rk 0 + j))]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    omega

include hM hP in
lemma walk_cl (hc : ∀ i < P.w, cn i ≤ B) (hR : ∀ i < P.w, Rk (i + 1) = Rk i + cn i) :
    Cl Φ (blk hM hP h c).W (walkD B P) (walkF hM hP h c cn Rk) := by
  have hw := hP.w0
  have han : P.a < P.w := hP.a_lt
  have hai : (Tp.acc : Tp m B) ≠ .rA := by simp
  have c1 : Cl Φ (blk hM hP h c).W 1 (xorg (.acc, h, c + (P.a : ZMod P.n))
      (fun s => s (.rI, h, c + (P.a : ZMod P.n)))) :=
    Reg.cnot hM.inj (blk hM hP h c) .rI .acc P.a P.a han han (by omega) (by omega)
      (Or.inl (by simp))
  have c2 := Reg.downCl (blk hM hP h c) .acc .rA P.a han hai hM.inj (Rk P.w) P.a le_rfl
  have entry : ∀ i b, Cl Φ (blk hM hP h c).W (kk P.a (Rk i + b) * 42 + 1)
      (entryF hM hP h c Rk i b) := by
    intro i b
    have a1 := Reg.moveCl (blk hM hP h c) .acc .rA P.a han hai hM.inj (Rk i + b + 1)
      (Rk i + b) (min (kk P.a (Rk i + b)) P.a) (Nat.min_le_right _ _)
    have a2 : Cl Φ (blk hM hP h c).W 1 (leafF (m := m) (B := B) (P := P) h c b) := by
      unfold leafF
      split_ifs with hb
      · exact Reg.cnot hM.inj (blk hM hP h c) .acc (.busU ⟨b, hb⟩) 0 0 hw hw (by omega)
          (by omega) (Or.inl (by simp))
      · exact Run.id hM.inj _ _
    refine (Cl.comp hM.inj a1 a2).mono subset_rfl ?_
    have := Nat.min_le_left (kk P.a (Rk i + b)) P.a
    omega
  have pos : ∀ i, Cl Φ (blk hM hP h c).W (B * 6 +
      ((List.range (cn i)).map fun b => kk P.a (Rk i + b) * 42 + 1).sum)
      (posF hM hP h c cn Rk i) := by
    intro i
    have a1 := busShift_cl (m := m) (B := B) hM hP h c
    have a2 := Cl.list hM.inj (entryF hM hP h c Rk i) (fun b => kk P.a (Rk i + b) * 42 + 1)
      (List.range (cn i)).reverse (W := (blk hM hP h c).W) fun b _ => entry i b
    rw [List.map_reverse, List.sum_reverse] at a2
    exact Cl.comp hM.inj a1 a2
  have c3 := Cl.list hM.inj (posF hM hP h c cn Rk) (fun i => B * 6 +
      ((List.range (cn i)).map fun b => kk P.a (Rk i + b) * 42 + 1).sum)
    (List.range P.w).reverse (W := (blk hM hP h c).W) fun i _ => pos i
  rw [List.map_reverse, List.sum_reverse, List.sum_map_add, List.map_const', List.sum_replicate,
    List.length_range, smul_eq_mul] at c3
  obtain ⟨e, hle⟩ := sum_ranks cn Rk (fun c => kk P.a c * 42 + 1) P.w hR
  rw [e] at c3
  have hcount : Rk P.w - Rk 0 ≤ B * P.w := by
    have : ∀ k ≤ P.w, Rk k - Rk 0 ≤ B * k ∧ Rk 0 ≤ Rk k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        obtain ⟨a, b⟩ := ih (by omega)
        have h1 := hR k (by omega)
        have h2 := hc k (by omega)
        rw [Nat.mul_add, Nat.mul_one]
        omega
    exact (this P.w le_rfl).1
  have hsum : ∑ j ∈ Finset.range (Rk P.w - Rk 0), (kk P.a (Rk 0 + j) * 42 + 1) ≤
      85 * (B * P.w) + 42 * P.a := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one]
    have := sum_kk_le P.a (Rk 0) (Rk P.w - Rk 0)
    omega
  have := Cl.comp hM.inj (Cl.comp hM.inj c1 c2) c3
  refine (this.mono subset_rfl ?_).congr (fun _ => rfl) (fun _ => rfl)
  unfold walkD
  omega

/-! #### Value of the walk -/

/-- The value delivered to entry `b` of position `i`. -/
def Ev (s : Ix m B H P → Bool) (i b : ℕ) : Bool :=
  decide (b < cn i) && (s (.rI, h, c + (P.a : ZMod P.n)) &&
    decide (∀ j < P.a, s (.rA, h, c + (j : ZMod P.n)) = (Rk i + b).testBit j))

/-- The tapes the walk writes. -/
def WalkT : Tp m B → Prop
  | .acc | .busU _ | .busV _ => True
  | _ => False

/-- The state during the walk: the chain at `cst`, the buses holding `bus`, and `s` elsewhere. -/
structure WalkSt (s : Ix m B H P → Bool) (cst : ℕ) (bus : Fin B → ℕ → Bool)
    (s' : Ix m B H P → Bool) : Prop where
  chain : ∀ i < P.a, s' (.acc, h, c + (i : ZMod P.n)) =
    (s (.rI, h, c + (P.a : ZMod P.n)) &&
      decide (∀ j, i ≤ j → j < P.a → s (.rA, h, c + (j : ZMod P.n)) = cst.testBit j))
  root : s' (.acc, h, c + (P.a : ZMod P.n)) = s (.rI, h, c + (P.a : ZMod P.n))
  busU : ∀ b : Fin B, ∀ i < P.w, s' (.busU b, h, c + (i : ZMod P.n)) = bus b i
  busV : ∀ b : Fin B, ∀ i < P.w, s' (.busV b, h, c + (i : ZMod P.n)) = false
  rest : ∀ t x, ¬ WalkT t → s' (t, h, x) = s (t, h, x)

include hP in
lemma entry_val (s : Ix m B H P → Bool) (i b : ℕ) (hb : b < B) (bus : Fin B → ℕ → Bool)
    (s' : Ix m B H P → Bool) (hs : WalkSt h c s (Rk i + b + 1) bus s') (hib : b < cn i)
    (h0 : bus ⟨b, hb⟩ 0 = false) :
    WalkSt h c s (Rk i + b)
      (fun b' j => if b'.val = b ∧ j = 0 then Ev h c cn Rk s i b else bus b' j)
      (entryF hM hP h c Rk i b s') := by
  have hw := hP.w0
  have han : P.a < P.w := hP.a_lt
  have hai : (Tp.acc : Tp m B) ≠ .rA := by simp
  set R := blk hM hP h c with hR
  -- the state is a chain over its own base
  let base : Ix m B H P → Bool := fun x =>
    if ∃ j, j < P.a ∧ x = R.f .acc j then false else s' x
  have baseoff : ∀ x : Ix m B H P, (∀ j < P.a, x ≠ R.f .acc j) → base x = s' x := by
    intro x hx
    simp only [base]
    rw [if_neg]
    rintro ⟨j, hj, e⟩
    exact hx j hj e
  have base_root : base (R.f .acc P.a) = s (.rI, h, c + (P.a : ZMod P.n)) := by
    rw [baseoff _ fun j hj => R.ne han (by omega) (Or.inr (by omega))]
    exact hs.root
  have base_inp : ∀ j < P.a, base (R.f .rA j) = s (.rA, h, c + (j : ZMod P.n)) := by
    intro j hj
    rw [baseoff _ fun k hk => R.ne (by omega) (by omega) (Or.inl hai.symm)]
    exact hs.rest _ _ (by simp [WalkT])
  have cv : ∀ cst i', chainVal R .acc .rA P.a base cst i' =
      (s (.rI, h, c + (P.a : ZMod P.n)) &&
        decide (∀ j, i' ≤ j → j < P.a → s (.rA, h, c + (j : ZMod P.n)) = cst.testBit j)) := by
    intro cst i'
    unfold chainVal
    rw [base_root]
    congr 1
    refine decide_eq_decide.2 (forall_congr' fun j => imp_congr_right fun _ =>
      imp_congr_right fun hj => ?_)
    rw [base_inp j hj]
  have es : s' = chn R .acc .rA P.a base (Rk i + b + 1) 0 := by
    funext x
    by_cases hx : ∃ j, j < P.a ∧ x = R.f .acc j
    · obtain ⟨j, hj, rfl⟩ := hx
      rw [chn_acc R .acc .rA P.a han _ _ _ _ hj, decide_eq_true (Nat.zero_le _), Bool.true_and,
        cv]
      exact hs.chain j hj
    · push Not at hx
      rw [chn_off _ _ _ _ _ _ _ hx, baseoff x hx]
  have hmove : moveF R .acc .rA (Rk i + b + 1) (Rk i + b) (min (kk P.a (Rk i + b)) P.a) s' =
      chn R .acc .rA P.a base (Rk i + b) 0 := by
    rw [es]
    refine moveF_chn R .acc .rA P.a han hai base _ _ _ (Nat.min_le_right _ _) fun j hj hja => ?_
    have : kk P.a (Rk i + b) ≤ j := by
      rcases Nat.le_total (kk P.a (Rk i + b)) P.a with h1 | h1
      · rwa [Nat.min_eq_left h1] at hj
      · rw [Nat.min_eq_right h1] at hj; omega
    exact (testBit_of_kk _ _ _ this hja).symm
  have eF : entryF hM hP h c Rk i b s' =
      xorg (R.f (.busU ⟨b, hb⟩) 0) (fun s => s (R.f .acc 0))
        (chn R .acc .rA P.a base (Rk i + b) 0) := by
    unfold entryF leafF
    rw [← hR, hmove, dif_pos hb]
    rfl
  have hacc0 : chn R .acc .rA P.a base (Rk i + b) 0 (R.f .acc 0) =
      (s (.rI, h, c + (P.a : ZMod P.n)) &&
        decide (∀ j < P.a, s (.rA, h, c + (j : ZMod P.n)) = (Rk i + b).testBit j)) := by
    by_cases h0a : 0 < P.a
    · rw [chn_acc R .acc .rA P.a han _ _ _ _ h0a, decide_eq_true le_rfl, Bool.true_and, cv]
      congr 1
      exact decide_eq_decide.2 ⟨fun h j hj => h j (Nat.zero_le _) hj, fun h j _ hj => h j hj⟩
    · have e0 : P.a = 0 := by omega
      have : R.f .acc 0 = R.f .acc P.a := by rw [e0]
      rw [this, chn_root R .acc .rA P.a han, base_root, decide_eq_true, Bool.and_true]
      intro j hj; omega
  have busz : chn R .acc .rA P.a base (Rk i + b) 0 (R.f (.busU ⟨b, hb⟩) 0) = false := by
    rw [chn_off _ _ _ _ _ _ _ fun j hj => R.ne hw (by omega) (Or.inl (by simp)),
      baseoff _ fun j hj => R.ne hw (by omega) (Or.inl (by simp))]
    exact (hs.busU _ 0 hw).trans h0
  have other : ∀ x, x ≠ R.f (.busU ⟨b, hb⟩) 0 → entryF hM hP h c Rk i b s' x =
      chn R .acc .rA P.a base (Rk i + b) 0 x := fun x hx => by
    rw [eF, xorg_apply, if_neg hx]
  have keepbase : ∀ x : Ix m B H P, (∀ j < P.a, x ≠ R.f .acc j) → x ≠ R.f (.busU ⟨b, hb⟩) 0 →
      entryF hM hP h c Rk i b s' x = s' x := fun x h1 h2 => by
    rw [other x h2, chn_off _ _ _ _ _ _ _ h1, baseoff x h1]
  refine ⟨fun j hj => ?_, ?_, fun b' j hj => ?_, fun b' j hj => ?_, fun t x ht => ?_⟩
  · refine (other (R.f .acc j) (R.ne (by omega) hw (Or.inl (by simp)))).trans ?_
    rw [chn_acc R .acc .rA P.a han _ _ _ _ hj, decide_eq_true (Nat.zero_le _), Bool.true_and, cv]
  · refine (keepbase (R.f .acc P.a) (fun j hj => R.ne han (by omega) (Or.inr (by omega)))
      (R.ne han hw (Or.inl (by simp)))).trans hs.root
  · show entryF hM hP h c Rk i b s' (R.f (.busU b') j) = _
    by_cases e : b'.val = b ∧ j = 0
    · obtain ⟨e1, e2⟩ := e
      have eb : b' = ⟨b, hb⟩ := Fin.ext e1
      rw [if_pos ⟨e1, e2⟩, eb, e2, eF, xorg_apply, if_pos rfl, busz, hacc0, Bool.false_xor]
      unfold Ev
      rw [decide_eq_true hib, Bool.true_and]
    · rw [if_neg e, keepbase _ (fun k hk => R.ne hj (by omega) (Or.inl (by simp))) ?_]
      · exact hs.busU b' j hj
      · intro eq
        obtain ⟨a1, a2⟩ := R.inj _ _ _ _ hj hw eq
        exact e ⟨congrArg Fin.val (Tp.busU.inj a1), a2⟩
  · show entryF hM hP h c Rk i b s' (R.f (.busV b') j) = _
    rw [keepbase _ (fun k hk => R.ne hj (by omega) (Or.inl (by simp)))
      (R.ne hj hw (Or.inl (by simp)))]
    exact hs.busV b' j hj
  · rw [keepbase _ (fun k hk e => ?_) (fun e => ?_)]
    · exact hs.rest t x ht
    · exact ht ((Prod.mk.inj e).1 ▸ trivial)
    · exact ht ((Prod.mk.inj e).1 ▸ trivial)

include hP in
lemma entries_val (s : Ix m B H P → Bool) (i : ℕ) (hc : cn i ≤ B) :
    ∀ k ≤ cn i, ∀ (bus : Fin B → ℕ → Bool) (s' : Ix m B H P → Bool),
      WalkSt h c s (Rk i + k) bus s' → (∀ b : Fin B, b.val < k → bus b 0 = false) →
      WalkSt h c s (Rk i)
        (fun b j => if b.val < k ∧ j = 0 then Ev h c cn Rk s i b.val else bus b j)
        (runList (entryF hM hP h c Rk i) (List.range k).reverse s') := by
  intro k
  induction k with
  | zero =>
    intro _ bus s' hs _
    have e : (fun (b : Fin B) j => if b.val < 0 ∧ j = 0 then Ev h c cn Rk s i b.val
        else bus b j) = bus := by
      funext b j
      rw [if_neg (by omega)]
    rw [e]
    exact hs
  | succ k ih =>
    intro hk bus s' hs hz
    have hkB : k < B := by omega
    have e : runList (entryF hM hP h c Rk i) (List.range (k + 1)).reverse s' =
        runList (entryF hM hP h c Rk i) (List.range k).reverse
          (entryF hM hP h c Rk i k s') := by
      rw [List.range_succ, List.reverse_append]
      rfl
    rw [e]
    have h1 := entry_val hM hP h c cn Rk s i k hkB bus s' hs (by omega) (hz ⟨k, hkB⟩ (by simp))
    have h2 := ih (by omega) _ _ h1 fun b hb => by
      rw [if_neg (by omega)]
      exact hz b (by omega)
    have e2 : (fun (b : Fin B) j => if b.val < k ∧ j = 0 then Ev h c cn Rk s i b.val
        else if b.val = k ∧ j = 0 then Ev h c cn Rk s i k else bus b j) =
        fun b j => if b.val < k + 1 ∧ j = 0 then Ev h c cn Rk s i b.val else bus b j := by
      funext b j
      by_cases hj : j = 0
      · by_cases h1 : b.val < k
        · rw [if_pos ⟨h1, hj⟩, if_pos ⟨by omega, hj⟩]
        · by_cases h2 : b.val = k
          · rw [if_neg (fun h => h1 h.1), if_pos ⟨h2, hj⟩, if_pos ⟨by omega, hj⟩, h2]
          · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h2 h.1), if_neg (by omega)]
      · rw [if_neg (fun h => hj h.2), if_neg (fun h => hj h.2), if_neg (fun h => hj h.2)]
    rw [← e2]
    exact h2

/-- The bus contents before position `i - 1` is processed: position `p` holds the value of
position `i + p`. -/
def busAt (P : Prm) (h : H) (c : ZMod P.n) (cn Rk : ℕ → ℕ) (s : Ix m B H P → Bool) (i : ℕ)
    (b : Fin B) (p : ℕ) : Bool :=
  decide (i + p < P.w) && Ev h c cn Rk s (i + p) b.val

include hP in
lemma positions_val (s : Ix m B H P → Bool) (hc : ∀ i < P.w, cn i ≤ B)
    (hR : ∀ i < P.w, Rk (i + 1) = Rk i + cn i) :
    ∀ k ≤ P.w, ∀ s' : Ix m B H P → Bool,
      WalkSt h c s (Rk k) (busAt P h c cn Rk s k) s' →
      WalkSt h c s (Rk 0) (busAt P h c cn Rk s 0)
        (runList (posF hM hP h c cn Rk) (List.range k).reverse s') := by
  have hw := hP.w0
  intro k
  induction k with
  | zero => intro _ s' hs; exact hs
  | succ k ih =>
    intro hk s' hs
    have e : runList (posF hM hP h c cn Rk) (List.range (k + 1)).reverse s' =
        runList (posF hM hP h c cn Rk) (List.range k).reverse (posF hM hP h c cn Rk k s') := by
      rw [List.range_succ, List.reverse_append]
      rfl
    rw [e]
    refine ih (by omega) _ ?_
    have hkw : k < P.w := by omega
    have hlast : ∀ b : Fin B, s' (.busU b, h, c + ((P.w - 1 : ℕ) : ZMod P.n)) = false := by
      intro b
      rw [hs.busU b _ (by omega)]
      unfold busAt
      rw [decide_eq_false (by omega), Bool.false_and]
    obtain ⟨a1, a2, a3⟩ := busShift_val hP h c s' hs.busV hlast
    have keep : ∀ t x, (∀ b : Fin B, t ≠ .busU b) → (∀ b : Fin B, t ≠ .busV b) →
        busShift h c s' (t, h, x) = s' (t, h, x) := by
      intro t x h1 h2
      exact a1 _ fun b i _ => ⟨fun e => h1 b (Prod.mk.inj e).1, fun e => h2 b (Prod.mk.inj e).1⟩
    have shifted : WalkSt h c s (Rk k + cn k)
        (fun b p => if p = 0 then false else busAt P h c cn Rk s (k + 1) b (p - 1))
        (busShift h c s') := by
      refine ⟨fun j hj => ?_, ?_, fun b j hj => ?_, fun b j hj => a2 b j hj, fun t x ht => ?_⟩
      · rw [keep _ _ (by simp) (by simp), hs.chain j hj, hR k hkw]
      · rw [keep _ _ (by simp) (by simp)]; exact hs.root
      · rw [a3 b j hj]
        split_ifs with h0
        · rfl
        · exact hs.busU b _ (by omega)
      · rw [keep]
        · exact hs.rest t x ht
        · rintro b rfl; exact ht trivial
        · rintro b rfl; exact ht trivial
    have h1 := entries_val hM hP h c cn Rk s k (hc k hkw) (cn k) le_rfl _ _ shifted
      (fun b _ => by simp)
    have e2 : (fun (b : Fin B) j => if b.val < cn k ∧ j = 0 then Ev h c cn Rk s k b.val
        else if j = 0 then false else busAt P h c cn Rk s (k + 1) b (j - 1)) =
        busAt P h c cn Rk s k := by
      funext b j
      by_cases hj : j = 0
      · subst hj
        show _ = (decide (k + 0 < P.w) && Ev h c cn Rk s (k + 0) b.val)
        rw [Nat.add_zero k, decide_eq_true hkw, Bool.true_and]
        by_cases hb : b.val < cn k
        · rw [if_pos ⟨hb, rfl⟩]
        · rw [if_neg (fun h => hb h.1), if_pos rfl]
          unfold Ev
          rw [decide_eq_false hb, Bool.false_and]
      · rw [if_neg (fun h => hj h.2), if_neg hj]
        unfold busAt
        rw [show k + 1 + (j - 1) = k + j by omega]
    rw [e2] at h1
    exact h1

include hP in
lemma walk_val (s : Ix m B H P → Bool) (hc : ∀ i < P.w, cn i ≤ B)
    (hR : ∀ i < P.w, Rk (i + 1) = Rk i + cn i)
    (hacc : ∀ i < P.w, s (.acc, h, c + (i : ZMod P.n)) = false)
    (hU : ∀ b : Fin B, ∀ i < P.w, s (.busU b, h, c + (i : ZMod P.n)) = false)
    (hV : ∀ b : Fin B, ∀ i < P.w, s (.busV b, h, c + (i : ZMod P.n)) = false) :
    ∀ b : Fin B, ∀ i < P.w, walkF hM hP h c cn Rk s (.busU b, h, c + (i : ZMod P.n)) =
      Ev h c cn Rk s i b.val := by
  have hw := hP.w0
  have han : P.a < P.w := hP.a_lt
  have hai : (Tp.acc : Tp m B) ≠ .rA := by simp
  set R := blk hM hP h c with hRd
  set s1 := xorg (.acc, h, c + (P.a : ZMod P.n)) (fun s => s (.rI, h, c + (P.a : ZMod P.n))) s
    with hs1
  have s1o : ∀ x : Ix m B H P, x ≠ R.f .acc P.a → s1 x = s x := fun x hx => by
    rw [hs1, xorg_apply, if_neg]
    exact hx
  have s1root : s1 (R.f .acc P.a) = s (.rI, h, c + (P.a : ZMod P.n)) := by
    show s1 (.acc, h, c + (P.a : ZMod P.n)) = _
    rw [hs1, xorg_apply, if_pos rfl, hacc _ han, Bool.false_xor]
  have s1z : ∀ i < P.a, s1 (R.f .acc i) = false := fun i hi => by
    rw [s1o _ (R.ne (by omega) han (Or.inr (by omega)))]
    exact hacc i (by omega)
  have s2 : downList R .acc .rA (Rk P.w) P.a s1 = chn R .acc .rA P.a s1 (Rk P.w) 0 :=
    init_chn R .acc .rA P.a han hai s1 _ s1z
  have cv : ∀ cst i', chainVal R .acc .rA P.a s1 cst i' =
      (s (.rI, h, c + (P.a : ZMod P.n)) &&
        decide (∀ j, i' ≤ j → j < P.a → s (.rA, h, c + (j : ZMod P.n)) = cst.testBit j)) := by
    intro cst i'
    unfold chainVal
    rw [s1root]
    congr 1
  have notacc : ∀ t : Tp m B, t ≠ .acc → ∀ x : ZMod P.n,
      chn R .acc .rA P.a s1 (Rk P.w) 0 (t, h, x) = s (t, h, x) := by
    intro t ht x
    rw [chn_off _ _ _ _ _ _ _ fun j _ e => ht (Prod.mk.inj e).1,
      s1o _ fun e => ht (Prod.mk.inj e).1]
  have start : WalkSt h c s (Rk P.w) (busAt P h c cn Rk s P.w)
      (downList R .acc .rA (Rk P.w) P.a s1) := by
    rw [s2]
    refine ⟨fun i hi => ?_, ?_, fun b i hi => ?_, fun b i hi => ?_, fun t x ht => ?_⟩
    · show chn R .acc .rA P.a s1 (Rk P.w) 0 (R.f .acc i) = _
      rw [chn_acc R .acc .rA P.a han _ _ _ _ hi, decide_eq_true (Nat.zero_le _), Bool.true_and,
        cv]
    · show chn R .acc .rA P.a s1 (Rk P.w) 0 (R.f .acc P.a) = _
      rw [chn_root R .acc .rA P.a han, s1root]
    · rw [notacc _ (by simp), hU b i hi]
      unfold busAt
      rw [decide_eq_false (by omega), Bool.false_and]
    · rw [notacc _ (by simp), hV b i hi]
    · exact notacc t (fun e => ht (e ▸ trivial)) x
  have fin := positions_val hM hP h c cn Rk s hc hR P.w le_rfl _ start
  intro b i hi
  have e : walkF hM hP h c cn Rk s = runList (posF hM hP h c cn Rk) (List.range P.w).reverse
      (downList R .acc .rA (Rk P.w) P.a s1) := rfl
  rw [e, fin.busU b i hi]
  unfold busAt
  rw [Nat.zero_add, decide_eq_true hi, Bool.true_and]

end OptLocalHamSim.Dev.Ctl
end

section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace OptLocalHamSim.Dev.Ctl

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T5 OptLocalHamSim.Dev.T16

variable {D q K : ℕ} {L : Fin D → ℕ} {m B : ℕ} {H : Type} [Fintype H] [DecidableEq H]
variable {P : Prm} [NeZero P.n] {Φ : Ix m B H P → Wire L q K}
variable (hM : Mach Φ) (hP : P.Good m)

/-- The base position of segment `g`. -/
def sb (P : Prm) (g : ℕ) : ZMod P.n := ((g * P.w : ℕ) : ZMod P.n)

lemma sb_add (g i : ℕ) : sb P g + (i : ZMod P.n) = ((g * P.w + i : ℕ) : ZMod P.n) := by
  unfold sb
  push_cast
  ring

include hP in
lemma seg_lt {g i : ℕ} (hg : g < P.G) (hi : i < P.w) : g * P.w + i < P.n := by
  have h1 : (g + 1) * P.w ≤ P.Nr * P.w := Nat.mul_le_mul_right _ (lt_of_lt_of_le hg hP.G_le)
  rw [Nat.add_mul, one_mul] at h1
  show _ < P.Nr * P.w
  omega

include hP in
lemma seg_inj {g g' i i' : ℕ} (hg : g < P.G) (hg' : g' < P.G) (hi : i < P.w) (hi' : i' < P.w)
    (h : sb P g + (i : ZMod P.n) = sb P g' + (i' : ZMod P.n)) : g = g' ∧ i = i' := by
  rw [sb_add, sb_add] at h
  have e := cast_inj_lt (seg_lt hP hg hi) (seg_lt hP hg' hi') h
  have hw := hP.w0
  have h1 := congrArg (· % P.w) e
  have h2 := congrArg (· / P.w) e
  simp only [Nat.add_comm (_ * P.w), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt hi'] at h1
  simp only [Nat.add_comm (_ * P.w), Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hi,
    Nat.div_eq_of_lt hi', Nat.zero_add] at h2
  exact ⟨h2, h1⟩

/-- The segments. -/
def segs (P : Prm) (H : Type) [Fintype H] : Finset (H × ℕ) := Finset.univ ×ˢ Finset.range P.G

lemma mem_segs {a : H × ℕ} : a ∈ segs P H ↔ a.2 < P.G := by
  simp [segs, Finset.mem_product]

include hM hP in
lemma blk_disjoint : ∀ a ∈ segs P H, ∀ b ∈ segs P H, a ≠ b →
    Disjoint (blk hM hP a.1 (sb P a.2)).W (blk hM hP b.1 (sb P b.2)).W := by
  intro a ha b hb hab
  refine Set.disjoint_left.2 ?_
  rintro x ⟨t, i, hi, rfl⟩ ⟨t', j, hj, e⟩
  obtain ⟨_, e2⟩ := Prod.mk.inj e
  obtain ⟨e2, e3⟩ := Prod.mk.inj e2
  obtain ⟨g1, _⟩ := seg_inj hP (mem_segs.1 ha) (mem_segs.1 hb) hi hj e3
  exact hab (Prod.ext e2 g1)

/-- The register names of the flags. -/
def isF : Ix m B H P → Prop := fun x => ∃ b, x.1 = Tp.F b

lemma ind_step (h : H) (c : ZMod P.n) (cst i : ℕ) :
    Ind (isF (m := m) (B := B) (H := H) (P := P)) (stepF (blk hM hP h c) .acc .rA cst i) := by
  refine Ind.xorg _ _ (fun ⟨b, e⟩ => by simp [blk_f] at e) fun s s' hs => ?_
  rw [hs _ (fun ⟨b, e⟩ => by simp [blk_f] at e), hs _ (fun ⟨b, e⟩ => by simp [blk_f] at e)]

lemma ind_walk (h : H) (c : ZMod P.n) (cn Rk : ℕ → ℕ) :
    Ind (isF (m := m) (B := B) (H := H) (P := P)) (walkF hM hP h c cn Rk) := by
  have nf : ∀ (t : Tp m B) (x : ZMod P.n), (∀ b, t ≠ .F b) → ¬ isF (H := H) (t, h, x) :=
    fun t x ht ⟨b, e⟩ => ht b e
  have step : ∀ cst i, Ind (isF (m := m) (B := B) (H := H) (P := P))
      (stepF (blk hM hP h c) .acc .rA cst i) := fun cst i => ind_step hM hP h c cst i
  have entry : ∀ i b, Ind (isF (m := m) (B := B) (H := H) (P := P))
      (entryF hM hP h c Rk i b) := by
    intro i b
    have a1 : Ind (isF (m := m) (B := B) (H := H) (P := P))
        (moveF (blk hM hP h c) .acc .rA (Rk i + b + 1) (Rk i + b)
          (min (kk P.a (Rk i + b)) P.a)) :=
      Ind.comp (Ind.runList _ _ fun j _ => step _ j) (Ind.runList _ _ fun j _ => step _ j)
    have a2 : Ind (isF (m := m) (B := B) (H := H) (P := P)) (leafF h c b) := by
      intro s s' hs
      unfold leafF
      split_ifs with hb
      · refine Ind.xorg _ _ (nf _ _ (by simp)) (fun s s' hs => ?_) s s' hs
        exact hs _ (nf _ _ (by simp))
      · exact ⟨hs, fun _ _ => rfl⟩
    exact Ind.comp a1 a2
  have shift : Ind (isF (m := m) (B := B) (H := H) (P := P)) (busShift h c) := by
    refine Ind.runList _ _ fun b _ => ?_
    haveI : NeZero (2 * P.w) := ⟨by have := hP.w0; omega⟩
    refine Ind.rot (busR_inj hP h c b) fun r ⟨b', e⟩ => ?_
    unfold busR at e
    split_ifs at e <;> simp at e
  have pos : ∀ i, Ind (isF (m := m) (B := B) (H := H) (P := P)) (posF hM hP h c cn Rk i) :=
    fun i => Ind.comp shift (Ind.runList _ _ fun b _ => entry i b)
  have a0 : Ind (isF (m := m) (B := B) (H := H) (P := P))
      (xorg (.acc, h, c + (P.a : ZMod P.n)) (fun s => s (.rI, h, c + (P.a : ZMod P.n)))) :=
    Ind.xorg _ _ (nf _ _ (by simp)) fun s s' hs => hs _ (nf _ _ (by simp))
  have a1 : Ind (isF (m := m) (B := B) (H := H) (P := P))
      (downList (blk hM hP h c) .acc .rA (Rk P.w) P.a) := Ind.runList _ _ fun j _ => step _ j
  exact Ind.comp (Ind.comp a0 a1) (Ind.runList _ _ fun i _ => pos i)

/-- Copy the buses into the flags. -/
noncomputable def cpF (h : H) (c : ZMod P.n) : (Ix m B H P → Bool) → (Ix m B H P → Bool) :=
  runList (fun b : Fin B => eachXor (blk hM hP h c) (Finset.range P.w) (.F b)
    fun _ col => col (.busU b)) (List.finRange B)

include hM hP in
lemma cpF_cl (h : H) (c : ZMod P.n) :
    Cl Φ (blk hM hP h c).W (B * 1) (cpF (m := m) (B := B) hM hP h c) := by
  have := Cl.list' hM.inj (fun b : Fin B => eachXor (blk hM hP h c) (Finset.range P.w) (.F b)
    fun _ col => col (.busU b)) 1 (List.finRange B) (W := (blk hM hP h c).W) fun b _ => by
      refine Reg.eachCl hM.inj (blk hM hP h c) (Finset.range P.w)
        (fun i hi => Finset.mem_range.1 hi) _ 1 fun i hi => ?_
      have hiw := Finset.mem_range.1 hi
      exact Cl.cnot hM.inj _ _ ((blk hM hP h c).ne hiw hiw (Or.inl (by simp)))
        ((blk hM hP h c).adj _ _ _ _ hiw hiw (by omega) (by omega)) ⟨.busU b, rfl⟩ ⟨.F b, rfl⟩
  rwa [List.length_finRange] at this

lemma cpF_val (h : H) (c : ZMod P.n) (s : Ix m B H P → Bool) :
    (∀ b : Fin B, ∀ i < P.w, cpF hM hP h c s (.F b, h, c + (i : ZMod P.n)) =
      xor (s (.F b, h, c + (i : ZMod P.n))) (s (.busU b, h, c + (i : ZMod P.n)))) ∧
    (∀ x, (∀ b : Fin B, ∀ i < P.w, x ≠ (.F b, h, c + (i : ZMod P.n))) →
      cpF hM hP h c s x = s x) := by
  have hS : ∀ i ∈ Finset.range P.w, i < P.w := fun i hi => Finset.mem_range.1 hi
  have wn := w_le_n hP
  have key : ∀ l : List (Fin B), l.Nodup → ∀ s : Ix m B H P → Bool,
      (∀ b ∈ l, ∀ i < P.w, runList (fun b : Fin B => eachXor (blk hM hP h c)
          (Finset.range P.w) (.F b) fun _ col => col (.busU b)) l s
            (.F b, h, c + (i : ZMod P.n)) =
        xor (s (.F b, h, c + (i : ZMod P.n))) (s (.busU b, h, c + (i : ZMod P.n)))) ∧
      (∀ x, (∀ b ∈ l, ∀ i < P.w, x ≠ (.F b, h, c + (i : ZMod P.n))) →
        runList (fun b : Fin B => eachXor (blk hM hP h c)
          (Finset.range P.w) (.F b) fun _ col => col (.busU b)) l s x = s x) := by
    intro l
    induction l with
    | nil => intro _ s; exact ⟨fun b hb => absurd hb (by simp), fun _ _ => rfl⟩
    | cons a l ih =>
      intro hnd s
      have hal := (List.nodup_cons.1 hnd).1
      have v := eachXor_val (m := m) (B := B) (H := H) (P := P) (blk hM hP h c)
        (Finset.range P.w) hS (.F a) (fun _ col => col (.busU a)) s
      obtain ⟨i1, i2⟩ := ih (List.nodup_cons.1 hnd).2
        (eachXor (blk hM hP h c) (Finset.range P.w) (.F a) (fun _ col => col (.busU a)) s)
      have off : ∀ x : Ix m B H P, x.1 ≠ .F a →
          eachXor (blk hM hP h c) (Finset.range P.w) (.F a) (fun _ col => col (.busU a)) s x
            = s x := fun x hx =>
        v.2 x fun i _ e => hx (congrArg Prod.fst e)
      refine ⟨fun b hb i hi => ?_, fun x hx => ?_⟩
      · simp only [runList]
        rcases List.mem_cons.1 hb with rfl | hbl
        · rw [i2 _ fun b' hb' j _ e => hal (by rw [Tp.F.inj (Prod.mk.inj e).1]; exact hb')]
          have := v.1 (.F b) i hi
          rw [if_pos ⟨Finset.mem_range.2 hi, rfl⟩] at this
          exact this
        · have hne : b ≠ a := fun e => hal (e ▸ hbl)
          rw [i1 b hbl i hi, off _ (fun e => hne (Tp.F.inj e)), off _ (by simp)]
      · simp only [runList]
        rw [i2 x fun b hb => hx b (List.mem_cons_of_mem _ hb)]
        exact v.2 x fun i hi => hx a List.mem_cons_self i (hS i hi)
  obtain ⟨k1, k2⟩ := key (List.finRange B) (List.nodup_finRange B) s
  exact ⟨fun b => k1 b (List.mem_finRange b), fun x hx => k2 x fun b _ => hx b⟩

variable (cn Rk : H → ℕ → ℕ → ℕ)

/-- The data of the segments. -/
structure SegData (cn Rk : H → ℕ → ℕ → ℕ) : Prop where
  le : ∀ h, ∀ g < P.G, ∀ i < P.w, cn h g i ≤ B
  step : ∀ h, ∀ g < P.G, ∀ i < P.w, Rk h g (i + 1) = Rk h g i + cn h g i

lemma walkD_eq : walkD B P = 1 + P.a * 21 + (P.w * (B * 6) + (85 * (B * P.w) + 42 * P.a)) := rfl

def segDe (B : ℕ) (P : Prm) : ℕ := walkD B P + B + walkD B P

include hM hP in
lemma seg_exists (hS : SegData (B := B) (P := P) cn Rk) (a : H × ℕ) (ha : a ∈ segs P H) :
    ∃ F : (Ix m B H P → Bool) → (Ix m B H P → Bool),
      Cl Φ (blk hM hP a.1 (sb P a.2)).W (segDe B P) F ∧
      ∀ s : Ix m B H P → Bool,
        (∀ i < P.w, s (.acc, a.1, sb P a.2 + (i : ZMod P.n)) = false) →
        (∀ b : Fin B, ∀ i < P.w, s (.busU b, a.1, sb P a.2 + (i : ZMod P.n)) = false) →
        (∀ b : Fin B, ∀ i < P.w, s (.busV b, a.1, sb P a.2 + (i : ZMod P.n)) = false) →
        (∀ b : Fin B, ∀ i < P.w, F s (.F b, a.1, sb P a.2 + (i : ZMod P.n)) =
          xor (s (.F b, a.1, sb P a.2 + (i : ZMod P.n)))
            (Ev a.1 (sb P a.2) (cn a.1 a.2) (Rk a.1 a.2) s i b.val)) ∧
        (∀ x, (∀ b : Fin B, ∀ i < P.w, x ≠ (.F b, a.1, sb P a.2 + (i : ZMod P.n))) →
          F s x = s x) := by
  obtain ⟨h, g⟩ := a
  have hg := mem_segs.1 ha
  dsimp only at hg ⊢
  set c := sb P g
  have W := walk_cl hM hP h c (cn h g) (Rk h g) (hS.le h g hg) (hS.step h g hg)
  obtain ⟨V, hV, hVW, _⟩ := Cl.exists_inv hM.inj W
  refine ⟨V ∘ cpF hM hP h c ∘ walkF hM hP h c (cn h g) (Rk h g), ?_, ?_⟩
  · have := Cl.comp hM.inj (Cl.comp hM.inj W (cpF_cl hM hP h c)) hV
    exact (this.mono subset_rfl (by unfold segDe; omega)).congr (fun _ => rfl) (fun _ => rfl)
  · intro s hacc hU hW'
    obtain ⟨k1, k2⟩ := cpF_val hM hP h c (walkF hM hP h c (cn h g) (Rk h g) s)
    let s' : Ix m B H P → Bool :=
      cpF hM hP h c (walkF hM hP h c (cn h g) (Rk h g) s)
    -- the state with the flags updated directly
    classical
    let t : Ix m B H P → Bool := fun x => if isF x then
      xor (s x) (xor (s' x) (walkF hM hP h c (cn h g) (Rk h g) s x)) else s x
    have ind := ind_walk (m := m) (B := B) hM hP h c (cn h g) (Rk h g)
    have wF : ∀ x, isF x → walkF hM hP h c (cn h g) (Rk h g) s x = s x := fun x hx =>
      (ind s s fun _ _ => rfl).2 x hx
    have agree : ∀ x, ¬ isF x → s x = t x := fun x hx => by simp only [t, if_neg hx]
    have ht := ind s t agree
    have et : walkF hM hP h c (cn h g) (Rk h g) t = s' := by
      funext x
      by_cases hx : isF x
      · rw [ht.2 x hx]
        simp only [t, if_pos hx, wF x hx]
        cases s x <;> cases s' x <;> rfl
      · rw [← ht.1 x hx]
        symm
        exact k2 x fun b i _ e => hx ⟨b, by rw [e]⟩
    have eF : (V ∘ cpF hM hP h c ∘ walkF hM hP h c (cn h g) (Rk h g)) s = t := by
      show V s' = t
      rw [← et]
      exact hVW t
    rw [eF]
    have val := walk_val hM hP h c (cn h g) (Rk h g) s (hS.le h g hg) (hS.step h g hg)
      hacc hU hW'
    refine ⟨fun b i hi => ?_, fun x hx => ?_⟩
    · have hf : isF (m := m) (B := B) (H := H) (P := P) (.F b, h, c + (i : ZMod P.n)) :=
        ⟨b, rfl⟩
      simp only [t, if_pos hf]
      rw [wF _ hf, show s' _ = _ from k1 b i hi, wF _ hf, val b i hi]
      cases s (.F b, h, c + (i : ZMod P.n)) <;>
        cases Ev h c (cn h g) (Rk h g) s i b.val <;> rfl
    · by_cases hf : isF x
      · simp only [t, if_pos hf]
        rw [show s' x = _ from k2 x hx, Bool.xor_self, Bool.xor_false]
      · exact (agree x hf).symm

/-! ### The decoder of all segments and of the control bits -/

/-- XOR the control records into the control flags, everywhere. -/
def fcF (s : Ix m B H P → Bool) : Ix m B H P → Bool :=
  fun x => match x.1 with
    | .fc κ => xor (s x) (s (.rC κ, x.2))
    | _ => s x

include hM in
lemma fcF_cl : Cl Φ Set.univ 1 (fcF (m := m) (B := B) (H := H) (P := P)) := by
  classical
  let T : Finset (Ix m B H P) := Finset.univ.filter fun x => ∃ κ, x.1 = Tp.fc κ
  let src : Ix m B H P → Ix m B H P := fun x => match x.1 with
    | .fc κ => (.rC κ, x.2)
    | _ => x
  have memT : ∀ x, x ∈ T ↔ ∃ κ, x.1 = Tp.fc κ := fun x => by simp [T]
  refine (gcopyCl hM.inj T src ?_ ?_ ?_).congr (fun s => ?_) (fun _ => rfl)
  · intro x hx y hy e
    obtain ⟨κ, h1⟩ := (memT x).1 hx
    obtain ⟨κ', h2⟩ := (memT y).1 hy
    obtain ⟨t, p⟩ := x
    obtain ⟨t', p'⟩ := y
    dsimp only at h1 h2
    subst h1 h2
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    cases Tp.rC.inj e1
    cases e2
    rfl
  · intro x hx h
    obtain ⟨κ, h1⟩ := (memT x).1 hx
    obtain ⟨κ', h2⟩ := (memT _).1 h
    obtain ⟨t, p⟩ := x
    dsimp only at h1
    subst h1
    simp [src] at h2
  · intro x hx
    obtain ⟨κ, h1⟩ := (memT x).1 hx
    obtain ⟨t, h, r⟩ := x
    dsimp only at h1
    subst h1
    exact hM.near _ _ _ _ _ (Or.inl rfl)
  · funext x
    unfold gcopy fcF
    by_cases hx : x ∈ T
    · obtain ⟨κ, h1⟩ := (memT x).1 hx
      rw [if_pos hx]
      obtain ⟨t, p⟩ := x
      dsimp only at h1
      subst h1
      rfl
    · rw [if_neg hx]
      rw [memT] at hx
      obtain ⟨t, p⟩ := x
      cases t <;> first | rfl | exact absurd ⟨_, rfl⟩ hx

/-- Tapes read by the decoder are clean. -/
def DecClean (s : Ix m B H P → Bool) : Prop :=
  ∀ h x, s (.acc, h, x) = false ∧ (∀ b, s (.busU b, h, x) = false) ∧
    ∀ b, s (.busV b, h, x) = false

/-- What the decoder does to a state with clean work tapes. -/
structure Decodes (cn Rk : H → ℕ → ℕ → ℕ) (F : (Ix m B H P → Bool) → (Ix m B H P → Bool)) :
    Prop where
  flag : ∀ s, DecClean s → ∀ b : Fin B, ∀ h, ∀ g < P.G, ∀ i < P.w,
    F s (.F b, h, sb P g + (i : ZMod P.n)) = xor (s (.F b, h, sb P g + (i : ZMod P.n)))
      (Ev h (sb P g) (cn h g) (Rk h g) s i b.val)
  flagOff : ∀ s, DecClean s → ∀ b : Fin B, ∀ h x,
    (∀ g < P.G, ∀ i < P.w, x ≠ sb P g + (i : ZMod P.n)) → F s (.F b, h, x) = s (.F b, h, x)
  ctl : ∀ s, DecClean s → ∀ κ h x, F s (.fc κ, h, x) =
    xor (s (.fc κ, h, x)) (s (.rC κ, h, x))
  rest : ∀ s, DecClean s → ∀ t h x, (∀ b, t ≠ .F b) → (∀ κ, t ≠ .fc κ) →
    F s (t, h, x) = s (t, h, x)

include hM hP in
lemma dec_exists (hS : SegData (B := B) (P := P) cn Rk) :
    ∃ F : (Ix m B H P → Bool) → (Ix m B H P → Bool),
      Cl Φ Set.univ (segDe B P + 1) F ∧ Decodes cn Rk F := by
  classical
  choose Fs hFs hval using fun a : {a : H × ℕ // a ∈ segs P H} =>
    seg_exists (m := m) (B := B) hM hP cn Rk hS a.1 a.2
  let F' : H × ℕ → (Ix m B H P → Bool) → (Ix m B H P → Bool) :=
    fun a => if ha : a ∈ segs P H then Fs ⟨a, ha⟩ else _root_.id
  have eF' : ∀ a (ha : a ∈ segs P H), F' a = Fs ⟨a, ha⟩ := fun a ha => dif_pos ha
  let W : H × ℕ → Set (Ix m B H P) := fun a => (blk hM hP a.1 (sb P a.2)).W
  have hdis : ∀ a ∈ segs P H, ∀ b ∈ segs P H, a ≠ b → Disjoint (W a) (W b) :=
    blk_disjoint hM hP
  have par := (Cl.par hM.inj (segs P H) W F' (segDe B P) hdis
    fun a ha => by rw [eF' a ha]; exact hFs ⟨a, ha⟩).mono (Set.subset_univ _) le_rfl
  refine ⟨fcF ∘ parF (segs P H) W F', Cl.comp hM.inj par (fcF_cl hM), ?_⟩
  -- values of the parallel part
  have main : ∀ s : Ix m B H P → Bool, DecClean s →
      (∀ b : Fin B, ∀ h, ∀ g < P.G, ∀ i < P.w,
        parF (segs P H) W F' s (.F b, h, sb P g + (i : ZMod P.n)) =
          xor (s (.F b, h, sb P g + (i : ZMod P.n)))
            (Ev h (sb P g) (cn h g) (Rk h g) s i b.val)) ∧
      (∀ x : Ix m B H P, (∀ b : Fin B, ∀ g < P.G, ∀ i < P.w,
        x ≠ (.F b, x.2.1, sb P g + (i : ZMod P.n))) → parF (segs P H) W F' s x = s x) := by
    intro s hc
    have v := fun a (ha : a ∈ segs P H) => hval ⟨a, ha⟩ s (fun i _ => (hc _ _).1)
      (fun b i _ => (hc _ _).2.1 b) (fun b i _ => (hc _ _).2.2 b)
    constructor
    · intro b h g hg i hi
      have ha : (h, g) ∈ segs P H := mem_segs.2 hg
      rw [parF_mem hdis ha s (i := (.F b, h, sb P g + (i : ZMod P.n))) ⟨.F b, i, hi, rfl⟩,
        eF' _ ha]
      exact (v _ ha).1 b i hi
    · intro x hx
      by_cases hex : ∃ a ∈ segs P H, x ∈ W a
      · obtain ⟨a, ha, hxa⟩ := hex
        rw [parF_mem hdis ha s hxa, eF' _ ha]
        refine (v _ ha).2 x fun b i hi e => ?_
        have eh : x.2.1 = a.1 := by rw [e]
        exact hx b a.2 (mem_segs.1 ha) i hi (by rw [eh]; exact e)
      · push Not at hex
        exact parF_off s hex
  constructor
  · intro s hc b h g hg i hi
    exact (main s hc).1 b h g hg i hi
  · intro s hc b h x hx
    exact (main s hc).2 (.F b, h, x) fun b' g hg i hi e =>
      hx g hg i hi (Prod.mk.inj (Prod.mk.inj e).2).2
  · intro s hc κ h x
    show xor (parF (segs P H) W F' s (.fc κ, h, x)) (parF (segs P H) W F' s (.rC κ, h, x)) = _
    rw [(main s hc).2 (.fc κ, h, x) (fun b g _ i _ e => by simp at e),
      (main s hc).2 (.rC κ, h, x) (fun b g _ i _ e => by simp at e)]
  · intro s hc t h x h1 h2
    have e : fcF (parF (segs P H) W F' s) (t, h, x) = parF (segs P H) W F' s (t, h, x) := by
      unfold fcF
      cases t <;> first | rfl | exact absurd rfl (h2 _)
    show fcF (parF (segs P H) W F' s) (t, h, x) = _
    rw [e]
    exact (main s hc).2 (t, h, x) fun b g _ i _ e => h1 b (Prod.mk.inj e).1

end OptLocalHamSim.Dev.Ctl
end

section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace OptLocalHamSim.Dev.Ctl

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T5 OptLocalHamSim.Dev.T16

/-! ### Sequences of phase programs -/

section PhaseSeq

variable {D q K : ℕ} {L : Fin D → ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {Ψ : I → Wire L q K}

/-- A sequence of programs each of which restores the state `s` and multiplies by a phase. -/
lemma Run.listAt (hΨ : Function.Injective Ψ) {W : Set I} {α : Type}
    (F : α → (I → Bool) → (I → Bool)) (φ : α → (I → Bool) → ℂ) (d : α → ℕ) (l : List α)
    (h : ∀ a ∈ l, Run Ψ W (d a) (F a) (φ a)) :
    ∃ Φ : (I → Bool) → ℂ, Run Ψ W (l.map d).sum (runList F l) Φ ∧
      ∀ (st : ℕ → (I → Bool)) (v : ℕ → ℂ), (∀ k (hk : k < l.length),
        F l[k] (st k) = st (k + 1) ∧ φ l[k] (st k) = v k) →
        runList F l (st 0) = st l.length ∧ Φ (st 0) = ∏ k ∈ Finset.range l.length, v k := by
  induction l with
  | nil =>
    exact ⟨fun _ => 1, Run.id hΨ _ _, fun st v _ => ⟨rfl, by simp⟩⟩
  | cons a l ih =>
    obtain ⟨Φ, hΦ, hv⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨fun s => Φ (F a s) * φ a s, ?_, fun st v hst => ?_⟩
    · rw [List.map_cons, List.sum_cons]
      exact Run.comp hΨ (h a List.mem_cons_self) hΦ
    · have h0 := hst 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.zero_add] at h0
      have := hv (fun k => st (k + 1)) (fun k => v (k + 1)) fun k hk => by
        have := hst (k + 1) (by simpa using hk)
        simpa using this
      refine ⟨?_, ?_⟩
      · show runList F l (F a (st 0)) = _
        rw [h0.1]
        exact this.1
      · show Φ (F a (st 0)) * φ a (st 0) = _
        rw [h0.1, h0.2, this.2, List.length_cons, Finset.prod_range_succ']

/-- A sequence of programs that all restore the state `s`. -/
lemma Run.listFix (hΨ : Function.Injective Ψ) {W : Set I} {α : Type}
    (F : α → (I → Bool) → (I → Bool)) (φ : α → (I → Bool) → ℂ) (d : ℕ) (l : List α)
    (h : ∀ a ∈ l, Run Ψ W d (F a) (φ a)) :
    ∃ Φ : (I → Bool) → ℂ, Run Ψ W (l.length * d) (runList F l) Φ ∧
      ∀ s, (∀ a ∈ l, F a s = s) → runList F l s = s ∧ Φ s = (l.map fun a => φ a s).prod := by
  induction l with
  | nil =>
    exact ⟨fun _ => 1, Run.id hΨ _ _, fun s _ => ⟨rfl, by simp⟩⟩
  | cons a l ih =>
    obtain ⟨Φ, hΦ, hv⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨fun s => Φ (F a s) * φ a s, ?_, fun s hs => ?_⟩
    · have := Run.comp hΨ (h a List.mem_cons_self) hΦ
      rwa [List.length_cons, add_mul, one_mul, add_comm]
    · have h0 := hs a List.mem_cons_self
      obtain ⟨v1, v2⟩ := hv s fun b hb => hs b (List.mem_cons_of_mem _ hb)
      refine ⟨?_, ?_⟩
      · show runList F l (F a s) = s
        rw [h0]; exact v1
      · show Φ (F a s) * φ a s = _
        rw [h0, v2, List.map_cons, List.prod_cons, mul_comm]

lemma prod_range_list {β : Type} [CommMonoid β] (f : ℕ → β) (n : ℕ) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih,
      Finset.prod_range_succ]; simp

end PhaseSeq

variable {D q K : ℕ} {L : Fin D → ℕ} {m B : ℕ} {H : Type} [Fintype H] [DecidableEq H]
variable {P : Prm} [NeZero P.n] {Φ : Ix m B H P → Wire L q K}
variable (hM : Mach Φ) (hP : P.Good m)

/-! ### A controlled phase-average gate -/

lemma Dph_unit (z : ℂ) (b : Bool) : star (Dph z b b) * Dph z b b = 1 := by
  have e : ∀ x : ℝ, star (Complex.exp (Complex.I * (x : ℂ))) *
      Complex.exp (Complex.I * (x : ℂ)) = 1 := by
    intro x
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  unfold Dph
  rw [Matrix.diagonal_apply_eq]
  split_ifs <;> exact e _

/-- If the control `(ct, i)` is set, apply `Dph z` to `(y, j)`; `(sc, j)` is scratch. -/
noncomputable def cphF (R : Reg Φ (Tp m B) P.w) (ct y sc : Tp m B) (i j : ℕ)
    (s : Ix m B H P → Bool) : Ix m B H P → Bool :=
  xorg (R.f sc j) (fun s => s (R.f ct i) && s (R.f y j))
    (xorg (R.f sc j) (fun s => s (R.f ct i) && s (R.f y j)) s)

noncomputable def cphPh (z : ℂ) (R : Reg Φ (Tp m B) P.w) (ct y : Tp m B) (i j : ℕ)
    (s : Ix m B H P → Bool) : ℂ :=
  if s (R.f ct i) then Dph z (s (R.f y j)) (s (R.f y j)) else 1

include hM in
/-- The gadget with an arbitrary support containing its three wires. -/
lemma cph_gen (R : Reg Φ (Tp m B) P.w) (ct y sc : Tp m B) (i j : ℕ) (hi : i < P.w)
    (hj : j < P.w) (h1 : i ≤ j + 1) (h2 : j ≤ i + 1) (hcy : ct ≠ y) (hys : y ≠ sc)
    (hcs : ct ≠ sc) (z : ℂ) (W : Set (Ix m B H P)) (m1 : R.f ct i ∈ W) (m2 : R.f y j ∈ W)
    (m3 : R.f sc j ∈ W) :
    ∃ φ : (Ix m B H P → Bool) → ℂ, Run Φ W 40 (cphF R ct y sc i j) φ ∧
      ∀ s : Ix m B H P → Bool, s (R.f sc j) = false →
        cphF R ct y sc i j s = s ∧ φ s = cphPh z R ct y i j s := by
  have tf : Cl Φ W 19 (xorg (R.f sc j) fun s => s (R.f ct i) && s (R.f y j)) :=
    Cl.toff hM.inj _ _ _ (R.ne hi hj (Or.inl hcy)) (R.ne hj hj (Or.inl hys))
      (R.ne hi hj (Or.inl hcs)) (R.adj _ _ _ _ hi hj h1 h2)
      (R.adj _ _ _ _ hj hj (by omega) (by omega)) m1 m2 m3
  let c0 : Bool → ℂ := fun b => if b then Dph z false false else 1
  let c1 : Bool → ℂ := fun b => if b then Dph z true true * star (Dph z false false) else 1
  have u0 : ∀ b, star (c0 b) * c0 b = 1 := by
    intro b; cases b
    · simp [c0]
    · exact Dph_unit z false
  have u1 : ∀ b, star (c1 b) * c1 b = 1 := by
    intro b; cases b
    · simp [c1]
    · show star (Dph z true true * star (Dph z false false)) *
        (Dph z true true * star (Dph z false false)) = 1
      have a := Dph_unit z true
      have b := Dph_unit z false
      rw [star_mul, star_star]
      linear_combination (Dph z false false * star (Dph z false false)) * a + b
  have d0 := Run.diag hM.inj (R.f ct i) m1 c0 u0
  have d1 := Run.diag hM.inj (R.f sc j) m3 c1 u1
  have all := Run.comp hM.inj (Run.comp hM.inj (Run.comp hM.inj d0 tf) d1) tf
  refine ⟨fun s => c1 (xorg (R.f sc j) (fun s => s (R.f ct i) && s (R.f y j)) s (R.f sc j)) *
    c0 (s (R.f ct i)), ?_, fun s hs => ?_⟩
  · refine (all.mono subset_rfl (by omega)).congr (fun s => rfl) (fun s => ?_)
    simp [Function.comp]
  · have ncs : R.f ct i ≠ R.f sc j := R.ne hi hj (Or.inl hcs)
    have nys : R.f y j ≠ R.f sc j := R.ne hj hj (Or.inl hys)
    constructor
    · funext x
      unfold cphF
      simp only [xorg_apply, if_neg ncs, if_neg nys, if_true]
      by_cases hx : x = R.f sc j
      · rw [if_pos hx, hx]
        cases s (R.f sc j) <;> cases (s (R.f ct i) && s (R.f y j)) <;> rfl
      · rw [if_neg hx, if_neg hx]
    · show c1 (xorg (R.f sc j) (fun s => s (R.f ct i) && s (R.f y j)) s (R.f sc j)) *
          c0 (s (R.f ct i)) = _
      rw [xorg_apply, if_pos rfl, hs, Bool.false_xor]
      unfold cphPh
      have key : star (Dph z false false) * Dph z false false = 1 := Dph_unit z false
      cases hc : s (R.f ct i) <;> cases hy : s (R.f y j) <;> simp [c0, c1]
      rw [← Complex.star_def, mul_assoc, key, mul_one]

include hM in
lemma cph_run (R : Reg Φ (Tp m B) P.w) (ct y sc : Tp m B) (i j : ℕ) (hi : i < P.w)
    (hj : j < P.w) (h1 : i ≤ j + 1) (h2 : j ≤ i + 1) (hcy : ct ≠ y) (hys : y ≠ sc)
    (hcs : ct ≠ sc) (z : ℂ) :
    ∃ φ : (Ix m B H P → Bool) → ℂ, Run Φ R.W 40 (cphF R ct y sc i j) φ ∧
      ∀ s : Ix m B H P → Bool, s (R.f sc j) = false →
        cphF R ct y sc i j s = s ∧ φ s = cphPh z R ct y i j s :=
  cph_gen hM R ct y sc i j hi hj h1 h2 hcy hys hcs z R.W (R.mem ct hi) (R.mem y hj)
    (R.mem sc hj)

/-! ### Phases selected by the value of a register: walk through all values -/

section Enum

variable (R : Reg Φ (Tp m B) P.w) (inp y : Tp m B) (n j : ℕ) (z : ℕ → ℂ)

noncomputable def enumStep (c : ℕ) (s : Ix m B H P → Bool) : Ix m B H P → Bool :=
  moveF R .acc inp c (c + 1) (min (kk n c) n) (cphF R .acc y .s2 0 j s)

noncomputable def enumF (s : Ix m B H P → Bool) : Ix m B H P → Bool :=
  let s := xorg (R.f .acc n) (fun s => s (R.f .rI n)) s
  let s := downList R .acc inp 0 n s
  let s := runList (enumStep R inp y n j) (List.range (2 ^ n)) s
  let s := upList R .acc inp (2 ^ n) n s
  xorg (R.f .acc n) (fun s => s (R.f .rI n)) s

def enumD (n : ℕ) : ℕ := 1 + n * 21 + 2 ^ n * 40 + (2 * 2 ^ n + n) * 42 + n * 21 + 1

variable (hn : n < P.w) (hj : j ≤ 1) (h1w : 1 < P.w) (hia : inp ≠ .acc) (hya : y ≠ .acc)
  (hys : y ≠ .s2) (his : inp ≠ .s2) (hir : inp ≠ .s2)

include hM hn hj h1w hia hya hys his in
lemma enum_run : ∃ φ : (Ix m B H P → Bool) → ℂ, Run Φ R.W (enumD n) (enumF R inp y n j) φ ∧
    ∀ s : Ix m B H P → Bool, (∀ i ≤ n, s (R.f .acc i) = false) → s (R.f .s2 j) = false →
      enumF R inp y n j s = s ∧
      ∀ V : ℕ, V < 2 ^ n → (∀ i < n, s (R.f inp i) = V.testBit i) →
        φ s = if s (R.f .rI n) then Dph (z V) (s (R.f y j)) (s (R.f y j)) else 1 := by
  have hw : 0 < P.w := by omega
  have hjw : j < P.w := by omega
  have hai : (Tp.acc : Tp m B) ≠ inp := hia.symm
  have cph := fun c => cph_run (Φ := Φ) (m := m) (B := B) hM R .acc y .s2 0 j hw hjw (by omega)
    (by omega) hya.symm hys (by simp) (z c)
  choose ψ hψ hψv using cph
  have step : ∀ c, Run Φ R.W (40 + min (kk n c) n * 42) (enumStep R inp y n j c) (ψ c) := by
    intro c
    have a := Reg.moveCl R .acc inp n hn hai hM.inj c (c + 1) (min (kk n c) n)
      (Nat.min_le_right _ _)
    exact (Run.comp hM.inj (hψ c) a).congr (fun _ => rfl) (fun _ => by simp)
  obtain ⟨Ψ, hΨ, hΨv⟩ := Run.listAt hM.inj (enumStep R inp y n j) ψ
    (fun c => 40 + min (kk n c) n * 42) (List.range (2 ^ n)) (W := R.W) fun c _ => step c
  have root : Cl Φ R.W 1 (xorg (R.f .acc n) (fun s => s (R.f .rI n))) :=
    Reg.cnot hM.inj R .rI .acc n n hn hn (by omega) (by omega) (Or.inl (by simp))
  have dn := Reg.downCl R .acc inp n hn hai hM.inj 0 n le_rfl
  have up := Reg.upCl R .acc inp n hn hai hM.inj (2 ^ n) n le_rfl
  have all := Run.comp hM.inj (Run.comp hM.inj (Run.comp hM.inj (Run.comp hM.inj root dn) hΨ) up)
    root
  have hdepth : ((List.range (2 ^ n)).map fun c => 40 + min (kk n c) n * 42).sum ≤
      2 ^ n * 40 + (2 * 2 ^ n + n) * 42 := by
    have l : ∀ (g : ℕ → ℕ) k, ((List.range k).map g).sum = ∑ i ∈ Finset.range k, g i := by
      intro g k
      induction k with
      | zero => simp
      | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
          Finset.sum_range_succ]; simp
    rw [l, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      ← Finset.sum_mul]
    refine Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _
    refine le_trans (Finset.sum_le_sum fun c _ => Nat.min_le_left _ _) ?_
    have := sum_kk_le n 0 (2 ^ n)
    simpa using this
  refine ⟨fun s => Ψ (downList R .acc inp 0 n (xorg (R.f .acc n) (fun s => s (R.f .rI n)) s)),
    (all.mono subset_rfl (by unfold enumD; omega)).congr (fun s => rfl) (fun s => by simp), ?_⟩
  intro s hacc hs2
  set s1 := xorg (R.f .acc n) (fun s => s (R.f .rI n)) s with hs1
  have s1o : ∀ x, x ≠ R.f .acc n → s1 x = s x := fun x hx => by
    rw [hs1, xorg_apply, if_neg hx]
  have s1root : s1 (R.f .acc n) = s (R.f .rI n) := by
    rw [hs1, xorg_apply, if_pos rfl, hacc n le_rfl, Bool.false_xor]
  have s1z : ∀ i < n, s1 (R.f .acc i) = false := fun i hi => by
    rw [s1o _ (R.ne (by omega) hn (Or.inr (by omega)))]
    exact hacc i (by omega)
  have s2eq : downList R .acc inp 0 n s1 = chn R .acc inp n s1 0 0 :=
    init_chn R .acc inp n hn hai s1 _ s1z
  have s2z : ∀ c, chn R .acc inp n s1 c 0 (R.f .s2 j) = false := by
    intro c
    rw [chn_off _ _ _ _ _ _ _ fun i hi => R.ne hjw (by omega) (Or.inl (by simp)),
      s1o _ (R.ne hjw hn (Or.inl (by simp)))]
    exact hs2
  have stepv : ∀ c, enumStep R inp y n j c (chn R .acc inp n s1 c 0) =
        chn R .acc inp n s1 (c + 1) 0 ∧
      ψ c (chn R .acc inp n s1 c 0) =
        cphPh (z c) R .acc y 0 j (chn R .acc inp n s1 c 0) := by
    intro c
    obtain ⟨a, b⟩ := hψv c _ (s2z c)
    refine ⟨?_, b⟩
    unfold enumStep
    rw [a]
    refine moveF_chn R .acc inp n hn hai s1 _ _ _ (Nat.min_le_right _ _) fun i hi hin => ?_
    have : kk n c ≤ i := by
      rcases Nat.le_total (kk n c) n with h | h
      · rwa [Nat.min_eq_left h] at hi
      · rw [Nat.min_eq_right h] at hi; omega
    exact testBit_of_kk n c i this hin
  have loop := hΨv (fun c => chn R .acc inp n s1 c 0)
    (fun c => cphPh (z c) R .acc y 0 j (chn R .acc inp n s1 c 0)) (fun k hk => by
      simp only [List.getElem_range]
      exact stepv k)
  rw [List.length_range] at loop
  refine ⟨?_, fun V hV hbits => ?_⟩
  · show xorg (R.f .acc n) (fun s => s (R.f .rI n)) (upList R .acc inp (2 ^ n) n
      (runList (enumStep R inp y n j) (List.range (2 ^ n)) (downList R .acc inp 0 n s1))) = s
    rw [s2eq, loop.1, clear_chn R .acc inp n hn hai s1 _ s1z]
    funext x
    have nr : R.f .rI n ≠ R.f .acc n := R.ne hn hn (Or.inl (by simp))
    rw [xorg_apply, s1o _ nr, s1root]
    by_cases hx : x = R.f .acc n
    · rw [if_pos hx, Bool.xor_self, hx, hacc n le_rfl]
    · rw [if_neg hx, s1o x hx]
  · show Ψ (downList R .acc inp 0 n s1) = _
    rw [s2eq, loop.2]
    have val : ∀ c < 2 ^ n, cphPh (z c) R .acc y 0 j (chn R .acc inp n s1 c 0) =
        if c = V then (if s (R.f .rI n) then Dph (z V) (s (R.f y j)) (s (R.f y j)) else 1)
        else 1 := by
      intro c hc
      have hy : chn R .acc inp n s1 c 0 (R.f y j) = s (R.f y j) := by
        rw [chn_off _ _ _ _ _ _ _ fun i hi => R.ne hjw (by omega) (Or.inl hya),
          s1o _]
        intro e
        exact hya (R.inj _ _ _ _ hjw hn e).1
      have hcv : chn R .acc inp n s1 c 0 (R.f .acc 0) =
          (s (R.f .rI n) && decide (c = V)) := by
        have key : (∀ i, i < n → s1 (R.f inp i) = c.testBit i) ↔ c = V := by
          have e : ∀ i < n, s1 (R.f inp i) = V.testBit i := fun i hi => by
            rw [s1o _ (R.ne (by omega) hn (Or.inl hia))]
            exact hbits i hi
          constructor
          · intro h
            apply Nat.eq_of_testBit_eq
            intro i
            by_cases hi : i < n
            · rw [← h i hi, e i hi]
            · have : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
              rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]
          · rintro rfl
            exact e
        by_cases h0 : 0 < n
        · rw [chn_acc R .acc inp n hn _ _ _ _ h0, decide_eq_true le_rfl, Bool.true_and]
          unfold chainVal
          rw [s1root]
          congr 1
          refine decide_eq_decide.2 (Iff.trans ?_ key)
          exact ⟨fun h i hi => h i (Nat.zero_le _) hi, fun h i _ hi => h i hi⟩
        · have e0 : n = 0 := by omega
          have : R.f .acc 0 = R.f .acc n := by rw [e0]
          rw [this, chn_root R .acc inp n hn, s1root, decide_eq_true, Bool.and_true]
          have : 2 ^ n = 1 := by rw [e0]; rfl
          omega
      unfold cphPh
      rw [hcv, hy]
      by_cases h : c = V
      · rw [h, decide_eq_true rfl, Bool.and_true, if_pos rfl]
      · rw [decide_eq_false h, Bool.and_false, if_neg h]
        rfl
    rw [Finset.prod_congr rfl fun c hc => val c (Finset.mem_range.1 hc), Finset.prod_ite_eq']
    rw [if_pos (Finset.mem_range.2 hV)]

end Enum

/-! ### Two-lane rings inside a segment -/

section UVRing

variable (h : H) (c : ZMod P.n) (U V : Tp m B)

def ringUV (k : ZMod (2 * P.w)) : Ix m B H P :=
  if k.val < P.w then (U, h, c + (k.val : ZMod P.n))
  else (V, h, c + ((2 * P.w - 1 - k.val : ℕ) : ZMod P.n))

include hP in
lemma ringUV_inj (hUV : U ≠ V) [NeZero (2 * P.w)] :
    Function.Injective (ringUV (P := P) h c U V) := by
  intro x y e
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have hwn := w_le_n hP
  apply ZMod.val_injective
  unfold ringUV at e
  split_ifs at e with a b1 b1
  · obtain ⟨_, e2⟩ := Prod.mk.inj e
    exact cast_inj_lt (by omega) (by omega) (add_left_cancel (Prod.mk.inj e2).2)
  · exact absurd (Prod.mk.inj e).1 hUV
  · exact absurd (Prod.mk.inj e).1 hUV.symm
  · obtain ⟨_, e2⟩ := Prod.mk.inj e
    have := cast_inj_lt (n := P.n) (i := 2 * P.w - 1 - x.val) (j := 2 * P.w - 1 - y.val)
      (by omega) (by omega) (add_left_cancel (Prod.mk.inj e2).2)
    omega

include hM hP in
lemma ringUV_cl (hUV : U ≠ V) : Cl Φ (blk hM hP h c).W 6 (rot (ringUV (P := P) h c U V)) := by
  have hw := hP.w0
  haveI : NeZero (2 * P.w) := ⟨by omega⟩
  have vneg1 : ∀ k : ZMod (2 * P.w), (-1 - k).val = 2 * P.w - 1 - k.val := by
    intro k
    have hk := ZMod.val_lt k
    have e : (-1 - k) = ((2 * P.w - 1 - k.val : ℕ) : ZMod (2 * P.w)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self,
        ZMod.natCast_zmod_val]
      simp
    rw [e, ZMod.val_natCast_of_lt (by omega)]
  have vneg : ∀ k : ZMod (2 * P.w), k.val ≠ 0 → (-k).val = 2 * P.w - k.val := by
    intro k hk0
    haveI : NeZero k := ⟨fun e => hk0 (by rw [e, ZMod.val_zero])⟩
    exact ZMod.val_neg_of_ne_zero k
  have near : ∀ (t t' : Tp m B) (i j : ℕ), (j = i ∨ j + 1 = i ∨ i + 1 = j) →
      Adj Φ (t, h, c + (i : ZMod P.n)) (t', h, c + (j : ZMod P.n)) := by
    intro t t' i j hij
    refine hM.near _ _ _ _ _ ?_
    rcases hij with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl (by push_cast; ring)))
    · exact Or.inr (Or.inl (by push_cast; ring))
  have h1 : ∀ r, Adj Φ (ringUV (P := P) h c U V r) (ringUV (P := P) h c U V (-1 - r)) := by
    intro r
    have hr := ZMod.val_lt r
    unfold ringUV
    rw [vneg1]
    split_ifs <;> exact near _ _ _ _ (by omega)
  have h2 : ∀ r, Adj Φ (ringUV (P := P) h c U V r) (ringUV (P := P) h c U V (-r)) := by
    intro r
    have hr := ZMod.val_lt r
    by_cases h0 : r.val = 0
    · have : r = 0 := (ZMod.val_eq_zero r).1 h0
      subst this
      rw [neg_zero]
      unfold ringUV
      split_ifs <;> exact near _ _ _ _ (Or.inl rfl)
    · unfold ringUV
      rw [vneg r h0]
      split_ifs <;> exact near _ _ _ _ (by omega)
  refine (Cl.rot hM.inj (ringUV_inj hP h c U V hUV) h1 h2).mono ?_ le_rfl
  rintro x ⟨r, rfl⟩
  have hr := ZMod.val_lt r
  unfold ringUV
  split_ifs with a
  · exact ⟨U, r.val, a, rfl⟩
  · exact ⟨V, 2 * P.w - 1 - r.val, by omega, rfl⟩

open Classical in
/-- The state holding on the ring the bits `f` (indexed by ring position before rotating), after
`t` rotations. -/
noncomputable def onRing (s : Ix m B H P → Bool) (f : ℕ → Bool) (t : ℕ) : Ix m B H P → Bool :=
  fun x => if hx : ∃ k, ringUV (P := P) h c U V k = x then
    f (hx.choose - (t : ZMod (2 * P.w))).val else s x

include hP in
open Classical in
lemma onRing_ring (hUV : U ≠ V) (s : Ix m B H P → Bool) (f : ℕ → Bool) (t : ℕ)
    (k : ZMod (2 * P.w)) :
    onRing h c U V s f t (ringUV (P := P) h c U V k) = f (k - (t : ZMod (2 * P.w))).val := by
  haveI : NeZero (2 * P.w) := ⟨by have := hP.w0; omega⟩
  have hx : ∃ k', ringUV (P := P) h c U V k' = ringUV (P := P) h c U V k := ⟨k, rfl⟩
  unfold onRing
  rw [dif_pos hx, ringUV_inj hP h c U V hUV hx.choose_spec]

open Classical in
lemma onRing_off (s : Ix m B H P → Bool) (f : ℕ → Bool) (t : ℕ) (x : Ix m B H P)
    (hx : x.1 ≠ U ∧ x.1 ≠ V) : onRing h c U V s f t x = s x := by
  unfold onRing
  rw [dif_neg]
  rintro ⟨k, e⟩
  unfold ringUV at e
  split_ifs at e
  · exact hx.1 (e ▸ rfl)
  · exact hx.2 (e ▸ rfl)

include hP in
open Classical in
lemma rot_onRing (hUV : U ≠ V) (s : Ix m B H P → Bool) (f : ℕ → Bool) (t : ℕ) :
    rot (ringUV (P := P) h c U V) (onRing h c U V s f t) = onRing h c U V s f (t + 1) := by
  haveI : NeZero (2 * P.w) := ⟨by have := hP.w0; omega⟩
  have inj := ringUV_inj (m := m) (B := B) hP h c U V hUV
  funext x
  by_cases hx : ∃ k, ringUV (P := P) h c U V k = x
  · obtain ⟨k, rfl⟩ := hx
    rw [rot_img inj, onRing_ring hP h c U V hUV, onRing_ring hP h c U V hUV]
    congr 2
    push_cast
    ring
  · rw [rot_off _ (not_exists.1 hx)]
    unfold onRing
    rw [dif_neg hx, dif_neg hx]

include hP in
open Classical in
lemma onRing_period (s : Ix m B H P → Bool) (f : ℕ → Bool) :
    onRing h c U V s f (2 * P.w) = onRing h c U V s f 0 := by
  funext x
  unfold onRing
  rw [ZMod.natCast_self, Nat.cast_zero]

include hP in
lemma onRing_U (hUV : U ≠ V) (s : Ix m B H P → Bool) (f : ℕ → Bool) (t i : ℕ) (hi : i < P.w) :
    onRing h c U V s f t (U, h, c + (i : ZMod P.n)) =
      f ((i : ZMod (2 * P.w)) - (t : ZMod (2 * P.w))).val := by
  have e : ringUV (m := m) (B := B) (P := P) h c U V (i : ZMod (2 * P.w)) =
      (U, h, c + (i : ZMod P.n)) := by
    unfold ringUV
    rw [ZMod.val_natCast_of_lt (show i < 2 * P.w by omega), if_pos hi]
  rw [← e, onRing_ring hP h c U V hUV]

end UVRing

end OptLocalHamSim.Dev.Ctl
end

section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace OptLocalHamSim.Dev.Ctl

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T5 OptLocalHamSim.Dev.T16

variable {D q K : ℕ} {L : Fin D → ℕ} {m B : ℕ} {H : Type} [Fintype H] [DecidableEq H]
variable {P : Prm} [NeZero P.n] {Φ : Ix m B H P → Wire L q K}
variable (hM : Mach Φ) (hP : P.Good m)

noncomputable section

/-! ### Phases on one column of a segment -/

section Column

variable (h : H) (c : ZMod P.n)

/-- The wires at position `i` of the block. -/
def col (P : Prm) (h : H) (c : ZMod P.n) (i : ℕ) : Set (Ix m B H P) :=
  {x | ∃ t, x = (t, h, c + (i : ZMod P.n))}

variable (i : ℕ) (cni : ℕ)

/-- The scratch registers of the position are clean. -/
def Clean2 (s : Ix m B H P → Bool) : Prop :=
  s (.s1, h, c + (i : ZMod P.n)) = false ∧ s (.s2, h, c + (i : ZMod P.n)) = false

/-- The `χ` phase of slot `b`. -/
def chiPh (z : ℂ) (b : Fin B) (s : Ix m B H P → Bool) : ℂ :=
  if s (.F b, h, c + (i : ZMod P.n)) then
    Dph z (s (.rY, h, c + (i : ZMod P.n))) (s (.rY, h, c + (i : ZMod P.n))) else 1

/-- The factor of slot `b` for the bit currently at this position of the ring. -/
def zPh (z : ℂ) (b : Fin B) (s : Ix m B H P → Bool) : ℂ :=
  if s (.F b, h, c + (i : ZMod P.n)) && s (.uJ, h, c + (i : ZMod P.n)) then
    Dph z (s (.uZ, h, c + (i : ZMod P.n))) (s (.uZ, h, c + (i : ZMod P.n))) else 1

include hM hP in
lemma chi_gad (hi : i < P.w) (z : ℂ) (b : Fin B) :
    ∃ F φ, Run Φ (col (m := m) (B := B) P h c i) 40 F φ ∧
      ∀ s : Ix m B H P → Bool, Clean2 h c i s → F s = s ∧ φ s = chiPh h c i z b s := by
  have R := blk (Φ := Φ) hM hP h c
  obtain ⟨φ, hr, hv⟩ := cph_gen (Φ := Φ) hM (blk hM hP h c) (.F b) .rY .s2 i i hi hi (by omega)
    (by omega) (by simp) (by simp) (by simp) z (col P h c i) ⟨.F b, rfl⟩ ⟨.rY, rfl⟩ ⟨.s2, rfl⟩
  exact ⟨_, φ, hr, fun s hs => hv s hs.2⟩

include hM hP in
lemma z_gad (hi : i < P.w) (z : ℂ) (b : Fin B) :
    ∃ F φ, Run Φ (col (m := m) (B := B) P h c i) 80 F φ ∧
      ∀ s : Ix m B H P → Bool, Clean2 h c i s → F s = s ∧ φ s = zPh h c i z b s := by
  set R := blk (Φ := Φ) hM hP h c with hR
  obtain ⟨φ, hr, hv⟩ := cph_gen (Φ := Φ) hM R .s1 .uZ .s2 i i hi hi (by omega)
    (by omega) (by simp) (by simp) (by simp) z (col P h c i) ⟨.s1, rfl⟩ ⟨.uZ, rfl⟩ ⟨.s2, rfl⟩
  have tf : Cl Φ (col (m := m) (B := B) P h c i) 19
      (xorg (R.f .s1 i) fun s => s (R.f (.F b) i) && s (R.f .uJ i)) :=
    Cl.toff hM.inj _ _ _ (R.ne hi hi (Or.inl (by simp))) (R.ne hi hi (Or.inl (by simp)))
      (R.ne hi hi (Or.inl (by simp))) (R.adj _ _ _ _ hi hi (by omega) (by omega))
      (R.adj _ _ _ _ hi hi (by omega) (by omega)) ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩
  have all := Run.comp hM.inj (Run.comp hM.inj tf hr) tf
  refine ⟨_, _, all.mono subset_rfl (by omega), fun s hs => ?_⟩
  set t := xorg (R.f .s1 i) (fun s => s (R.f (.F b) i) && s (R.f .uJ i)) s with ht
  have hto : ∀ x, x ≠ R.f .s1 i → t x = s x := fun x hx => by rw [ht, xorg_apply, if_neg hx]
  have ts2 : t (R.f .s2 i) = false := by
    rw [hto _ (R.ne hi hi (Or.inl (by simp)))]; exact hs.2
  obtain ⟨a1, a2⟩ := hv t ts2
  have ts1 : t (R.f .s1 i) = (s (R.f (.F b) i) && s (R.f .uJ i)) := by
    have : s (R.f .s1 i) = false := hs.1
    rw [ht, xorg_apply, if_pos rfl, this, Bool.false_xor]
  constructor
  · simp only [Function.comp_apply]
    rw [← ht, a1]
    funext x
    have hg : (t (R.f (.F b) i) && t (R.f .uJ i)) = (s (R.f (.F b) i) && s (R.f .uJ i)) := by
      rw [hto _ (R.ne hi hi (Or.inl (by simp))), hto _ (R.ne hi hi (Or.inl (by simp)))]
    rw [xorg_apply, hg]
    by_cases hx : x = R.f .s1 i
    · rw [if_pos hx, ts1, Bool.xor_self, hx]
      exact hs.1.symm
    · rw [if_neg hx, hto x hx]
  · simp only [Function.comp_apply, mul_one]
    try rw [← ht]
    rw [a2]
    simp only [one_mul]
    unfold cphPh zPh
    rw [ts1, hto (R.f .uZ i) (R.ne hi hi (Or.inl (by simp)))]
    rfl

end Column

/-! ### The phase pass of a segment -/

section Segment

variable (h : H) (c : ZMod P.n) (cn : ℕ → ℕ) (zc : ℕ → Fin B → ℂ)
  (zz : ℕ → Fin B → ℕ → ℂ)

/-- Position `i` holds the bit `β(i,t) = (i - t) mod 2w` after `t` rotations. -/
def beta (P : Prm) (i t : ℕ) : ℕ := (i + (2 * P.w - t % (2 * P.w))) % (2 * P.w)

include hM hP in
/-- All slots of all positions, for the rotation count `t`. -/
lemma cols (t : ℕ) (hc : ∀ i < P.w, cn i ≤ B) :
    ∃ F φ, Run Φ (blk hM hP h c).W (B * 80) F φ ∧
      ∀ s : Ix m B H P → Bool, (∀ i < P.w, Clean2 h c i s) → F s = s ∧
        φ s = ∏ i ∈ Finset.range P.w, ∏ b : Fin B,
          if b.val < cn i ∧ beta P i t < P.mj then zPh h c i (zz i b (beta P i t)) b s else 1 := by
  have one : ∀ i, i < P.w → ∃ F φ, Run Φ (col (m := m) (B := B) P h c i) (B * 80) F φ ∧
      ∀ s : Ix m B H P → Bool, Clean2 h c i s → F s = s ∧
        φ s = ∏ b : Fin B, if b.val < cn i ∧ beta P i t < P.mj then
          zPh h c i (zz i b (beta P i t)) b s else 1 := by
    intro i hi
    have g : ∀ b : Fin B, ∃ F φ, Run Φ (col (m := m) (B := B) P h c i) 80 F φ ∧
        ∀ s : Ix m B H P → Bool, Clean2 h c i s → F s = s ∧
          φ s = if b.val < cn i ∧ beta P i t < P.mj then
            zPh h c i (zz i b (beta P i t)) b s else 1 := by
      intro b
      by_cases hb : b.val < cn i ∧ beta P i t < P.mj
      · obtain ⟨F, φ, hr, hv⟩ := z_gad hM hP h c i hi (zz i b (beta P i t)) b
        exact ⟨F, φ, hr, fun s hs => by rw [if_pos hb]; exact hv s hs⟩
      · exact ⟨_root_.id, fun _ => 1, Run.id hM.inj _ _, fun s _ => ⟨rfl, by rw [if_neg hb]⟩⟩
    choose F φ hr hv using g
    obtain ⟨Ψ, hΨ, hΨv⟩ := Run.listFix hM.inj F φ 80 (List.finRange B)
      (W := col (m := m) (B := B) P h c i) fun b _ => hr b
    rw [List.length_finRange] at hΨ
    refine ⟨_, Ψ, hΨ, fun s hs => ?_⟩
    obtain ⟨a1, a2⟩ := hΨv s fun b _ => (hv b s hs).1
    refine ⟨a1, ?_⟩
    rw [a2, Fin.prod_univ_def]
    congr 1
    exact List.map_congr_left fun b _ => (hv b s hs).2
  have one' : ∀ i : ℕ, ∃ F φ, i < P.w → Run Φ (col (m := m) (B := B) P h c i) (B * 80) F φ ∧
      ∀ s : Ix m B H P → Bool, Clean2 h c i s → F s = s ∧
        φ s = ∏ b : Fin B, if b.val < cn i ∧ beta P i t < P.mj then
          zPh h c i (zz i b (beta P i t)) b s else 1 := by
    intro i
    by_cases hi : i < P.w
    · obtain ⟨F, φ, h1⟩ := one i hi
      exact ⟨F, φ, fun _ => h1⟩
    · exact ⟨_root_.id, fun _ => 1, fun h => absurd h hi⟩
  choose F φ hv using one'
  have hdis : ∀ a ∈ Finset.range P.w, ∀ b ∈ Finset.range P.w, a ≠ b →
      Disjoint (col (m := m) (B := B) P h c a) (col P h c b) := by
    intro a ha b hb hab
    refine Set.disjoint_left.2 ?_
    rintro x ⟨t1, rfl⟩ ⟨t2, e⟩
    exact hab ((blk (Φ := Φ) hM hP h c).inj _ _ _ _ (Finset.mem_range.1 ha)
      (Finset.mem_range.1 hb) e).2
  have par := Run.par hM.inj (Finset.range P.w) (col (m := m) (B := B) P h c) F φ (B * 80) hdis
    fun i hi => (hv i (Finset.mem_range.1 hi)).1
  have sub : (⋃ i ∈ Finset.range P.w, col (m := m) (B := B) P h c i) ⊆ (blk hM hP h c).W := by
    refine Set.iUnion₂_subset fun i hi => ?_
    rintro x ⟨t, rfl⟩
    exact ⟨t, i, Finset.mem_range.1 hi, rfl⟩
  refine ⟨_, _, par.mono sub le_rfl, fun s hs => ?_⟩
  have vals := fun i (hi : i ∈ Finset.range P.w) =>
    (hv i (Finset.mem_range.1 hi)).2 s (hs i (Finset.mem_range.1 hi))
  refine ⟨?_, Finset.prod_congr rfl fun i hi => (vals i hi).2⟩
  funext x
  by_cases hx : ∃ i ∈ Finset.range P.w, x ∈ col (m := m) (B := B) P h c i
  · obtain ⟨i, hi, hxi⟩ := hx
    rw [parF_mem hdis hi s hxi, (vals i hi).1]
  · push Not at hx
    exact parF_off s hx

include hM hP in
/-- All `χ` phases of the segment. -/
lemma chis (hc : ∀ i < P.w, cn i ≤ B) :
    ∃ F φ, Run Φ (blk hM hP h c).W (B * 40) F φ ∧
      ∀ s : Ix m B H P → Bool, (∀ i < P.w, Clean2 h c i s) → F s = s ∧
        φ s = ∏ i ∈ Finset.range P.w, ∏ b : Fin B,
          if b.val < cn i then chiPh h c i (zc i b) b s else 1 := by
  have one : ∀ i : ℕ, ∃ F φ, i < P.w → Run Φ (col (m := m) (B := B) P h c i) (B * 40) F φ ∧
      ∀ s : Ix m B H P → Bool, Clean2 h c i s → F s = s ∧
        φ s = ∏ b : Fin B, if b.val < cn i then chiPh h c i (zc i b) b s else 1 := by
    intro i
    by_cases hi : i < P.w
    swap
    · exact ⟨_root_.id, fun _ => 1, fun h => absurd h hi⟩
    have g : ∀ b : Fin B, ∃ F φ, Run Φ (col (m := m) (B := B) P h c i) 40 F φ ∧
        ∀ s : Ix m B H P → Bool, Clean2 h c i s → F s = s ∧
          φ s = if b.val < cn i then chiPh h c i (zc i b) b s else 1 := by
      intro b
      by_cases hb : b.val < cn i
      · obtain ⟨F, φ, hr, hv⟩ := chi_gad hM hP h c i hi (zc i b) b
        exact ⟨F, φ, hr, fun s hs => by rw [if_pos hb]; exact hv s hs⟩
      · exact ⟨_root_.id, fun _ => 1, Run.id hM.inj _ _, fun s _ => ⟨rfl, by rw [if_neg hb]⟩⟩
    choose F φ hr hv using g
    obtain ⟨Ψ, hΨ, hΨv⟩ := Run.listFix hM.inj F φ 40 (List.finRange B)
      (W := col (m := m) (B := B) P h c i) fun b _ => hr b
    rw [List.length_finRange] at hΨ
    refine ⟨_, Ψ, fun _ => ⟨hΨ, fun s hs => ?_⟩⟩
    obtain ⟨a1, a2⟩ := hΨv s fun b _ => (hv b s hs).1
    refine ⟨a1, ?_⟩
    rw [a2, Fin.prod_univ_def]
    congr 1
    exact List.map_congr_left fun b _ => (hv b s hs).2
  choose F φ hv using one
  have hdis : ∀ a ∈ Finset.range P.w, ∀ b ∈ Finset.range P.w, a ≠ b →
      Disjoint (col (m := m) (B := B) P h c a) (col P h c b) := by
    intro a ha b hb hab
    refine Set.disjoint_left.2 ?_
    rintro x ⟨t1, rfl⟩ ⟨t2, e⟩
    exact hab ((blk (Φ := Φ) hM hP h c).inj _ _ _ _ (Finset.mem_range.1 ha)
      (Finset.mem_range.1 hb) e).2
  have par := Run.par hM.inj (Finset.range P.w) (col (m := m) (B := B) P h c) F φ (B * 40) hdis
    fun i hi => (hv i (Finset.mem_range.1 hi)).1
  have sub : (⋃ i ∈ Finset.range P.w, col (m := m) (B := B) P h c i) ⊆ (blk hM hP h c).W := by
    refine Set.iUnion₂_subset fun i hi => ?_
    rintro x ⟨t, rfl⟩
    exact ⟨t, i, Finset.mem_range.1 hi, rfl⟩
  refine ⟨_, _, par.mono sub le_rfl, fun s hs => ?_⟩
  have vals := fun i (hi : i ∈ Finset.range P.w) =>
    (hv i (Finset.mem_range.1 hi)).2 s (hs i (Finset.mem_range.1 hi))
  refine ⟨?_, Finset.prod_congr rfl fun i hi => (vals i hi).2⟩
  funext x
  by_cases hx : ∃ i ∈ Finset.range P.w, x ∈ col (m := m) (B := B) P h c i
  · obtain ⟨i, hi, hxi⟩ := hx
    rw [parF_mem hdis hi s hxi, (vals i hi).1]
  · push Not at hx
    exact parF_off s hx

lemma prod_beta (i : ℕ) (g : ℕ → ℂ) (hw : 0 < P.w) :
    ∏ t ∈ Finset.range (2 * P.w), g (beta P i t) = ∏ x ∈ Finset.range (2 * P.w), g x := by
  have h2 : 0 < 2 * P.w := by omega
  haveI : NeZero (2 * P.w) := ⟨by omega⟩
  have e : ∀ t ∈ Finset.range (2 * P.w),
      beta P i t = ((i : ZMod (2 * P.w)) - (t : ZMod (2 * P.w))).val := by
    intro t ht
    rw [Finset.mem_range] at ht
    unfold beta
    rw [Nat.mod_eq_of_lt ht]
    have : (i : ZMod (2 * P.w)) - (t : ZMod (2 * P.w)) =
        ((i + (2 * P.w - t) : ℕ) : ZMod (2 * P.w)) := by
      rw [Nat.cast_add, Nat.cast_sub ht.le, ZMod.natCast_self]
      ring
    rw [this, ZMod.val_natCast]
  have mem : ∀ t, beta P i t < 2 * P.w := fun t => Nat.mod_lt _ h2
  have inj : Set.InjOn (beta P i) (Finset.range (2 * P.w)) := by
    intro a ha b hb hab
    rw [e a ha, e b hb] at hab
    have := ZMod.val_injective _ hab
    have e2 : (a : ZMod (2 * P.w)) = (b : ZMod (2 * P.w)) := by
      linear_combination -this
    exact cast_inj_lt (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) e2
  have img : (Finset.range (2 * P.w)).image (beta P i) = Finset.range (2 * P.w) := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (mem t)
    · rw [Finset.card_image_of_injOn inj]
  conv_rhs => rw [← img]
  rw [Finset.prod_image inj]

/-- The phase of the whole segment, from the contents of flags and records. -/
def segPh (s : Ix m B H P → Bool) : ℂ :=
  ∏ i ∈ Finset.range P.w, ∏ b : Fin B,
    if b.val < cn i ∧ s (.F b, h, c + (i : ZMod P.n)) then
      Dph (zc i b) (s (.rY, h, c + (i : ZMod P.n))) (s (.rY, h, c + (i : ZMod P.n))) *
      ∏ β ∈ Finset.range P.mj,
        if s (.rJ, h, c + (β : ZMod P.n)) then
          Dph (zz i b β) (s (.rZ, h, c + (β : ZMod P.n))) (s (.rZ, h, c + (β : ZMod P.n)))
        else 1
    else 1

/-- The ring tapes and scratch registers of the segment are clean. -/
def PhClean (s : Ix m B H P → Bool) : Prop :=
  ∀ i < P.w, ∀ t : Tp m B, (t = .s1 ∨ t = .s2 ∨ t = .uJ ∨ t = .vJ ∨ t = .uZ ∨ t = .vZ) →
    s (t, h, c + (i : ZMod P.n)) = false

def segPhD (B : ℕ) (P : Prm) : ℕ := B * 40 + 2 + 2 * P.w * (B * 80 + 12) + 2

include hM hP in
lemma seg_phase (hc : ∀ i < P.w, cn i ≤ B) :
    ∃ F φ, Run Φ (blk hM hP h c).W (segPhD B P) F φ ∧
      ∀ s : Ix m B H P → Bool, PhClean h c s → F s = s ∧ φ s = segPh h c cn zc zz s := by
  have hw := hP.w0
  have mj := hP.mj_lt
  set R := blk (Φ := Φ) hM hP h c with hR
  have all : ∀ i ∈ Finset.range P.w, i < P.w := fun i hi => Finset.mem_range.1 hi
  -- load and unload
  let ld : (Ix m B H P → Bool) → (Ix m B H P → Bool) := fun s =>
    eachXor R (Finset.range P.w) .uZ (fun _ col => col .rZ)
      (eachXor R (Finset.range P.w) .uJ (fun _ col => col .rJ) s)
  have copy : ∀ (src tg : Tp m B), src ≠ tg →
      Cl Φ R.W 1 (eachXor R (Finset.range P.w) tg fun _ col => col src) := by
    intro src tg hne
    refine Reg.eachCl hM.inj R (Finset.range P.w) all _ 1 fun i hi => ?_
    have hiw := all i hi
    exact Cl.cnot hM.inj _ _ (R.ne hiw hiw (Or.inl hne))
      (R.adj _ _ _ _ hiw hiw (by omega) (by omega)) ⟨src, rfl⟩ ⟨tg, rfl⟩
  have ldcl : Cl Φ R.W 2 ld :=
    (Cl.comp hM.inj (copy .rJ .uJ (by simp)) (copy .rZ .uZ (by simp))).mono subset_rfl le_rfl
  obtain ⟨uld, uldcl, uld1, uld2⟩ := Cl.exists_inv hM.inj ldcl
  -- one rotation step
  have step : ∀ t, ∃ F φ, Run Φ R.W (B * 80 + 12) F φ ∧
      ∀ s : Ix m B H P → Bool, (∀ i < P.w, Clean2 h c i s) →
        F s = rot (ringUV (P := P) h c .uZ .vZ) (rot (ringUV (P := P) h c .uJ .vJ) s) ∧
        φ s = ∏ i ∈ Finset.range P.w, ∏ b : Fin B,
          if b.val < cn i ∧ beta P i t < P.mj then zPh h c i (zz i b (beta P i t)) b s else 1 := by
    intro t
    obtain ⟨F, φ, hr, hv⟩ := cols hM hP h c cn zz t hc
    have r1 := ringUV_cl (Φ := Φ) (m := m) (B := B) hM hP h c .uJ .vJ (by simp)
    have r2 := ringUV_cl (Φ := Φ) (m := m) (B := B) hM hP h c .uZ .vZ (by simp)
    have a := Run.comp hM.inj hr (Run.comp hM.inj r1 r2)
    refine ⟨_, _, a.mono subset_rfl (by omega), fun s hs => ?_⟩
    obtain ⟨v1, v2⟩ := hv s hs
    constructor
    · simp only [Function.comp_apply, v1]
    · simp only [mul_one, one_mul, v2]
  choose Fs φs hs_run hs_val using step
  obtain ⟨Ψ, hΨ, hΨv⟩ := Run.listAt hM.inj Fs φs (fun _ => B * 80 + 12)
    (List.range (2 * P.w)) (W := R.W) fun t _ => hs_run t
  rw [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul] at hΨ
  obtain ⟨Fc, φc, crun, cval⟩ := chis hM hP h c cn zc hc
  have total := Run.comp hM.inj crun (Run.comp hM.inj (Run.comp hM.inj ldcl hΨ) uldcl)
  refine ⟨_, _, total.mono subset_rfl (by unfold segPhD; omega), fun s hs => ?_⟩
  have clean2 : ∀ i < P.w, Clean2 h c i s := fun i hi =>
    ⟨hs i hi _ (Or.inl rfl), hs i hi _ (Or.inr (Or.inl rfl))⟩
  obtain ⟨c1, c2⟩ := cval s clean2
  -- the loaded state, in ring form
  let fJ : ℕ → Bool := fun k => decide (k < P.w) && s (.rJ, h, c + (k : ZMod P.n))
  let fZ : ℕ → Bool := fun k => decide (k < P.w) && s (.rZ, h, c + (k : ZMod P.n))
  let st : ℕ → (Ix m B H P → Bool) := fun t =>
    onRing h c .uJ .vJ (onRing h c .uZ .vZ s fZ t) fJ t
  haveI : NeZero (2 * P.w) := ⟨by omega⟩
  have hwn := w_le_n hP
  -- values of `ld s`
  have ldJ := eachXor_val (m := m) (B := B) (H := H) (P := P) R (Finset.range P.w) all .uJ
    (fun _ col => col .rJ) s
  set s1 := eachXor R (Finset.range P.w) .uJ (fun _ col => col .rJ) s with hs1
  have ldZ := eachXor_val (m := m) (B := B) (H := H) (P := P) R (Finset.range P.w) all .uZ
    (fun _ col => col .rZ) s1
  have lde : ld s = eachXor R (Finset.range P.w) .uZ (fun _ col => col .rZ) s1 := rfl
  have ld_other : ∀ x : Ix m B H P, x.1 ≠ .uJ → x.1 ≠ .uZ → ld s x = s x := by
    intro x h1 h2
    rw [lde, ldZ.2 x fun i _ e => h2 (congrArg Prod.fst e),
      ldJ.2 x fun i _ e => h1 (congrArg Prod.fst e)]
  have ldU : ∀ (U src : Tp m B), (U = .uJ ∧ src = .rJ) ∨ (U = .uZ ∧ src = .rZ) → ∀ i < P.w,
      ld s (R.f U i) = s (R.f src i) := by
    intro U src hU i hi
    have zU : s (R.f U i) = false := by
      refine hs i hi _ ?_
      rcases hU with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    rcases hU with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [lde, ldZ.2 _ fun j hj e => by simpa [blk_f, hR] using congrArg Prod.fst e,
        ldJ.1 _ i hi, if_pos ⟨Finset.mem_range.2 hi, rfl⟩, zU, Bool.false_xor]
    · rw [lde, ldZ.1 _ i hi, if_pos ⟨Finset.mem_range.2 hi, rfl⟩]
      dsimp only
      rw [ldJ.2 (R.f .uZ i) fun j hj e => by simpa [blk_f, hR] using congrArg Prod.fst e,
        ldJ.2 (R.f .rZ i) fun j hj e => by simpa [blk_f, hR] using congrArg Prod.fst e,
        zU, Bool.false_xor]
  -- the rings as maps
  have ring_cases : ∀ (U V : Tp m B) (k : ZMod (2 * P.w)),
      (∃ i, i < P.w ∧ k.val = i ∧ ringUV (P := P) h c U V k = R.f U i) ∨
      (∃ i, i < P.w ∧ P.w ≤ k.val ∧ ringUV (P := P) h c U V k = R.f V i) := by
    intro U V k
    have hk := ZMod.val_lt k
    by_cases h1 : k.val < P.w
    · exact Or.inl ⟨k.val, h1, rfl, by unfold ringUV; rw [if_pos h1]; rfl⟩
    · exact Or.inr ⟨2 * P.w - 1 - k.val, by omega, by omega, by
        unfold ringUV; rw [if_neg h1]; rfl⟩
  have st0 : ld s = st 0 := by
    have onr : ∀ (U V src : Tp m B), (U = .uJ ∧ V = .vJ ∧ src = .rJ) ∨
        (U = .uZ ∧ V = .vZ ∧ src = .rZ) → ∀ k : ZMod (2 * P.w),
        ld s (ringUV (P := P) h c U V k) =
          (decide (k.val < P.w) && s (src, h, c + (k.val : ZMod P.n))) := by
      intro U V src hU k
      rcases ring_cases U V k with ⟨i, hi, ek, e⟩ | ⟨i, hi, ek, e⟩
      · rw [e, ldU U src (by rcases hU with ⟨a, _, b⟩ | ⟨a, _, b⟩ <;> simp [a, b]) i hi, ek,
          decide_eq_true hi, Bool.true_and]
        rfl
      · have hV : V = .vJ ∨ V = .vZ := by
          rcases hU with ⟨_, a, _⟩ | ⟨_, a, _⟩
          exacts [Or.inl a, Or.inr a]
        rw [e, decide_eq_false (by omega), Bool.false_and, ld_other]
        · refine hs i hi V ?_
          rcases hV with rfl | rfl <;> simp
        · show V ≠ .uJ
          rcases hV with rfl | rfl <;> simp
        · show V ≠ .uZ
          rcases hV with rfl | rfl <;> simp
    funext x
    show ld s x = onRing h c .uJ .vJ (onRing h c .uZ .vZ s fZ 0) fJ 0 x
    classical
    by_cases hJ : ∃ k, ringUV (P := P) h c .uJ .vJ k = x
    · obtain ⟨k, rfl⟩ := hJ
      rw [onRing_ring hP h c .uJ .vJ (by simp), Nat.cast_zero, sub_zero]
      exact onr .uJ .vJ .rJ (Or.inl ⟨rfl, rfl, rfl⟩) k
    · have e1 : onRing h c .uJ .vJ (onRing h c .uZ .vZ s fZ 0) fJ 0 x =
          onRing h c .uZ .vZ s fZ 0 x := by
        exact dif_neg hJ
      rw [e1]
      by_cases hZ : ∃ k, ringUV (P := P) h c .uZ .vZ k = x
      · obtain ⟨k, rfl⟩ := hZ
        rw [onRing_ring hP h c .uZ .vZ (by simp), Nat.cast_zero, sub_zero]
        exact onr .uZ .vZ .rZ (Or.inr ⟨rfl, rfl, rfl⟩) k
      · have e2 : onRing h c .uZ .vZ s fZ 0 x = s x := by
          unfold onRing
          rw [dif_neg hZ]
        rw [e2]
        by_cases h1 : x.1 = .uJ ∨ x.1 = .uZ
        swap
        · rw [not_or] at h1
          exact ld_other x h1.1 h1.2
        -- a position of the ring tapes outside the segment
        have out : ∀ i < P.w, x ≠ R.f .uJ i ∧ x ≠ R.f .uZ i := by
          intro i hi
          constructor
          · rintro rfl
            refine hJ ⟨(i : ZMod (2 * P.w)), ?_⟩
            unfold ringUV
            rw [ZMod.val_natCast_of_lt (show i < 2 * P.w by omega), if_pos hi]
            rfl
          · rintro rfl
            refine hZ ⟨(i : ZMod (2 * P.w)), ?_⟩
            unfold ringUV
            rw [ZMod.val_natCast_of_lt (show i < 2 * P.w by omega), if_pos hi]
            rfl
        rw [lde, ldZ.2 x fun i hi => (out i (all i hi)).2, ldJ.2 x fun i hi => (out i (all i hi)).1]
  have rotJ : ∀ t, rot (ringUV (P := P) h c .uJ .vJ) (st t) =
      onRing h c .uJ .vJ (onRing h c .uZ .vZ s fZ t) fJ (t + 1) := fun t =>
    rot_onRing hP h c .uJ .vJ (by simp) _ fJ t
  have rotZ : ∀ t t', rot (ringUV (P := P) h c .uZ .vZ)
      (onRing h c .uJ .vJ (onRing h c .uZ .vZ s fZ t) fJ t') =
      onRing h c .uJ .vJ (onRing h c .uZ .vZ s fZ (t + 1)) fJ t' := by
    intro t t'
    classical
    have injZ := ringUV_inj (m := m) (B := B) hP h c .uZ .vZ (by simp)
    have disj : ∀ k k', ringUV (m := m) (B := B) (P := P) h c .uJ .vJ k ≠
        ringUV (P := P) h c .uZ .vZ k' := by
      intro k k' e
      unfold ringUV at e
      split_ifs at e <;> simp at e
    have offJ : ∀ (g : Ix m B H P → Bool) (u : ℕ) (x : Ix m B H P),
        (¬ ∃ k, ringUV (P := P) h c .uJ .vJ k = x) → onRing h c .uJ .vJ g fJ u x = g x := by
      intro g u x hx
      unfold onRing
      rw [dif_neg hx]
    funext x
    by_cases hZ : ∃ k, ringUV (P := P) h c .uZ .vZ k = x
    · obtain ⟨k, rfl⟩ := hZ
      have nJ : ∀ k', ¬ ∃ k, ringUV (m := m) (B := B) (P := P) h c .uJ .vJ k =
          ringUV (P := P) h c .uZ .vZ k' := fun k' ⟨k, e⟩ => disj _ _ e
      rw [rot_img injZ, offJ _ _ _ (nJ _), offJ _ _ _ (nJ _), onRing_ring hP h c .uZ .vZ (by simp),
        onRing_ring hP h c .uZ .vZ (by simp)]
      congr 2
      push_cast
      ring
    · rw [rot_off _ (not_exists.1 hZ)]
      by_cases hJ : ∃ k, ringUV (P := P) h c .uJ .vJ k = x
      · obtain ⟨k, rfl⟩ := hJ
        rw [onRing_ring hP h c .uJ .vJ (by simp), onRing_ring hP h c .uJ .vJ (by simp)]
      · rw [offJ _ _ _ hJ, offJ _ _ _ hJ]
        unfold onRing
        rw [dif_neg hZ, dif_neg hZ]
  have st_other : ∀ t (x : Ix m B H P), x.1 ≠ .uJ → x.1 ≠ .vJ → x.1 ≠ .uZ → x.1 ≠ .vZ →
      st t x = s x := by
    intro t x a b c' d
    simp only [st]
    rw [onRing_off _ _ _ _ _ _ _ _ ⟨a, b⟩, onRing_off _ _ _ _ _ _ _ _ ⟨c', d⟩]
  have st_clean : ∀ t, ∀ i < P.w, Clean2 h c i (st t) := by
    intro t i hi
    obtain ⟨a, b⟩ := clean2 i hi
    exact ⟨(st_other t _ (by simp) (by simp) (by simp) (by simp)).trans a,
      (st_other t _ (by simp) (by simp) (by simp) (by simp)).trans b⟩
  have loop := hΨv st (fun t => ∏ i ∈ Finset.range P.w, ∏ b : Fin B,
      if b.val < cn i ∧ beta P i t < P.mj then zPh h c i (zz i b (beta P i t)) b (st t) else 1)
    (fun t ht => by
      simp only [List.getElem_range]
      obtain ⟨a, b⟩ := hs_val t (st t) (st_clean t)
      refine ⟨?_, b⟩
      rw [a, rotJ, rotZ])
  rw [List.length_range] at loop
  have per : st (2 * P.w) = st 0 := by
    simp only [st]
    rw [onRing_period hP h c .uJ .vJ, onRing_period hP h c .uZ .vZ]
  -- the value of a ring tape during the loop
  have stU : ∀ t, ∀ i < P.w, st t (.uJ, h, c + (i : ZMod P.n)) =
        fJ ((i : ZMod (2 * P.w)) - (t : ZMod (2 * P.w))).val ∧
      st t (.uZ, h, c + (i : ZMod P.n)) =
        fZ ((i : ZMod (2 * P.w)) - (t : ZMod (2 * P.w))).val := by
    intro t i hi
    refine ⟨onRing_U hP h c .uJ .vJ (by simp) _ fJ t i hi, ?_⟩
    simp only [st]
    rw [onRing_off _ _ _ _ _ _ _ _ (by simp), onRing_U hP h c .uZ .vZ (by simp) _ fZ t i hi]
  have betaval : ∀ i : ℕ, ∀ t < 2 * P.w,
      ((i : ZMod (2 * P.w)) - (t : ZMod (2 * P.w))).val = beta P i t := by
    intro i t ht
    unfold beta
    rw [Nat.mod_eq_of_lt ht]
    have : (i : ZMod (2 * P.w)) - (t : ZMod (2 * P.w)) =
        ((i + (2 * P.w - t) : ℕ) : ZMod (2 * P.w)) := by
      rw [Nat.cast_add, Nat.cast_sub ht.le, ZMod.natCast_self]
      ring
    rw [this, ZMod.val_natCast]
  refine ⟨?_, ?_⟩
  · simp only [Function.comp_apply]
    rw [c1, st0, loop.1, per, ← st0]
    exact uld1 s
  · simp only [Function.comp_apply, mul_one, one_mul]
    rw [c1, c2, st0, loop.2]
    unfold segPh
    rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hiw := all i hi
    rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ => ?_
    have Fst : ∀ t, st t (.F b, h, c + (i : ZMod P.n)) = s (.F b, h, c + (i : ZMod P.n)) :=
      fun t => st_other t _ (by simp) (by simp) (by simp) (by simp)
    by_cases hb : b.val < cn i
    swap
    · rw [if_neg hb, if_neg fun h => hb h.1, mul_one]
      refine Finset.prod_eq_one fun t _ => if_neg fun h => hb h.1
    rw [if_pos hb]
    let g : ℕ → ℂ := fun β => if β < P.mj then
      (if s (.F b, h, c + (i : ZMod P.n)) && s (.rJ, h, c + (β : ZMod P.n)) then
        Dph (zz i b β) (s (.rZ, h, c + (β : ZMod P.n))) (s (.rZ, h, c + (β : ZMod P.n)))
        else 1) else 1
    have tval : ∀ t ∈ Finset.range (2 * P.w),
        (if b.val < cn i ∧ beta P i t < P.mj then
          zPh h c i (zz i b (beta P i t)) b (st t) else 1) = g (beta P i t) := by
      intro t ht
      rw [Finset.mem_range] at ht
      simp only [g]
      by_cases hβ : beta P i t < P.mj
      · rw [if_pos ⟨hb, hβ⟩, if_pos hβ]
        unfold zPh
        have hβw : beta P i t < P.w := lt_trans hβ mj
        rw [Fst, (stU t i hiw).1, (stU t i hiw).2, betaval i t ht]
        simp only [fJ, fZ, decide_eq_true hβw, Bool.true_and]
      · rw [if_neg fun h => hβ h.2, if_neg hβ]
    rw [Finset.prod_congr rfl tval, prod_beta i g hw]
    have shrink : ∏ x ∈ Finset.range (2 * P.w), g x = ∏ x ∈ Finset.range P.mj, g x := by
      symm
      refine Finset.prod_subset (Finset.range_mono (by omega)) fun x _ hx => ?_
      simp only [g]
      rw [if_neg (by simpa using hx)]
    rw [shrink]
    unfold chiPh
    by_cases hF : s (.F b, h, c + (i : ZMod P.n)) = true
    · rw [if_pos hF, if_pos ⟨hb, hF⟩, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun β hβ => ?_
      simp only [g]
      rw [if_pos (Finset.mem_range.1 hβ), hF, Bool.true_and]
    · rw [if_neg hF, if_neg fun h => hF h.2, mul_one]
      refine Finset.prod_eq_one fun β _ => ?_
      simp only [g]
      rw [Bool.not_eq_true] at hF
      rw [hF]
      simp

end Segment

/-! ### All segments -/

/-- The ring tapes and scratch registers are clean everywhere. -/
def PhCleanAll (s : Ix m B H P → Bool) : Prop :=
  ∀ (h : H) (x : ZMod P.n) (t : Tp m B),
    (t = .s1 ∨ t = .s2 ∨ t = .uJ ∨ t = .vJ ∨ t = .uZ ∨ t = .vZ) → s (t, h, x) = false

variable (cnA : H → ℕ → ℕ → ℕ) (zcA : H → ℕ → ℕ → Fin B → ℂ)
  (zzA : H → ℕ → ℕ → Fin B → ℕ → ℂ)

/-- The flag phase of the whole machine. -/
def flagPh (s : Ix m B H P → Bool) : ℂ :=
  ∏ a ∈ segs P H, segPh a.1 (sb P a.2) (cnA a.1 a.2) (zcA a.1 a.2) (zzA a.1 a.2) s

include hM hP in
lemma flag_phase (hc : ∀ h, ∀ g < P.G, ∀ i < P.w, cnA h g i ≤ B) :
    ∃ F φ, Run Φ Set.univ (segPhD B P) F φ ∧
      ∀ s : Ix m B H P → Bool, PhCleanAll s → F s = s ∧ φ s = flagPh cnA zcA zzA s := by
  have one : ∀ a : H × ℕ, ∃ F φ, a ∈ segs P H →
      Run Φ (blk hM hP a.1 (sb P a.2)).W (segPhD B P) F φ ∧
      ∀ s : Ix m B H P → Bool, PhClean a.1 (sb P a.2) s → F s = s ∧
        φ s = segPh a.1 (sb P a.2) (cnA a.1 a.2) (zcA a.1 a.2) (zzA a.1 a.2) s := by
    intro a
    by_cases ha : a ∈ segs P H
    swap
    · exact ⟨_root_.id, fun _ => 1, fun h => absurd h ha⟩
    obtain ⟨F, φ, h1⟩ := seg_phase hM hP a.1 (sb P a.2) (cnA a.1 a.2) (zcA a.1 a.2)
      (zzA a.1 a.2) (hc a.1 a.2 (mem_segs.1 ha))
    exact ⟨F, φ, fun _ => h1⟩
  choose F φ hv using one
  have hdis := blk_disjoint (Φ := Φ) (m := m) (B := B) (H := H) (P := P) hM hP
  have par := Run.par hM.inj (segs P H) (fun a => (blk hM hP a.1 (sb P a.2)).W) F φ
    (segPhD B P) hdis fun a ha => (hv a ha).1
  refine ⟨_, _, par.mono (Set.subset_univ _) le_rfl, fun s hs => ?_⟩
  have vals := fun a (ha : a ∈ segs P H) => (hv a ha).2 s fun i _ t ht => hs _ _ t ht
  refine ⟨?_, Finset.prod_congr rfl fun a ha => (vals a ha).2⟩
  funext x
  by_cases hx : ∃ a ∈ segs P H, x ∈ (blk hM hP a.1 (sb P a.2)).W
  · obtain ⟨a, ha, hxa⟩ := hx
    rw [parF_mem hdis ha s hxa, (vals a ha).1]
  · push Not at hx
    exact parF_off s hx

/-! ### The source phases -/

variable (h0 : H) (fJA gamA : ℕ → ℕ → ℂ)

/-- The value held at the first `n` offsets of a record. -/
def recVal (s : Ix m B H P → Bool) (t : Tp m B) (h : H) (τ n : ℕ) : ℕ :=
  bval (fun (_ : Unit) i => s (t, h, rec P τ i)) () n

/-- The two source phases of slot `v`. -/
def srcPh1 (s : Ix m B H P → Bool) (v : ℕ) : ℂ :=
  (if s (.rI, h0, rec P (per m * v) P.mj) then
    Dph (fJA v (recVal s .rJ h0 (per m * v) P.mj))
      (s (.sP, h0, rec P (per m * v) 0)) (s (.sP, h0, rec P (per m * v) 0)) else 1) *
  (if s (.rI, h0, rec P (per m * v) P.nt) then
    Dph (gamA v (recVal s .wB h0 (per m * v) P.nt))
      (s (.sP, h0, rec P (per m * v) 1)) (s (.sP, h0, rec P (per m * v) 1)) else 1)

def srcPh (s : Ix m B H P → Bool) : ℂ := ∏ v ∈ Finset.range P.N, srcPh1 h0 fJA gamA s v

def srcD (P : Prm) : ℕ := enumD P.mj + enumD P.nt

/-- The clean registers the source phases need. -/
def SrcClean (s : Ix m B H P → Bool) : Prop :=
  ∀ x : ZMod P.n, s (.acc, h0, x) = false ∧ s (.s2, h0, x) = false

include hM hP in
lemma src_phase :
    ∃ F φ, Run Φ Set.univ (srcD P) F φ ∧
      ∀ s : Ix m B H P → Bool, SrcClean h0 s → F s = s ∧ φ s = srcPh h0 fJA gamA s := by
  have h1w : 1 < P.w := by
    have := hP.nt_lt
    have := hP.nt0
    omega
  have one : ∀ v : ℕ, ∃ F φ,
      Run Φ (blk (Φ := Φ) (m := m) (B := B) hM hP h0 (rbase P (per m * v))).W (srcD P) F φ ∧
      ∀ s : Ix m B H P → Bool, SrcClean h0 s → F s = s ∧ φ s = srcPh1 h0 fJA gamA s v := by
    intro v
    set R := blk (Φ := Φ) (m := m) (B := B) hM hP h0 (rbase P (per m * v)) with hR
    obtain ⟨φ1, r1, v1⟩ := enum_run (Φ := Φ) (m := m) (B := B) hM R .rJ .sP P.mj 0 (fJA v)
      hP.mj_lt (by omega) h1w (by simp) (by simp) (by simp) (by simp)
    obtain ⟨φ2, r2, v2⟩ := enum_run (Φ := Φ) (m := m) (B := B) hM R .wB .sP P.nt 1 (gamA v)
      hP.nt_lt (by omega) h1w (by simp) (by simp) (by simp) (by simp)
    have a := Run.comp hM.inj r1 r2
    refine ⟨_, _, a, fun s hs => ?_⟩
    have c1 : ∀ n, ∀ i ≤ n, s (R.f .acc i) = false := fun n i _ => (hs _).1
    obtain ⟨e1, p1⟩ := v1 s (c1 _) (hs _).2
    obtain ⟨e2, p2⟩ := v2 s (c1 _) (hs _).2
    constructor
    · simp only [Function.comp_apply, e1, e2]
    · have bits : ∀ (t : Tp m B) (n : ℕ), ∀ i < n,
          s (R.f t i) = (recVal s t h0 (per m * v) n).testBit i := by
        intro t n i hi
        unfold recVal
        rw [testBit_bval, decide_eq_true hi, Bool.true_and]
        rfl
      have q1 := p1 (recVal s .rJ h0 (per m * v) P.mj) (bval_lt _ _ _) (bits _ _)
      have q2 := p2 (recVal s .wB h0 (per m * v) P.nt) (bval_lt _ _ _) (bits _ _)
      simp only [e1]
      rw [q1, q2, mul_comm]
      rfl
  choose F φ hr hv using one
  have lt : ∀ v ∈ Finset.range P.N, per m * v < P.Nr := fun v hv =>
    per_lt hP (Finset.mem_range.1 hv)
  have hdis : ∀ a ∈ Finset.range P.N, ∀ b ∈ Finset.range P.N, a ≠ b →
      Disjoint (blk (Φ := Φ) (m := m) (B := B) hM hP h0 (rbase P (per m * a))).W
        (blk (Φ := Φ) (m := m) (B := B) hM hP h0 (rbase P (per m * b))).W := by
    intro a ha b hb hab
    refine Set.disjoint_left.2 ?_
    rintro x ⟨t, i, hi, rfl⟩ ⟨t', j, hj, e⟩
    obtain ⟨_, e2⟩ := Prod.mk.inj e
    obtain ⟨_, e3⟩ := Prod.mk.inj e2
    obtain ⟨q, _⟩ := rec_inj (lt b hb) (lt a ha) hj hi
      (show rec P (per m * b) j = rec P (per m * a) i from e3.symm)
    have hper : 0 < per m := by unfold per; omega
    exact hab (Nat.eq_of_mul_eq_mul_left hper q).symm
  have par := Run.par hM.inj (Finset.range P.N)
    (fun v => (blk (Φ := Φ) (m := m) (B := B) hM hP h0 (rbase P (per m * v))).W) F φ
    (srcD P) hdis fun v _ => hr v
  refine ⟨_, _, par.mono (Set.subset_univ _) le_rfl, fun s hs => ?_⟩
  refine ⟨?_, Finset.prod_congr rfl fun v _ => (hv v s hs).2⟩
  funext x
  by_cases hx : ∃ v ∈ Finset.range P.N,
      x ∈ (blk (Φ := Φ) (m := m) (B := B) hM hP h0 (rbase P (per m * v))).W
  · obtain ⟨v, hvv, hxv⟩ := hx
    rw [parF_mem hdis hvv s hxv, (hv v s hs).1]
  · push Not at hx
    exact parF_off s hx

end

end OptLocalHamSim.Dev.Ctl
end

section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace OptLocalHamSim.Dev.Ctl

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T5 OptLocalHamSim.Dev.T16

/-! ### Size is at most depth times the number of wires -/

lemma gate_support_nonempty {W : Type} [DecidableEq W] (g : Gate W) : g.support.Nonempty := by
  cases g <;> simp [Gate.support]

lemma layer_length_le {W : Type} [DecidableEq W] [Fintype W] (l : Layer W) :
    l.gates.length ≤ Fintype.card W := by
  have key : ∀ gs : List (Gate W), (gs.Pairwise fun g h => Disjoint g.support h.support) →
      ∃ S : Finset W, gs.length ≤ S.card ∧ ∀ x ∈ S, ∃ g ∈ gs, x ∈ g.support := by
    intro gs
    induction gs with
    | nil => intro _; exact ⟨∅, by simp, by simp⟩
    | cons g gs ih =>
      intro hp
      obtain ⟨hg, hp⟩ := List.pairwise_cons.1 hp
      obtain ⟨S, h1, h2⟩ := ih hp
      have dis : Disjoint g.support S := by
        refine Finset.disjoint_left.2 fun x hx hxS => ?_
        obtain ⟨g', hg', hx'⟩ := h2 x hxS
        exact Finset.disjoint_left.1 (hg g' hg') hx hx'
      refine ⟨g.support ∪ S, ?_, fun x hx => ?_⟩
      · rw [Finset.card_union_of_disjoint dis, List.length_cons]
        have := (gate_support_nonempty g).card_pos
        omega
      · rcases Finset.mem_union.1 hx with h | h
        · exact ⟨g, List.mem_cons_self, h⟩
        · obtain ⟨g', hg', hx'⟩ := h2 x h
          exact ⟨g', List.mem_cons_of_mem _ hg', hx'⟩
  obtain ⟨S, h1, _⟩ := key l.gates l.disjoint
  exact h1.trans (Finset.card_le_univ _)

lemma size_le_depth {W : Type} [DecidableEq W] [Fintype W] (C : Circuit W) :
    Circuit.size C ≤ Circuit.depth C * Fintype.card W := by
  unfold Circuit.size Circuit.depth
  induction C with
  | nil => simp
  | cons l C ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    have := layer_length_le l
    omega

/-! ### Ranks in a finite set -/

section Rank

variable {α : Type} [DecidableEq α] (T : Finset α) (f : α → ℕ)

/-- The number of elements of `T` with a smaller key. -/
def rk (a : α) : ℕ := (T.filter fun b => f b < f a).card

lemma rk_lt {a : α} (ha : a ∈ T) : rk T f a < T.card := by
  refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => ?_⟩
  exact lt_irrefl _ (Finset.mem_filter.1 (h ha)).2

lemma rk_mono {a b : α} (ha : a ∈ T) (h : f a < f b) : rk T f a < rk T f b := by
  refine Finset.card_lt_card ⟨fun x hx => ?_, fun hs => ?_⟩
  · rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans h⟩
  · have := hs (Finset.mem_filter.2 ⟨ha, h⟩)
    exact lt_irrefl _ (Finset.mem_filter.1 this).2

lemma rk_injOn (hf : Set.InjOn f T) : Set.InjOn (rk T f) T := by
  intro a ha b hb h
  refine hf ha hb ?_
  rcases lt_trichotomy (f a) (f b) with c | c | c
  · have := rk_mono T f ha c; omega
  · exact c
  · have := rk_mono T f hb c; omega

lemma rk_surj (hf : Set.InjOn f T) {b : ℕ} (hb : b < T.card) : ∃ a ∈ T, rk T f a = b := by
  have img : T.image (rk T f) = Finset.range T.card := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (rk_lt T f ha)
    · rw [Finset.card_range, Finset.card_image_of_injOn (rk_injOn T f hf)]
  have : b ∈ T.image (rk T f) := by rw [img]; exact Finset.mem_range.2 hb
  exact Finset.mem_image.1 this

end Rank

/-! ### Lanes -/

section Lanes

variable {m B Pp : ℕ}

abbrev LS (Pp : ℕ) : Type := Fin 6 × Fin (2 * Pp) × Bool

abbrev LW (m B Pp : ℕ) : Type := (Tp m B × Fin (2 * Pp) × Bool) ⊕ (Fin B ⊕ Fin m) ⊕ Unit

/-- The lane of a tape: `j` is the lane pair, `fo` the fold, `fl` says that the position is one of
the first `ℓ`. -/
def lane (t : Tp m B) (j : Fin (2 * Pp)) (fo fl : Bool) : LS Pp ⊕ LW m B Pp :=
  match t with
  | .sX => .inl (0, j, fo)
  | .sA => .inl (1, j, fo)
  | .sJ => .inl (2, j, fo)
  | .sP => .inl (3, j, fo)
  | .sY => .inl (4, j, fo)
  | .sZ => .inl (5, j, fo)
  | .F b => if fl then .inr (.inr (.inl (.inl b))) else .inr (.inl (.F b, j, fo))
  | .fc k => if fl then .inr (.inr (.inl (.inr k))) else .inr (.inl (.fc k, j, fo))
  | t => .inr (.inl (t, j, fo))

def laneTape : LS Pp ⊕ LW m B Pp → Option (Tp m B)
  | .inl (i, _, _) => some (![.sX, .sA, .sJ, .sP, .sY, .sZ] i)
  | .inr (.inl (t, _, _)) => some t
  | .inr (.inr (.inl (.inl b))) => some (.F b)
  | .inr (.inr (.inl (.inr k))) => some (.fc k)
  | .inr (.inr (.inr _)) => none

lemma laneTape_lane (t : Tp m B) (j : Fin (2 * Pp)) (fo fl : Bool) :
    laneTape (lane t j fo fl) = some t := by
  cases t <;> cases fl <;> rfl

lemma lane_inj {t t' : Tp m B} {j j' : Fin (2 * Pp)} {fo fo' fl fl' : Bool}
    (h : lane t j fo fl = lane t' j' fo' fl') :
    t = t' ∧ ((j = j' ∧ fo = fo') ∨ (fl = true ∧ fl' = true)) := by
  have e : t = t' := by
    have := congrArg laneTape h
    rw [laneTape_lane, laneTape_lane] at this
    exact Option.some.inj this
  subst e
  refine ⟨rfl, ?_⟩
  cases t <;> cases fl <;> cases fl' <;> simp [lane] at h ⊢ <;> exact h

lemma lane_ne_scr (t : Tp m B) (j : Fin (2 * Pp)) (fo fl : Bool) :
    lane t j fo fl ≠ .inr (.inr (.inr ())) := by
  intro h
  have := congrArg laneTape h
  rw [laneTape_lane] at this
  simp [laneTape] at this

lemma lane_sig (t : Tp m B) (ht : IsSig t) (j : Fin (2 * Pp)) (fo fl : Bool) :
    ∃ x : LS Pp, lane t j fo fl = .inl x := by
  cases t <;> simp [IsSig] at ht <;> exact ⟨_, rfl⟩

lemma lane_nsig (t : Tp m B) (ht : ¬ IsSig t) (j : Fin (2 * Pp)) (fo fl : Bool) :
    ∃ x : LW m B Pp, lane t j fo fl = .inr x := by
  cases t <;> simp [IsSig] at ht <;> cases fl <;> exact ⟨_, rfl⟩

def KsN (Pp : ℕ) : ℕ := Fintype.card (LS Pp)

def KwN (m B Pp : ℕ) : ℕ := Fintype.card (LW m B Pp)

noncomputable def eS (Pp : ℕ) : LS Pp ≃ Fin (KsN Pp) := Fintype.equivFin _

noncomputable def eW (m B Pp : ℕ) : LW m B Pp ≃ Fin (KwN m B Pp) := Fintype.equivFin _

noncomputable def eK (m B Pp : ℕ) : LS Pp ⊕ LW m B Pp ≃ Fin (KsN Pp + KwN m B Pp) :=
  (Equiv.sumCongr (eS Pp) (eW m B Pp)).trans finSumFinEquiv

lemma eK_inl (x : LS Pp) : eK m B Pp (.inl x) = Fin.castAdd (KwN m B Pp) (eS Pp x) := rfl

lemma eK_inr (x : LW m B Pp) : eK m B Pp (.inr x) = Fin.natAdd (KsN Pp) (eW m B Pp x) := rfl

end Lanes

/-! ### The placement -/

section Place

variable {D q m B Pp : ℕ} {L : Fin D → ℕ} {P : Prm} [NeZero P.n] (z0 : Fin D)

/-- The lines parallel to the axis `z0`. -/
abbrev Line (L : Fin D → ℕ) (z0 : Fin D) : Type := {h : Site L // (h z0).val = 0}

/-- The sizes of the ring. -/
structure Geo (L : Fin D → ℕ) (z0 : Fin D) (P : Prm) (Pp : ℕ) : Prop where
  n_eq : P.n = Pp * (2 * (P.G * P.w))
  le : L z0 ≤ P.G * P.w
  ge : P.G * P.w ≤ 2 * L z0
  pos : 0 < L z0
  wle : P.w ≤ L z0

variable (hg : Geo L z0 P Pp)

def tpos (r : ZMod P.n) : ℕ := r.val % (2 * (P.G * P.w))

/-- The virtual position. -/
def vpos (r : ZMod P.n) : ℕ := min (tpos r) (2 * (P.G * P.w) - 1 - tpos r)

/-- The coordinate along the axis. -/
def cpos (L : Fin D → ℕ) (z0 : Fin D) (r : ZMod P.n) : ℕ := min (vpos r) (2 * L z0 - 1 - vpos (P := P) r)

include hg

lemma gw_pos : 0 < P.G * P.w := lt_of_lt_of_le hg.pos hg.le

lemma tpos_lt (r : ZMod P.n) : tpos r < 2 * (P.G * P.w) :=
  Nat.mod_lt _ (by have := gw_pos z0 hg; omega)

lemma vpos_lt (r : ZMod P.n) : vpos r < P.G * P.w := by
  have := tpos_lt z0 hg r
  unfold vpos
  omega

lemma cpos_lt (r : ZMod P.n) : cpos L z0 r < L z0 := by
  have h1 := vpos_lt z0 hg r
  have h2 := hg.ge
  have h3 := hg.pos
  unfold cpos
  omega

lemma tpos_succ (r : ZMod P.n) : tpos (r + 1) = (tpos r + 1) % (2 * (P.G * P.w)) := by
  have dvd : 2 * (P.G * P.w) ∣ P.n := ⟨Pp, by rw [hg.n_eq, mul_comm]⟩
  have e : (r + 1).val = (r.val + 1) % P.n := by
    have : ((r.val + 1 : ℕ) : ZMod P.n) = r + 1 := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [← this, ZMod.val_natCast]
  unfold tpos
  rw [e, Nat.mod_mod_of_dvd _ dvd, Nat.mod_add_mod]

lemma tpos_refl (r : ZMod P.n) : tpos (-1 - r) = 2 * (P.G * P.w) - 1 - tpos r := by
  have hr := ZMod.val_lt r
  have e : (-1 - r).val = P.n - 1 - r.val := by
    have : ((P.n - 1 - r.val : ℕ) : ZMod P.n) = -1 - r := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self,
        ZMod.natCast_zmod_val, Nat.cast_one]
      ring
    rw [← this, ZMod.val_natCast_of_lt (by omega)]
  have ht := tpos_lt z0 hg r
  unfold tpos at ht ⊢
  rw [e]
  have h1 := Nat.div_add_mod r.val (2 * (P.G * P.w))
  set M := 2 * (P.G * P.w) with hM
  set a := r.val / M with ha
  set t := r.val % M with htt
  have hn : P.n = Pp * M := hg.n_eq
  have haP : a < Pp := by
    refine Nat.div_lt_of_lt_mul ?_
    rw [mul_comm, ← hn]
    exact hr
  have h2 : M * (a + 1) ≤ M * Pp := Nat.mul_le_mul_left _ haP
  rw [Nat.mul_add, mul_one, mul_comm M Pp] at h2
  have key : P.n - 1 - r.val = (M - 1 - t) + M * (Pp - 1 - a) := by
    have h3 : M * (Pp - 1 - a) = Pp * M - M * a - M := by
      rw [Nat.mul_sub, Nat.mul_sub, mul_one, mul_comm M Pp]
      omega
    rw [h3]
    omega
  rw [key, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- Two numbers differ by at most one. -/
def Close (a b : ℕ) : Prop := a ≤ b + 1 ∧ b ≤ a + 1

lemma vpos_succ (r : ZMod P.n) : Close (vpos r) (vpos (r + 1)) := by
  have ht := tpos_lt z0 hg r
  unfold Close vpos
  rw [tpos_succ z0 hg r]
  rcases Nat.lt_or_ge (tpos r + 1) (2 * (P.G * P.w)) with h | h
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have e : tpos r + 1 = 2 * (P.G * P.w) := by omega
    rw [e, Nat.mod_self]
    omega

lemma vpos_refl (r : ZMod P.n) : vpos (-1 - r) = vpos r := by
  have ht := tpos_lt z0 hg r
  unfold vpos
  rw [tpos_refl z0 hg r]
  omega

lemma cpos_close (r r' : ZMod P.n)
    (h : r' = r ∨ r' = r + 1 ∨ r' = r - 1 ∨ r' = -1 - r ∨ r' = -r) :
    Close (cpos L z0 r) (cpos L z0 r') := by
  have lip : Close (vpos r) (vpos r') := by
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by omega, by omega⟩
    · exact vpos_succ z0 hg r
    · have := vpos_succ z0 hg (r - 1)
      rw [sub_add_cancel] at this
      exact ⟨this.2, this.1⟩
    · rw [vpos_refl z0 hg]
      exact ⟨by omega, by omega⟩
    · have e : -r = -1 - (r - 1) := by ring
      rw [e, vpos_refl z0 hg]
      have := vpos_succ z0 hg (r - 1)
      rw [sub_add_cancel] at this
      exact ⟨this.2, this.1⟩
  have h1 := vpos_lt z0 hg r
  have h2 := vpos_lt z0 hg r'
  have h3 := hg.ge
  unfold Close cpos at *
  omega

/-- The lane pair of a position. -/
def jpos (r : ZMod P.n) : Fin (2 * Pp) :=
  ⟨r.val / (P.G * P.w), by
    refine Nat.div_lt_of_lt_mul ?_
    have e : P.G * P.w * (2 * Pp) = P.n := by rw [hg.n_eq]; ring
    rw [e]
    exact ZMod.val_lt r⟩

omit hg in
def fpos (z0 : Fin D) (L : Fin D → ℕ) (r : ZMod P.n) : Bool := decide (L z0 ≤ vpos r)

lemma pos_inj {r r' : ZMod P.n} (hj : jpos z0 hg r = jpos z0 hg r')
    (hf : fpos z0 L r = fpos z0 L r') (hc : cpos L z0 r = cpos L z0 r') : r = r' := by
  have g0 := gw_pos z0 hg
  have h1 := vpos_lt z0 hg r
  have h2 := vpos_lt z0 hg r'
  have h3 := hg.ge
  have hv : vpos r = vpos r' := by
    unfold fpos at hf
    rw [decide_eq_decide] at hf
    unfold cpos at hc
    omega
  have hjv : r.val / (P.G * P.w) = r'.val / (P.G * P.w) := congrArg Fin.val hj
  have tm : ∀ x : ℕ, x % (2 * (P.G * P.w)) =
      x % (P.G * P.w) + P.G * P.w * (x / (P.G * P.w) % 2) := by
    intro x
    rw [mul_comm 2, Nat.mod_mul]
  have o1 := Nat.mod_lt r.val g0
  have o2 := Nat.mod_lt r'.val g0
  have ho : r.val % (P.G * P.w) = r'.val % (P.G * P.w) := by
    unfold vpos tpos at hv
    rw [tm r.val, tm r'.val, ← hjv] at hv
    rcases Nat.mod_two_eq_zero_or_one (r.val / (P.G * P.w)) with e | e <;>
      rw [e] at hv <;> simp only [mul_zero, mul_one, add_zero] at hv <;> omega
  refine ZMod.val_injective _ ?_
  rw [← Nat.div_add_mod r.val (P.G * P.w), ← Nat.div_add_mod r'.val (P.G * P.w), hjv, ho]

lemma flat_pos {r : ZMod P.n} (h : r.val < L z0) : cpos L z0 r = r.val := by
  have h1 := hg.le
  have e : vpos r = r.val := by
    unfold vpos tpos
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  unfold cpos
  rw [e]
  omega

/-- The site of position `r` of the line `h`. -/
def siteR (h : Line L z0) (r : ZMod P.n) : Site L :=
  Function.update h.1 z0 ⟨cpos L z0 r, cpos_lt z0 hg r⟩

lemma siteR_inj {h h' : Line L z0} {r r' : ZMod P.n} (e : siteR z0 hg h r = siteR z0 hg h' r') :
    h = h' ∧ cpos L z0 r = cpos L z0 r' := by
  constructor
  · refine Subtype.ext (funext fun j => ?_)
    by_cases hj : j = z0
    · subst hj
      exact Fin.ext (by rw [h.2, h'.2])
    · have := congrFun e j
      unfold siteR at this
      rwa [Function.update_of_ne hj, Function.update_of_ne hj] at this
  · have := congrFun e z0
    unfold siteR at this
    rw [Function.update_self, Function.update_self] at this
    exact congrArg Fin.val this

omit hg in
lemma l1dist_one {x y : Site L} (k : Fin D) (hne : ∀ j, j ≠ k → x j = y j)
    (h : Close (x k).val (y k).val) : l1dist x y ≤ 1 := by
  unfold l1dist
  rw [Finset.sum_eq_single k]
  · unfold Close at h
    omega
  · intro j _ hj
    rw [hne j hj, sub_self]
    rfl
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The register `x` as a lattice wire. -/
noncomputable def Phi (q : ℕ) (x : Ix m B (Line L z0) P) :
    Anc L (KsN Pp + KwN m B Pp) :=
  (siteR z0 hg x.2.1 x.2.2, eK m B Pp (lane x.1 (jpos z0 hg x.2.2) (fpos z0 L x.2.2)
    (decide (x.2.2.val < L z0))))

lemma Phi_inj : Function.Injective (Phi (m := m) (B := B) z0 hg q) := by
  intro x y e
  obtain ⟨t, h, r⟩ := x
  obtain ⟨t', h', r'⟩ := y
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain ⟨eh, ec⟩ := siteR_inj z0 hg e1
  obtain ⟨et, e3⟩ := lane_inj ((eK m B Pp).injective e2)
  dsimp only at eh ec et e3
  have er : r = r' := by
    rcases e3 with ⟨a, b⟩ | ⟨a, b⟩
    · exact pos_inj z0 hg a b ec
    · rw [decide_eq_true_iff] at a b
      rw [flat_pos z0 hg a, flat_pos z0 hg b] at ec
      exact ZMod.val_injective _ ec
  rw [et, eh, er]

/-- The placement into all wires. -/
noncomputable def PhiW (q : ℕ) (x : Ix m B (Line L z0) P) :
    Wire L q (KsN Pp + KwN m B Pp) := Sum.inr (Phi z0 hg q x)

lemma mach : Mach (PhiW (m := m) (B := B) z0 hg q) where
  inj := Sum.inr_injective.comp (Phi_inj (q := q) z0 hg)
  near t t' h r r' hr := by
    show l1dist (siteR z0 hg h r) (siteR z0 hg h r') ≤ 1
    refine l1dist_one z0 (fun j hj => ?_) ?_
    · unfold siteR
      rw [Function.update_of_ne hj, Function.update_of_ne hj]
    · unfold siteR
      rw [Function.update_self, Function.update_self]
      exact cpos_close z0 hg r r' hr

/-! ### The broadcast schedule -/

/-- The lines whose coordinates from `k` on vanish. -/
def Jset (k : ℕ) : Finset (Line L z0) :=
  Finset.univ.filter fun h => ∀ j : Fin D, k ≤ j.val → (h.1 j).val = 0

def Iset (k : Fin D) (c : ℕ) : Finset (Line L z0) :=
  Finset.univ.filter fun h =>
    (∀ j : Fin D, k.val < j.val → (h.1 j).val = 0) ∧ (h.1 k).val ≤ c

def Sset (k : Fin D) (c : ℕ) : Finset (Line L z0) :=
  Finset.univ.filter fun h =>
    (∀ j : Fin D, k.val < j.val → (h.1 j).val = 0) ∧ (h.1 k).val = c

omit hg in
def parent (k : Fin D) (h : Line L z0) : Line L z0 :=
  if hk : (h.1 k).val ≠ 0 then
    ⟨Function.update h.1 k ⟨(h.1 k).val - 1, by have := (h.1 k).isLt; omega⟩, by
      by_cases e : z0 = k
      · subst e
        exact absurd h.2 hk
      · rw [Function.update_of_ne e]; exact h.2⟩
  else h

omit hg in
lemma parent_other (k : Fin D) (h : Line L z0) (j : Fin D) (hj : j ≠ k) :
    (parent z0 k h).1 j = h.1 j := by
  unfold parent
  split_ifs
  · exact Function.update_of_ne hj _ _
  · rfl

omit hg in
lemma parent_at (k : Fin D) (h : Line L z0) : ((parent z0 k h).1 k).val = (h.1 k).val - 1 := by
  unfold parent
  split_ifs with hk
  · simp only [Function.update_self]
  · omega

def inner (k : Fin D) (c : ℕ) : List (Finset (Line L z0) × (Line L z0 → Line L z0)) :=
  (List.range c).map fun i => (Sset z0 k (i + 1), parent z0 k)

def upto : ℕ → List (Finset (Line L z0) × (Line L z0 → Line L z0))
  | 0 => []
  | k + 1 => upto k ++ if hk : k < D then inner z0 ⟨k, hk⟩ (L ⟨k, hk⟩ - 1) else []

omit hg in
lemma upto_length (k : ℕ) (hk : k ≤ D) : (upto (L := L) z0 k).length ≤ ∑ j, L j := by
  have : ∀ k, k ≤ D → (upto (L := L) z0 k).length ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin D => j.val < k), L j := by
    intro k
    induction k with
    | zero => intro _; simp [upto]
    | succ k ih =>
      intro hk
      have hk' : k < D := hk
      have split : Finset.univ.filter (fun j : Fin D => j.val < k + 1) =
          insert ⟨k, hk'⟩ (Finset.univ.filter fun j : Fin D => j.val < k) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [split, Finset.sum_insert (by simp), upto, List.length_append, dif_pos hk', inner,
        List.length_map, List.length_range]
      have := ih (by omega)
      omega
  exact (this k hk).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))

lemma stages_inner (k : Fin D) (c : ℕ)
    (rest : List (Finset (Line L z0) × (Line L z0 → Line L z0)))
    (h : Stages (PhiW (m := m) (B := B) z0 hg q) (Iset z0 k c) rest) :
    Stages (PhiW (m := m) (B := B) z0 hg q) (Iset z0 k 0) (inner z0 k c ++ rest) := by
  induction c generalizing rest with
  | zero => simpa [inner] using h
  | succ c ih =>
    have e : inner (L := L) z0 k (c + 1) ++ rest =
        inner z0 k c ++ ((Sset z0 k (c + 1), parent z0 k) :: rest) := by
      unfold inner
      rw [List.range_succ, List.map_append, List.append_assoc]
      rfl
    rw [e]
    refine ih _ ⟨fun x hx => ?_, ?_, fun x hx t r => ?_, ?_⟩
    · simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      constructor
      · simp only [Iset, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        intro _
        omega
      · simp only [Iset, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun j hj => ?_, ?_⟩
        · rw [parent_other z0 k x j (by rintro rfl; omega)]
          exact hx.1 j hj
        · rw [parent_at]
          omega
    · intro x hx y hy e
      simp only [Sset, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx hy
      refine Subtype.ext (funext fun j => ?_)
      by_cases hj : j = k
      · subst hj
        exact Fin.ext (by rw [hx.2, hy.2])
      · have := congrArg (fun l : Line L z0 => l.1 j) e
        simpa only [parent_other z0 k _ j hj] using this
    · simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have kz : z0 ≠ k := by
        rintro rfl
        have := x.2
        omega
      show l1dist (siteR z0 hg (parent z0 k x) r) (siteR z0 hg x r) ≤ 1
      refine l1dist_one k (fun j hj => ?_) ?_
      · unfold siteR
        by_cases hjz : j = z0
        · subst hjz
          rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hjz, Function.update_of_ne hjz, parent_other z0 k x j hj]
      · unfold siteR
        rw [Function.update_of_ne (Ne.symm kz), Function.update_of_ne (Ne.symm kz), parent_at]
        unfold Close
        omega
    · have : Iset (L := L) z0 k c ∪ Sset z0 k (c + 1) = Iset z0 k (c + 1) := by
        ext x
        simp only [Iset, Sset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨a, b⟩ | ⟨a, b⟩)
          · exact ⟨a, by omega⟩
          · exact ⟨a, by omega⟩
        · rintro ⟨a, b⟩
          rcases Nat.lt_or_ge (x.1 k).val (c + 1) with h | h
          · exact Or.inl ⟨a, by omega⟩
          · exact Or.inr ⟨a, by omega⟩
      rw [this]
      exact h

lemma stages_upto (k : ℕ) (hk : k ≤ D)
    (rest : List (Finset (Line L z0) × (Line L z0 → Line L z0)))
    (h : Stages (PhiW (m := m) (B := B) z0 hg q) (Jset z0 k) rest) :
    Stages (PhiW (m := m) (B := B) z0 hg q) (Jset z0 0) (upto z0 k ++ rest) := by
  induction k generalizing rest with
  | zero => simpa [upto] using h
  | succ k ih =>
    have hk' : k < D := hk
    have e : upto (L := L) z0 (k + 1) ++ rest =
        upto z0 k ++ (inner z0 ⟨k, hk'⟩ (L ⟨k, hk'⟩ - 1) ++ rest) := by
      rw [upto, dif_pos hk', List.append_assoc]
    rw [e]
    refine ih (by omega) _ ?_
    have e0 : Jset (L := L) z0 k = Iset z0 ⟨k, hk'⟩ 0 := by
      ext x
      simp only [Jset, Iset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro a
        refine ⟨fun j hj => a j (le_of_lt hj), ?_⟩
        rw [a ⟨k, hk'⟩ le_rfl]
      · rintro ⟨a, b⟩ j hj
        rcases Nat.lt_or_ge k j.val with h | h
        · exact a j h
        · have : j = ⟨k, hk'⟩ := Fin.ext (by simp; omega)
          rw [this]; omega
    have e1 : Jset (L := L) z0 (k + 1) = Iset z0 ⟨k, hk'⟩ (L ⟨k, hk'⟩ - 1) := by
      ext x
      simp only [Jset, Iset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro a
        refine ⟨fun j hj => a j hj, ?_⟩
        have := (x.1 ⟨k, hk'⟩).isLt
        omega
      · rintro ⟨a, _⟩ j hj
        exact a j hj
    rw [e0]
    refine stages_inner z0 hg ⟨k, hk'⟩ _ _ ?_
    rw [← e1]
    exact h

def h0L (hpos : ∀ j, 0 < L j) : Line L z0 := ⟨fun j => ⟨0, hpos j⟩, rfl⟩

lemma stages_all (hpos : ∀ j, 0 < L j) :
    Stages (PhiW (m := m) (B := B) z0 hg q) {h0L z0 hpos} (upto z0 D) := by
  have e0 : Jset (L := L) z0 0 = {h0L z0 hpos} := by
    ext x
    simp only [Jset, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, forall_const,
      Finset.mem_singleton]
    constructor
    · intro a
      exact Subtype.ext (funext fun j => Fin.ext (a j))
    · rintro rfl j
      rfl
  have := stages_upto (m := m) (B := B) (q := q) z0 hg D le_rfl [] (by
    show Jset z0 D = Finset.univ
    ext x
    simp only [Jset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro j hj
    have := j.isLt
    omega)
  rwa [List.append_nil, e0] at this

end Place

end OptLocalHamSim.Dev.Ctl
end

section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace OptLocalHamSim.Dev.Ctl

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T5 OptLocalHamSim.Dev.T16

/-! ### Where the table entries are -/

section Entries

variable {D : ℕ} {L : Fin D → ℕ} (z0 : Fin D) (hpos : ∀ j, 0 < L j) {A B : ℕ}
  (x : Fin A → Site L)

noncomputable section

def lineOf (s : Site L) : Line L z0 :=
  ⟨Function.update s z0 ⟨0, hpos z0⟩, by rw [Function.update_self]⟩

def lidx (h : Line L z0) : ℕ := (Fintype.equivFin (Line L z0) h).val

def posKey (s : Site L) : ℕ := lidx z0 (lineOf z0 hpos s) * L z0 + (s z0).val

lemma lidx_inj : Function.Injective (lidx (L := L) z0) := fun a b h =>
  (Fintype.equivFin (Line L z0)).injective (Fin.ext h)

lemma key_split {ℓ a a' p p' : ℕ} (hp : p < ℓ) (hp' : p' < ℓ) (h : a * ℓ + p = a' * ℓ + p') :
    a = a' ∧ p = p' := by
  have hℓ : 0 < ℓ := by omega
  have h1 := congrArg (· % ℓ) h
  have h2 := congrArg (· / ℓ) h
  simp only [Nat.add_comm (_ * ℓ), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp,
    Nat.mod_eq_of_lt hp'] at h1
  simp only [Nat.add_comm (_ * ℓ), Nat.add_mul_div_right _ _ hℓ, Nat.div_eq_of_lt hp,
    Nat.div_eq_of_lt hp', Nat.zero_add] at h2
  exact ⟨h2, h1⟩

lemma posKey_eq (s : Site L) (h : Line L z0) (p : ℕ) (hp : p < L z0) :
    posKey z0 hpos s = lidx z0 h * L z0 + p ↔ lineOf z0 hpos s = h ∧ (s z0).val = p := by
  constructor
  · intro e
    obtain ⟨a, b⟩ := key_split (s z0).isLt hp e
    exact ⟨lidx_inj z0 a, b⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma site_eq_of {s s' : Site L} (h1 : lineOf z0 hpos s = lineOf z0 hpos s')
    (h2 : (s z0).val = (s' z0).val) : s = s' := by
  funext j
  by_cases hj : j = z0
  · subst hj
    exact Fin.ext h2
  · have := congrFun (congrArg Subtype.val h1) j
    unfold lineOf at this
    dsimp only at this
    rwa [Function.update_of_ne hj, Function.update_of_ne hj] at this

lemma posKey_inj {s s' : Site L} (h : posKey z0 hpos s = posKey z0 hpos s') : s = s' := by
  obtain ⟨a, b⟩ := (posKey_eq z0 hpos s (lineOf z0 hpos s') _ (s' z0).isLt).1 h
  exact site_eq_of z0 hpos a b

def lkey (l : Fin A) : ℕ := posKey z0 hpos (x l) * A + l.val

lemma lkey_inj : Function.Injective (lkey z0 hpos x) := by
  intro a b h
  unfold lkey at h
  exact Fin.ext (key_split a.isLt b.isLt h).2

def rank (l : Fin A) : ℕ := rk Finset.univ (lkey z0 hpos x) l

lemma rank_lt (l : Fin A) : rank z0 hpos x l < A := by
  have := rk_lt Finset.univ (lkey z0 hpos x) (Finset.mem_univ l)
  rwa [Finset.card_univ, Fintype.card_fin] at this

def flgv (l : Fin A) : ℕ :=
  rk (Finset.univ.filter fun l' => x l' = x l) (fun l' => l'.val) l

lemma flgv_lt_card (l : Fin A) :
    flgv x l < (Finset.univ.filter fun l' => x l' = x l).card :=
  rk_lt _ _ (by simp)

lemma flgv_inj {l l' : Fin A} (h : x l = x l') (e : flgv x l = flgv x l') : l = l' := by
  unfold flgv at e
  rw [← h] at e
  exact rk_injOn (Finset.univ.filter fun l'' => x l'' = x l) (fun l'' => l''.val)
    (fun a _ b _ hab => Fin.ext hab) (by simp) (by simp [h]) e

lemma klt {l' l : Fin A} :
    lkey z0 hpos x l' < lkey z0 hpos x l ↔
      posKey z0 hpos (x l') < posKey z0 hpos (x l) ∨ (x l' = x l ∧ l' < l) := by
  unfold lkey
  have a := l'.isLt
  have b := l.isLt
  rcases lt_trichotomy (posKey z0 hpos (x l')) (posKey z0 hpos (x l)) with c | c | c
  · have : (posKey z0 hpos (x l') + 1) * A ≤ posKey z0 hpos (x l) * A :=
      Nat.mul_le_mul_right _ c
    rw [Nat.add_mul, one_mul] at this
    exact ⟨fun _ => Or.inl c, fun _ => by omega⟩
  · have e := posKey_inj z0 hpos c
    rw [c]
    constructor
    · exact fun h => Or.inr ⟨e, Fin.lt_def.2 (by omega)⟩
    · rintro (h | ⟨_, h⟩)
      · omega
      · rw [Fin.lt_def] at h
        omega
  · have : (posKey z0 hpos (x l) + 1) * A ≤ posKey z0 hpos (x l') * A :=
      Nat.mul_le_mul_right _ c
    rw [Nat.add_mul, one_mul] at this
    refine ⟨fun h => by omega, ?_⟩
    rintro (h | ⟨h, _⟩)
    · omega
    · rw [h] at c
      omega

/-- The number of entries before the key `K`. -/
def below (K : ℕ) : ℕ := (Finset.univ.filter fun l => posKey z0 hpos (x l) < K).card

/-- The number of entries at the key `K`. -/
def atK (K : ℕ) : ℕ := (Finset.univ.filter fun l => posKey z0 hpos (x l) = K).card

lemma below_succ (K : ℕ) : below z0 hpos x (K + 1) = below z0 hpos x K + atK z0 hpos x K := by
  unfold below atK
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext l
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · refine Finset.disjoint_filter.2 fun l _ h => ?_
    omega

lemma below_le (K : ℕ) : below z0 hpos x K ≤ A :=
  le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_univ, Fintype.card_fin])

lemma rank_eq (l : Fin A) :
    rank z0 hpos x l = below z0 hpos x (posKey z0 hpos (x l)) + flgv x l := by
  unfold rank rk below flgv rk
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext l'
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [klt]
    rfl
  · refine Finset.disjoint_left.2 fun l' h1 h2 => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h2.1] at h1
    exact lt_irrefl _ h1

/-- Where entry `l` is: its line, its position on the line, its index at the site. -/
def loc (l : Fin A) : Line L z0 × ℕ × ℕ :=
  (lineOf z0 hpos (x l), (x l z0).val, flgv x l)

lemma loc_inj : Function.Injective (loc z0 hpos x) := by
  intro a b h
  simp only [loc, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact flgv_inj x (site_eq_of z0 hpos h1 h2) h3

lemma loc_iff (h : Line L z0) (p b : ℕ) (hp : p < L z0) (l : Fin A) :
    loc z0 hpos x l = (h, p, b) ↔ b < atK z0 hpos x (lidx z0 h * L z0 + p) ∧
      rank z0 hpos x l = below z0 hpos x (lidx z0 h * L z0 + p) + b := by
  set K := lidx z0 h * L z0 + p with hK
  have fib : ∀ l0 : Fin A, posKey z0 hpos (x l0) = K →
      (Finset.univ.filter fun l' => x l' = x l0) =
        Finset.univ.filter fun l' => posKey z0 hpos (x l') = K := by
    intro l0 e
    ext l'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun a => by rw [a, e], fun a => posKey_inj z0 hpos (a.trans e.symm)⟩
  have pk : ∀ l0 : Fin A, posKey z0 hpos (x l0) = K → rank z0 hpos x l0 =
      below z0 hpos x K + flgv x l0 := by
    intro l0 e
    rw [rank_eq, e]
  constructor
  · intro e
    simp only [loc, Prod.mk.injEq] at e
    obtain ⟨h1, h2, h3⟩ := e
    have k : posKey z0 hpos (x l) = K := (posKey_eq z0 hpos _ h p hp).2 ⟨h1, h2⟩
    refine ⟨?_, by rw [pk l k, h3]⟩
    have := flgv_lt_card x l
    rw [fib l k, h3] at this
    exact this
  · rintro ⟨hb, hr⟩
    obtain ⟨l0, hl0, e0⟩ := rk_surj (Finset.univ.filter fun l' => posKey z0 hpos (x l') = K)
      (fun l' : Fin A => l'.val) (fun a _ b _ hab => Fin.ext hab) hb
    have k0 : posKey z0 hpos (x l0) = K := (Finset.mem_filter.1 hl0).2
    have f0 : flgv x l0 = b := by
      unfold flgv
      rw [fib l0 k0]
      exact e0
    have : l = l0 := by
      have inj : Set.InjOn (rank z0 hpos x) (Finset.univ : Finset (Fin A)) :=
        rk_injOn _ _ (lkey_inj z0 hpos x).injOn
      exact inj (Finset.mem_univ _) (Finset.mem_univ _) (by rw [hr, pk l0 k0, f0])
    subst this
    obtain ⟨h1, h2⟩ := (posKey_eq z0 hpos _ h p hp).1 k0
    simp only [loc, h1, h2, f0]

/-! ### The numbering of the entries by address bits -/

variable {a : ℕ} (hA : A = 2 ^ a)

def bitsVal (β : Fin a → Bool) : ℕ :=
  bval (fun (_ : Unit) i => if h : i < a then β ⟨i, h⟩ else false) () a

lemma bitsVal_lt (β : Fin a → Bool) : bitsVal β < 2 ^ a := bval_lt _ _ _

lemma bitsVal_testBit (β : Fin a → Bool) (i : Fin a) : (bitsVal β).testBit i.val = β i := by
  unfold bitsVal
  rw [testBit_bval, decide_eq_true i.isLt, Bool.true_and, dif_pos i.isLt]

def bitsEquiv : (Fin a → Bool) ≃ Fin A :=
  Equiv.ofBijective (fun β => ⟨bitsVal β, by rw [hA]; exact bitsVal_lt β⟩) (by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun β γ h => ?_, by simp [hA]⟩
    funext i
    rw [← bitsVal_testBit β i, ← bitsVal_testBit γ i]
    exact congrArg (fun v => v.testBit i.val) (Fin.val_eq_of_eq h))

def rankEquiv : Fin A ≃ Fin A :=
  Equiv.ofBijective (fun l => ⟨rank z0 hpos x l, rank_lt z0 hpos x l⟩) (by
    refine Finite.injective_iff_bijective.1 fun a b h => ?_
    have inj : Set.InjOn (rank z0 hpos x) (Finset.univ : Finset (Fin A)) :=
      rk_injOn _ _ (lkey_inj z0 hpos x).injOn
    exact inj (Finset.mem_univ _) (Finset.mem_univ _) (Fin.val_eq_of_eq h))

def entE : (Fin a → Bool) ≃ Fin A := (bitsEquiv hA).trans (rankEquiv z0 hpos x).symm

lemma rank_entE (β : Fin a → Bool) : rank z0 hpos x (entE z0 hpos x hA β) = bitsVal β := by
  have : rankEquiv z0 hpos x (entE z0 hpos x hA β) = bitsEquiv hA β := by
    unfold entE
    rw [Equiv.trans_apply, Equiv.apply_symm_apply]
  exact Fin.val_eq_of_eq this

end

end Entries

/-! ### Rotated records -/

section Rot

variable {m B : ℕ} {H : Type} [Fintype H] [DecidableEq H] {P : Prm} [NeZero P.n]

/-- The record seen by segment `g` after `t` steps. -/
def seen (P : Prm) (t g : ℕ) : ℕ := if g ≤ t then t - g else P.Nr - (g - t)

lemma trot_seen (t g off : ℕ) (hg : g ≤ P.Nr) (T : Tp m B)
    (hT : T ∈ recTapes (m := m) (B := B)) (h : H) (s : Ix m B H P → Bool) :
    trot (recTapes (m := m) (B := B)) (P.w * t) s (T, h, sb P g + (off : ZMod P.n)) =
      s (T, h, rec P (seen P t g) off) := by
  unfold trot
  rw [if_pos hT]
  congr 2
  show (h, sb P g + (off : ZMod P.n) - ((P.w * t : ℕ) : ZMod P.n)) = (h, rec P (seen P t g) off)
  congr 1
  have hn : ((P.Nr * P.w : ℕ) : ZMod P.n) = 0 := ZMod.natCast_self P.n
  unfold sb rec seen
  split_ifs with c
  · rw [Nat.sub_mul]
    rw [Nat.cast_sub (Nat.mul_le_mul_right _ c)]
    push_cast
    ring
  · have h1 : g - t ≤ P.Nr := by omega
    rw [Nat.sub_mul, Nat.cast_sub (Nat.mul_le_mul_right _ h1), hn, Nat.sub_mul,
      Nat.cast_sub (Nat.mul_le_mul_right _ (by omega : t ≤ g))]
    push_cast
    ring

lemma trot_other (S : Finset (Tp m B)) (k : ℕ) (s : Ix m B H P → Bool) (T : Tp m B)
    (hT : T ∉ S) (h : H) (r : ZMod P.n) : trot S k s (T, h, r) = s (T, h, r) := by
  unfold trot
  rw [if_neg hT]

lemma trotInv_trot (S : Finset (Tp m B)) (k : ℕ) (s : Ix m B H P → Bool) :
    trotInv S k (trot S k s) = s := by
  funext x
  unfold trot trotInv
  by_cases h : x.1 ∈ S
  · simp [h]
  · simp [h]

lemma nrec (T : Tp m B) (hT : Clean T) : T ∉ recTapes (m := m) (B := B) := by
  cases T <;> simp [Clean] at hT <;> simp [recTapes]

lemma nrecS (T : Tp m B) (hT : IsSig T) : T ∉ recTapes (m := m) (B := B) := by
  cases T <;> simp [IsSig] at hT <;> simp [recTapes]

end Rot

end OptLocalHamSim.Dev.Ctl
end

section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace OptLocalHamSim.Dev.Ctl

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T5 OptLocalHamSim.Dev.T16
open scoped Matrix

/-- The structural hypotheses on the parameters. -/
structure Setup {D q : ℕ} (L : Fin D → ℕ) (z0 : Fin D) (P : Prm) (m B a Pp : ℕ)
    (d : LCUData (Dat L q → Bool)) (x : Fin d.A → Site L) : Prop where
  hpos : ∀ j, 0 < L j
  geo : Geo L z0 P Pp
  good : P.Good m
  hA : d.A = 2 ^ a
  hBx : ∀ y : Site L, (Finset.univ.filter fun l => x l = y).card ≤ B
  Pa : P.a = a
  Pm : P.mj = d.m
  PN : P.N = d.N
  Pr : P.r = d.r
  Pp_eq : P.p = d.p
  Pt : 2 ^ P.nt = d.Lb
  Nr_big : per m * P.N + 2 * P.G + 1 ≤ P.Nr
  G_lt : P.G < L z0

section

variable {D q m B a Pp : ℕ} {L : Fin D → ℕ} {z0 : Fin D} {P : Prm} [NeZero P.n]
variable {d : LCUData (Dat L q → Bool)} {x : Fin d.A → Site L}
variable (S : Setup L z0 P m B a Pp d x)

noncomputable section

abbrev h0S : Line L z0 := h0L z0 S.hpos

abbrev Φs : Ix m B (Line L z0) P → Wire L q (KsN Pp + KwN m B Pp) := PhiW z0 S.geo q

def stages : List (Finset (Line L z0) × (Line L z0 → Line L z0)) := upto z0 D

def preS : (Ix m B (Line L z0) P → Bool) → (Ix m B (Line L z0) P → Bool) :=
  preF (mach (m := m) (B := B) (q := q) z0 S.geo) S.good (h0S S) (stages (z0 := z0) (L := L))

include S in
lemma preSCl : Cl (Φs (m := m) (B := B) (q := q) S) Set.univ
    (preD m P (stages (z0 := z0) (L := L)).length) (preS (m := m) (B := B) S) := by
  refine preCl (mach (m := m) (B := B) (q := q) z0 S.geo) S.good (h0S S) ?_ _
    (stages_all (m := m) (B := B) (q := q) z0 S.geo S.hpos)
  have := S.good.r_le
  have := S.good.N_lt
  omega

/-- The numbers of entries at the positions, and before them. -/
def cnS (h : Line L z0) (g i : ℕ) : ℕ :=
  if g * P.w + i < L z0 then atK z0 S.hpos x (lidx z0 h * L z0 + (g * P.w + i)) else 0

def RkS (h : Line L z0) (g i : ℕ) : ℕ :=
  below z0 S.hpos x (lidx z0 h * L z0 + min (g * P.w + i) (L z0))

lemma cnS_le (h : Line L z0) (g i : ℕ) : cnS (P := P) S h g i ≤ B := by
  unfold cnS
  split_ifs with c
  swap
  · exact Nat.zero_le _
  unfold atK
  set K := lidx z0 h * L z0 + (g * P.w + i)
  rcases Finset.eq_empty_or_nonempty
      (Finset.univ.filter fun l => posKey z0 S.hpos (x l) = K) with e | ⟨l0, hl0⟩
  · rw [e]; exact Nat.zero_le _
  · refine le_trans (Finset.card_le_card fun l hl => ?_) (S.hBx (x l0))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl hl0 ⊢
    exact posKey_inj z0 S.hpos (hl.trans hl0.symm)

include S in
lemma segData : SegData (B := B) (P := P) (cnS S) (RkS S) where
  le h g _ i _ := cnS_le S h g i
  step h g _ i _ := by
    unfold RkS cnS
    rcases Nat.lt_or_ge (g * P.w + i) (L z0) with c | c
    · rw [if_pos c, min_eq_left c.le, min_eq_left (show g * P.w + (i + 1) ≤ L z0 by omega),
        show lidx z0 h * L z0 + (g * P.w + (i + 1)) = lidx z0 h * L z0 + (g * P.w + i) + 1 by
          omega, below_succ]
    · rw [if_neg (by omega), min_eq_right c, min_eq_right (show L z0 ≤ g * P.w + (i + 1) by omega),
        Nat.add_zero]

def decS : (Ix m B (Line L z0) P → Bool) → (Ix m B (Line L z0) P → Bool) :=
  Classical.choose (dec_exists (m := m) (B := B) (mach (m := m) (B := B) (q := q) z0 S.geo)
    S.good (cnS S) (RkS S) (segData (B := B) S))

lemma decSCl : Cl (Φs (m := m) (B := B) (q := q) S) Set.univ (segDe B P + 1)
    (decS (m := m) (B := B) S) :=
  (Classical.choose_spec (dec_exists (m := m) (B := B) (mach (m := m) (B := B) (q := q) z0 S.geo)
    S.good (cnS S) (RkS S) (segData (B := B) S))).1

lemma decS_spec : Decodes (cnS S) (RkS S) (decS (m := m) (B := B) S) :=
  (Classical.choose_spec (dec_exists (m := m) (B := B) (mach (m := m) (B := B) (q := q) z0 S.geo)
    S.good (cnS S) (RkS S) (segData (B := B) S))).2

/-- The number of time steps that do something. -/
def Tact (P : Prm) (m : ℕ) : ℕ := per m * P.N + P.G

def Xt (X : Ix m B (Line L z0) P → Bool) (t : ℕ) : Ix m B (Line L z0) P → Bool :=
  trot (recTapes (m := m) (B := B)) (P.w * t) X

lemma Xt_other (X : Ix m B (Line L z0) P → Bool) (t : ℕ) (T : Tp m B)
    (hT : Clean T ∨ IsSig T) (h : Line L z0) (r : ZMod P.n) : Xt X t (T, h, r) = X (T, h, r) := by
  refine trot_other _ _ _ _ ?_ _ _
  rcases hT with h | h
  exacts [nrec T h, nrecS T h]

lemma Xt_succ (X : Ix m B (Line L z0) P → Bool) (t : ℕ) :
    trot (recTapes (m := m) (B := B)) P.w (Xt X t) = Xt X (t + 1) := by
  unfold Xt
  rw [trot_add, Nat.mul_add, mul_one]

section State

variable (s0 X : Ix m B (Line L z0) P → Bool) (hR : Rec (h0S S) s0 X)

include hR

lemma decClean (t : ℕ) : DecClean (Xt X t) := by
  intro h r
  have c : ∀ T : Tp m B, Clean T → Xt X t (T, h, r) = false := fun T hT => by
    rw [Xt_other X t T (Or.inl hT)]
    exact hR.clean _ _ _ hT
  exact ⟨c _ trivial, fun b => c _ trivial, fun b => c _ trivial⟩

lemma flags_false (t : ℕ) (T : Tp m B) (hT : Clean T) (h : Line L z0) (r : ZMod P.n) :
    Xt X t (T, h, r) = false := by
  rw [Xt_other X t T (Or.inl hT)]
  exact hR.clean _ _ _ hT

omit hR in
def Act (v : ℕ) : Bool := !(dd P (sigX (h0S S) s0) v) && sigX (h0S S) s0 v

omit hR in
def lam (v : ℕ) : Fin d.A :=
  entE z0 S.hpos x S.hA fun j : Fin a => s0 (.sA, h0S S, rec P (per m * v) j.val)

omit hR in
include S in
lemma seen_lt (t g : ℕ) (ht : t ≤ Tact P m) (hg : g < P.G) : seen P t g < P.Nr := by
  have := S.Nr_big
  unfold Tact at ht
  unfold seen
  split_ifs <;> omega

omit hR in
include S in
/-- A record with a nonzero content that is seen at time `t` is a slot record. -/
lemma seen_slot (t g k v : ℕ) (hg : g < P.G) (hk : k < per m) (hv : v < P.N)
    (ht : t ≤ Tact P m) : seen P t g = per m * v + k ↔ t = per m * v + k + g := by
  have h1 := S.Nr_big
  have h2 : per m * v + per m ≤ per m * P.N := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hv
  unfold Tact at ht
  unfold seen
  split_ifs <;> omega

omit hR in
lemma per_div (v k : ℕ) (hk : k < per m) :
    (per m * v + k) / per m = v ∧ (per m * v + k) % per m = k := by
  have : 0 < per m := by omega
  rw [Nat.mul_add_div this, Nat.div_eq_of_lt hk, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  exact ⟨rfl, rfl⟩

omit hR in
lemma per_pos (m : ℕ) : 0 < per m := by unfold per; omega

omit hR in
lemma isMain_iff (τ : ℕ) : isMain m P τ = true ↔ ∃ v < P.N, τ = per m * v := by
  unfold isMain
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨τ / per m, h2, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h1)).symm⟩
  · rintro ⟨v, hv, rfl⟩
    have := per_div (m := m) v 0 (per_pos m)
    rw [Nat.add_zero] at this
    rw [this.1, this.2]
    exact ⟨rfl, hv⟩

omit hR in
lemma isMain_slot (v : ℕ) (hv : v < P.N) : isMain m P (per m * v) = true :=
  (isMain_iff _).2 ⟨v, hv, rfl⟩

lemma slot_lt (v : ℕ) (hv : v < P.N) : per m * v < P.Nr := by
  have := S.Nr_big
  have : per m * v ≤ per m * P.N := Nat.mul_le_mul_left _ hv.le
  omega

lemma Xt_rec (t g off : ℕ) (hg : g < P.G) (T : Tp m B) (hT : T ∈ recTapes (m := m) (B := B))
    (h : Line L z0) : Xt X t (T, h, sb P g + (off : ZMod P.n)) = X (T, h, rec P (seen P t g) off) :=
  trot_seen t g off (le_trans hg.le S.good.G_le) T hT h X

/-- The bits of the address and the rank. -/
lemma addr_iff (v : ℕ) (K : ℕ) (hK : K < 2 ^ a) :
    (∀ j < P.a, s0 (.sA, h0S S, rec P (per m * v) j) = K.testBit j) ↔
      rank z0 S.hpos x (lam S s0 v) = K := by
  unfold lam
  rw [rank_entE]
  constructor
  · intro h
    refine Nat.eq_of_testBit_eq fun i => ?_
    rcases Nat.lt_or_ge i a with c | c
    · rw [bitsVal_testBit _ ⟨i, c⟩]
      exact h i (by rw [S.Pa]; exact c)
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsVal_lt _)
          (Nat.pow_le_pow_right (by omega) c)),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hK (Nat.pow_le_pow_right (by omega) c))]
  · intro e j hj
    rw [← e]
    rw [S.Pa] at hj
    exact (bitsVal_testBit (fun j : Fin a => s0 (.sA, h0S S, rec P (per m * v) j.val))
      ⟨j, hj⟩).symm

lemma flag_iff (t g i : ℕ) (ht : t ≤ Tact P m) (hg : g < P.G) (hi : i < P.w) (h : Line L z0)
    (b : Fin B) :
    decS (m := m) (B := B) S (Xt X t) (.F b, h, sb P g + (i : ZMod P.n)) = true ↔
      ∃ v < P.N, t = per m * v + g ∧ Act S s0 v = true ∧
        loc z0 S.hpos x (lam S s0 v) = (h, g * P.w + i, b.val) := by
  have aw := S.good.a_lt
  rw [(decS_spec (m := m) (B := B) S).flag _ (decClean S s0 X hR t) b h g hg i hi,
    flags_false S s0 X hR t (.F b) trivial, Bool.false_xor]
  unfold Ev
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
  have eI : Xt X t (.rI, h, sb P g + (P.a : ZMod P.n)) =
      (isMain m P (seen P t g) && (!(dd P (sigX (h0S S) s0) (seen P t g / per m)) &&
        sigX (h0S S) s0 (seen P t g / per m))) := by
    rw [Xt_rec S s0 X hR t g _ hg .rI (by simp [recTapes])]
    exact hR.rI _ _ _ (seen_lt S t g ht hg) aw
  have eA : ∀ j < P.a, Xt X t (.rA, h, sb P g + (j : ZMod P.n)) =
      (isMain m P (seen P t g) && decide (j < P.a) &&
        s0 (.sA, h0S S, rec P (seen P t g) j)) := by
    intro j hj
    rw [Xt_rec S s0 X hR t g _ hg .rA (by simp [recTapes])]
    exact hR.rA _ _ _ (seen_lt S t g ht hg) (lt_trans hj aw)
  -- the rank range of the position
  have range : b.val < cnS (P := P) S h g i → g * P.w + i < L z0 ∧
      RkS (P := P) S h g i = below z0 S.hpos x (lidx z0 h * L z0 + (g * P.w + i)) ∧
      b.val < atK z0 S.hpos x (lidx z0 h * L z0 + (g * P.w + i)) ∧
      RkS (P := P) S h g i + b.val < 2 ^ a := by
    intro hb
    unfold cnS at hb
    split_ifs at hb with c
    · have e : RkS (P := P) S h g i =
          below z0 S.hpos x (lidx z0 h * L z0 + (g * P.w + i)) := by
        unfold RkS
        rw [min_eq_left c.le]
      refine ⟨c, e, hb, ?_⟩
      have h1 := below_le z0 S.hpos x (lidx z0 h * L z0 + (g * P.w + i) + 1)
      rw [below_succ] at h1
      rw [e, ← S.hA]
      omega
    · omega
  constructor
  · rintro ⟨hb, hI, hbits⟩
    rw [eI, Bool.and_eq_true] at hI
    obtain ⟨hm, hact⟩ := hI
    obtain ⟨v, hv, ev⟩ := (isMain_iff _).1 hm
    have dv : seen P t g / per m = v := by
      have := per_div (m := m) v 0 (per_pos m)
      rw [Nat.add_zero] at this
      rw [ev, this.1]
    have et : t = per m * v + g := by
      have := (seen_slot S t g 0 v hg (per_pos m) hv ht).1 (by rw [Nat.add_zero]; exact ev)
      rwa [Nat.add_zero] at this
    obtain ⟨c, eR, hb', hK⟩ := range hb
    refine ⟨v, hv, et, by rw [dv] at hact; exact hact, ?_⟩
    rw [loc_iff z0 S.hpos x h _ _ c]
    refine ⟨hb', ?_⟩
    rw [← eR]
    refine (addr_iff S s0 X hR v _ hK).1 fun j hj => ?_
    have := hbits j hj
    rwa [eA j hj, hm, decide_eq_true hj, Bool.true_and, Bool.true_and, ev] at this
  · rintro ⟨v, hv, et, hact, hloc⟩
    have es : seen P t g = per m * v := by
      have := (seen_slot S t g 0 v hg (per_pos m) hv ht).2 (by rw [Nat.add_zero]; exact et)
      rwa [Nat.add_zero] at this
    have hm : isMain m P (seen P t g) = true := by rw [es]; exact isMain_slot v hv
    have c : g * P.w + i < L z0 := by
      have := congrArg (fun r => r.2.1) hloc
      simp only [loc] at this
      rw [← this]
      exact (x _ z0).isLt
    obtain ⟨hb', hr⟩ := (loc_iff z0 S.hpos x h _ _ c _).1 hloc
    have hb : b.val < cnS (P := P) S h g i := by
      unfold cnS
      rw [if_pos c]
      exact hb'
    obtain ⟨_, eR, _, hK⟩ := range hb
    refine ⟨hb, ?_, fun j hj => ?_⟩
    · have dv : seen P t g / per m = v := by
        have := per_div (m := m) v 0 (per_pos m)
        rw [Nat.add_zero] at this
        rw [es, this.1]
      rw [eI, hm, Bool.true_and, dv]
      exact hact
    · rw [eA j hj, hm, decide_eq_true hj, Bool.true_and, Bool.true_and, es]
      rw [← eR] at hr
      exact (addr_iff S s0 X hR v _ hK).2 hr j hj

lemma fc_iff (t g i : ℕ) (ht : t ≤ Tact P m) (hg : g < P.G) (hi : i < P.w) (h : Line L z0)
    (κ : Fin m) :
    decS (m := m) (B := B) S (Xt X t) (.fc κ, h, sb P g + (i : ZMod P.n)) = true ↔
      ∃ v < P.N, t = per m * v + (2 * κ.val + 2) + g ∧
        qq P (sigX (h0S S) s0) (v + 1) = true := by
  have hk : 2 * κ.val + 2 < per m := by
    have := κ.isLt
    unfold per
    omega
  rw [(decS_spec (m := m) (B := B) S).ctl _ (decClean S s0 X hR t),
    flags_false S s0 X hR t (.fc κ) trivial, Bool.false_xor,
    Xt_rec S s0 X hR t g _ hg (.rC κ) (by simp [recTapes]),
    hR.rC _ _ _ _ (seen_lt S t g ht hg) hi, Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨⟨hv, hr⟩, hq⟩
    refine ⟨seen P t g / per m, hv, ?_, hq⟩
    refine (seen_slot S t g _ _ hg hk hv ht).1 ?_
    rw [← hr, Nat.div_add_mod]
  · rintro ⟨v, hv, et, hq⟩
    have es := (seen_slot S t g _ v hg hk hv ht).2 et
    obtain ⟨d1, d2⟩ := per_div (m := m) v _ hk
    rw [es, d1, d2]
    exact ⟨⟨hv, rfl⟩, hq⟩

/-- Decoding twice does nothing. -/
lemma dec_dec (t : ℕ) : decS (m := m) (B := B) S (decS (m := m) (B := B) S (Xt X t)) = Xt X t := by
  set Y := Xt X t with hY
  set F := decS (m := m) (B := B) S with hF
  have dc : DecClean Y := decClean S s0 X hR t
  have spec := decS_spec (m := m) (B := B) S
  rw [← hF] at spec
  have keep : ∀ T : Tp m B, (∀ b, T ≠ .F b) → (∀ κ, T ≠ .fc κ) → ∀ h r,
      F Y (T, h, r) = Y (T, h, r) := fun T a b h r => spec.rest _ dc T h r a b
  have dc' : DecClean (F Y) := by
    intro h r
    obtain ⟨a1, a2, a3⟩ := dc h r
    exact ⟨(keep _ (by simp) (by simp) h r).trans a1,
      fun b => (keep _ (by simp) (by simp) h r).trans (a2 b),
      fun b => (keep _ (by simp) (by simp) h r).trans (a3 b)⟩
  funext ⟨T, h, r⟩
  by_cases hTF : ∃ b, T = .F b
  · obtain ⟨b, rfl⟩ := hTF
    by_cases hr : ∃ g < P.G, ∃ i < P.w, r = sb P g + (i : ZMod P.n)
    · obtain ⟨g, hg, i, hi, rfl⟩ := hr
      rw [spec.flag _ dc' b h g hg i hi, spec.flag _ dc b h g hg i hi]
      have ev : Ev h (sb P g) (cnS S h g) (RkS S h g) (F Y) i b.val =
          Ev h (sb P g) (cnS S h g) (RkS S h g) Y i b.val := by
        unfold Ev
        simp only [keep .rI (by simp) (by simp), keep .rA (by simp) (by simp)]
      rw [ev, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · have off : ∀ g < P.G, ∀ i < P.w, r ≠ sb P g + (i : ZMod P.n) :=
        fun g hg i hi e => hr ⟨g, hg, i, hi, e⟩
      rw [spec.flagOff _ dc' b h r off, spec.flagOff _ dc b h r off]
  by_cases hTc : ∃ κ, T = .fc κ
  · obtain ⟨κ, rfl⟩ := hTc
    rw [spec.ctl _ dc', spec.ctl _ dc, keep (.rC κ) (by simp) (by simp), Bool.xor_assoc,
      Bool.xor_self, Bool.xor_false]
  have a : ∀ b, T ≠ .F b := fun b e => hTF ⟨b, e⟩
  have b : ∀ κ, T ≠ .fc κ := fun κ e => hTc ⟨κ, e⟩
  rw [spec.rest _ dc' T h r a b, keep T a b]

end State

end

end

end OptLocalHamSim.Dev.Ctl
end

section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace OptLocalHamSim.Dev.Ctl

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T5 OptLocalHamSim.Dev.T16
open scoped Matrix

section

variable {D q m B a Pp : ℕ} {L : Fin D → ℕ} {z0 : Fin D} {P : Prm} [NeZero P.n]
variable {d : LCUData (Dat L q → Bool)} {x : Fin d.A → Site L}
variable (S : Setup L z0 P m B a Pp d x)

noncomputable section

/-! ### The data of the phases -/

def zcS (h : Line L z0) (g i : ℕ) (b : Fin B) : ℂ :=
  ∏ l ∈ Finset.univ.filter (fun l => loc z0 S.hpos x l = (h, g * P.w + i, b.val)), d.χ l

def zzS (h : Line L z0) (g i : ℕ) (b : Fin B) (β : ℕ) : ℂ :=
  ∏ l ∈ Finset.univ.filter (fun l => loc z0 S.hpos x l = (h, g * P.w + i, b.val)), d.zfac l β

lemma filter_loc (l : Fin d.A) (h : Line L z0) (p b : ℕ) (e : loc z0 S.hpos x l = (h, p, b)) :
    (Finset.univ.filter fun l' => loc z0 S.hpos x l' = (h, p, b)) = {l} := by
  ext l'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun a => loc_inj z0 S.hpos x (a.trans e.symm), fun a => a ▸ e⟩

variable (s0 X : Ix m B (Line L z0) P → Bool) (hR : Rec (h0S S) s0 X)

/-- The signal at offset `off` of tape `T` for slot `v`. -/
def sg (T : Tp m B) (v off : ℕ) : Bool := s0 (T, h0S S, rec P (per m * v) off)

def Qv (v : ℕ) : ℂ :=
  Dph (d.χ (lam S s0 v)) (sg S s0 .sY v 0) (sg S s0 .sY v 0) *
    ∏ β ∈ Finset.range P.mj,
      if sg S s0 .sJ v β then
        Dph (d.zfac (lam S s0 v) β) (sg S s0 .sZ v β) (sg S s0 .sZ v β) else 1

def Cond (t g i : ℕ) (h : Line L z0) (b : Fin B) (v : ℕ) : Prop :=
  t = per m * v + g ∧ Act S s0 v = true ∧
    loc z0 S.hpos x (lam S s0 v) = (h, g * P.w + i, b.val)

instance (t g i : ℕ) (h : Line L z0) (b : Fin B) (v : ℕ) :
    Decidable (Cond S s0 t g i h b v) := by unfold Cond; infer_instance

include hR

lemma term (t g i : ℕ) (ht : t ≤ Tact P m) (hg : g < P.G) (hi : i < P.w) (h : Line L z0)
    (b : Fin B) :
    (let Y := decS (m := m) (B := B) S (Xt X t)
     if b.val < cnS (P := P) S h g i ∧ Y (.F b, h, sb P g + (i : ZMod P.n)) then
      Dph (zcS S h g i b) (Y (.rY, h, sb P g + (i : ZMod P.n)))
          (Y (.rY, h, sb P g + (i : ZMod P.n))) *
        ∏ β ∈ Finset.range P.mj,
          if Y (.rJ, h, sb P g + (β : ZMod P.n)) then
            Dph (zzS S h g i b β) (Y (.rZ, h, sb P g + (β : ZMod P.n)))
              (Y (.rZ, h, sb P g + (β : ZMod P.n)))
          else 1
     else 1) =
      ∏ v ∈ Finset.range P.N, if Cond S s0 t g i h b v then Qv S s0 v else 1 := by
  dsimp only
  have spec := decS_spec (m := m) (B := B) S
  have dc := decClean S s0 X hR t
  have flag := flag_iff S s0 X hR t g i ht hg hi h b
  by_cases ex : ∃ v < P.N, Cond S s0 t g i h b v
  swap
  · rw [if_neg, Finset.prod_eq_one]
    · intro v hv
      exact if_neg fun c => ex ⟨v, Finset.mem_range.1 hv, c⟩
    · rintro ⟨_, hf⟩
      exact ex (flag.1 hf)
  obtain ⟨v, hv, c⟩ := ex
  obtain ⟨et, hact, hloc⟩ := c
  have c : Cond S s0 t g i h b v := ⟨et, hact, hloc⟩
  have hf := flag.2 ⟨v, hv, c⟩
  have pos : g * P.w + i < L z0 := by
    have := congrArg (fun r => r.2.1) hloc
    simp only [loc] at this
    rw [← this]
    exact (x _ z0).isLt
  have hb : b.val < cnS (P := P) S h g i := by
    unfold cnS
    rw [if_pos pos]
    exact ((loc_iff z0 S.hpos x h _ _ pos _).1 hloc).1
  have others : ∀ v' ∈ Finset.range P.N, v' ≠ v →
      (if Cond S s0 t g i h b v' then Qv S s0 v' else 1) = 1 := by
    intro v' _ hne
    refine if_neg fun c' => hne ?_
    have e : per m * v' = per m * v := by
      have := c'.1
      omega
    exact Nat.eq_of_mul_eq_mul_left (per_pos m) e
  rw [if_pos ⟨hb, hf⟩, Finset.prod_eq_single v others
    (fun h => absurd (Finset.mem_range.2 hv) h), if_pos c]
  have es : seen P t g = per m * v := by
    have := (seen_slot S t g 0 v hg (per_pos m) hv ht).2 (by rw [Nat.add_zero]; exact et)
    rwa [Nat.add_zero] at this
  have hm : isMain m P (per m * v) = true := isMain_slot v hv
  have rest : ∀ T : Tp m B, T ∈ recTapes (m := m) (B := B) → (∀ b, T ≠ .F b) →
      (∀ κ, T ≠ .fc κ) → ∀ off : ℕ, decS (m := m) (B := B) S (Xt X t)
        (T, h, sb P g + (off : ZMod P.n)) = X (T, h, rec P (per m * v) off) := by
    intro T hT a1 a2 off
    rw [spec.rest _ dc T h _ a1 a2, Xt_rec S s0 X hR t g off hg T hT h, es]
  have slt : per m * v < P.Nr := slot_lt S s0 X hR v hv
  have mj := S.good.mj_lt
  have eY : decS (m := m) (B := B) S (Xt X t) (.rY, h, sb P g + (i : ZMod P.n)) =
      sg S s0 .sY v 0 := by
    rw [rest .rY (by simp [recTapes]) (by simp) (by simp), hR.rY _ _ _ slt hi, hm, Bool.true_and]
    rfl
  have eJ : ∀ β < P.mj, decS (m := m) (B := B) S (Xt X t)
      (.rJ, h, sb P g + (β : ZMod P.n)) = sg S s0 .sJ v β := by
    intro β hβ
    rw [rest .rJ (by simp [recTapes]) (by simp) (by simp),
      hR.rJ _ _ _ slt (lt_trans hβ mj), hm, decide_eq_true hβ, Bool.true_and, Bool.true_and]
    rfl
  have eZ : ∀ β < P.mj, decS (m := m) (B := B) S (Xt X t)
      (.rZ, h, sb P g + (β : ZMod P.n)) = sg S s0 .sZ v β := by
    intro β hβ
    rw [rest .rZ (by simp [recTapes]) (by simp) (by simp),
      hR.rZ _ _ _ slt (lt_trans hβ mj), hm, decide_eq_true hβ, Bool.true_and, Bool.true_and]
    rfl
  have ec : zcS S h g i b = d.χ (lam S s0 v) := by
    unfold zcS
    rw [filter_loc S _ _ _ _ hloc, Finset.prod_singleton]
  have ez : ∀ β, zzS S h g i b β = d.zfac (lam S s0 v) β := by
    intro β
    unfold zzS
    rw [filter_loc S _ _ _ _ hloc, Finset.prod_singleton]
  unfold Qv
  rw [eY, ec]
  congr 1
  refine Finset.prod_congr rfl fun β hβ => ?_
  rw [Finset.mem_range] at hβ
  rw [eJ β hβ, eZ β hβ, ez]

/-- The product of all flag phases. -/
lemma flag_prod :
    ∏ t ∈ Finset.range (Tact P m + 1),
        flagPh (cnS (P := P) S) (zcS S) (zzS S) (decS (m := m) (B := B) S (Xt X t)) =
      ∏ v ∈ Finset.range P.N, if Act S s0 v then Qv S s0 v else 1 := by
  have e1 : ∀ t ∈ Finset.range (Tact P m + 1),
      flagPh (cnS (P := P) S) (zcS S) (zzS S) (decS (m := m) (B := B) S (Xt X t)) =
        ∏ v ∈ Finset.range P.N, ∏ y ∈ segs P (Line L z0), ∏ i ∈ Finset.range P.w, ∏ b : Fin B,
          if Cond S s0 t y.2 i y.1 b v then Qv S s0 v else 1 := by
    intro t ht
    have ht' : t ≤ Tact P m := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
    unfold flagPh segPh
    refine Eq.trans (Finset.prod_congr rfl fun y hy => Finset.prod_congr rfl fun i hi =>
      Finset.prod_congr rfl fun b _ =>
        term S s0 X hR t y.2 i ht' (mem_segs.1 hy) (Finset.mem_range.1 hi) y.1 b) ?_
    refine Eq.trans (Finset.prod_congr rfl fun y _ => Finset.prod_congr rfl fun i _ =>
      Finset.prod_comm) ?_
    refine Eq.trans (Finset.prod_congr rfl fun y _ => Finset.prod_comm) ?_
    exact Finset.prod_comm
  rw [Finset.prod_congr rfl e1, Finset.prod_comm]
  refine Finset.prod_congr rfl fun v hv => ?_
  rw [Finset.mem_range] at hv
  by_cases hact : Act S s0 v = true
  swap
  · rw [if_neg hact]
    refine Finset.prod_eq_one fun t _ => Finset.prod_eq_one fun y _ =>
      Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun b _ => if_neg fun c => hact c.2.1
  rw [if_pos hact]
  set l := lam S s0 v with hl
  set h1 := lineOf z0 S.hpos (x l) with hh1
  set p := (x l z0).val with hp
  set b1 := flgv x l with hb1
  have hloc : loc z0 S.hpos x l = (h1, p, b1) := rfl
  have hw := S.good.w0
  have hpl : p < L z0 := (x l z0).isLt
  have hG : p / P.w < P.G := by
    rw [Nat.div_lt_iff_lt_mul hw]
    exact lt_of_lt_of_le hpl S.geo.le
  have hbB : b1 < B := by
    refine lt_of_lt_of_le (flgv_lt_card x l) (S.hBx _)
  have hi1 : p % P.w < P.w := Nat.mod_lt _ hw
  have pm : p / P.w * P.w + p % P.w = p := by
    rw [mul_comm]; exact Nat.div_add_mod _ _
  -- the only tuple satisfying the condition
  have only : ∀ t g i h (b : Fin B), i < P.w → Cond S s0 t g i h b v →
      t = per m * v + p / P.w ∧ g = p / P.w ∧ i = p % P.w ∧ h = h1 ∧ b = ⟨b1, hbB⟩ := by
    intro t g i h b hi c
    obtain ⟨c1, _, c3⟩ := c
    rw [← hl, hloc] at c3
    simp only [Prod.mk.injEq] at c3
    obtain ⟨d1, d2, d3⟩ := c3
    have hg : g = p / P.w := by
      rw [d2, mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hi, Nat.add_zero]
    have hi' : i = p % P.w := by
      rw [d2, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    exact ⟨by rw [c1, hg], hg, hi', d1.symm, Fin.ext d3.symm⟩
  have yes : Cond S s0 (per m * v + p / P.w) (p / P.w) (p % P.w) h1 ⟨b1, hbB⟩ v := by
    refine ⟨rfl, hact, ?_⟩
    rw [← hl, hloc, pm]
  have tmem : per m * v + p / P.w ∈ Finset.range (Tact P m + 1) := by
    rw [Finset.mem_range]
    have : per m * v ≤ per m * P.N := Nat.mul_le_mul_left _ hv.le
    unfold Tact
    omega
  have gmem : (h1, p / P.w) ∈ segs P (Line L z0) := mem_segs.2 hG
  rw [Finset.prod_eq_single (per m * v + p / P.w) ?_ (fun h => absurd tmem h),
    Finset.prod_eq_single (h1, p / P.w) ?_ (fun h => absurd gmem h),
    Finset.prod_eq_single (p % P.w) ?_ (fun h => absurd (Finset.mem_range.2 hi1) h),
    Finset.prod_eq_single (⟨b1, hbB⟩ : Fin B) ?_ (fun h => absurd (Finset.mem_univ _) h),
    if_pos yes]
  · intro b _ hne
    exact if_neg fun c => hne (only _ _ _ _ _ hi1 c).2.2.2.2
  · intro i hi hne
    refine Finset.prod_eq_one fun b _ => if_neg fun c => hne ?_
    exact (only _ _ _ _ _ (Finset.mem_range.1 hi) c).2.2.1
  · intro y _ hne
    refine Finset.prod_eq_one fun i hi => Finset.prod_eq_one fun b _ => if_neg fun c => hne ?_
    obtain ⟨_, o2, _, o4, _⟩ := only _ _ _ _ _ (Finset.mem_range.1 hi) c
    exact Prod.ext o4 o2
  · intro t _ hne
    refine Finset.prod_eq_one fun y _ => Finset.prod_eq_one fun i hi =>
      Finset.prod_eq_one fun b _ => if_neg fun c => hne ?_
    exact (only _ _ _ _ _ (Finset.mem_range.1 hi) c).1

end

end

end OptLocalHamSim.Dev.Ctl
end

section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace OptLocalHamSim.Dev.Ctl

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T5 OptLocalHamSim.Dev.T16
open scoped Matrix

section

variable {D q m B a Pp : ℕ} {L : Fin D → ℕ} {z0 : Fin D} {P : Prm} [NeZero P.n]
variable {d : LCUData (Dat L q → Bool)} {x : Fin d.A → Site L}
variable (S : Setup L z0 P m B a Pp d x)

noncomputable section

/-! ### The depths -/

def dP (m : ℕ) (P : Prm) (nst : ℕ) : ℕ := preD m P nst

def dD (B : ℕ) (P : Prm) : ℕ := segDe B P + 1

def dPh (m B : ℕ) (P : Prm) (nst : ℕ) : ℕ :=
  dP m P nst + (srcD P +
    ((Tact P m + 1) * (dD B P + segPhD B P + dD B P + P.w * 6) +
      (P.w * (Tact P m + 1) * 6 + dP m P nst)))

def dFin (m B : ℕ) (P : Prm) (nst : ℕ) : ℕ :=
  dP m P nst + P.w * Tact P m * 6 + dD B P

def dLd (m B : ℕ) (P : Prm) (nst : ℕ) (t : ℕ) : ℕ :=
  if t = 0 then dP m P nst + dD B P
  else if t ≤ Tact P m then dD B P + P.w * 6 + dD B P else 0

/-! ### The circuits -/

abbrev nstS : ℕ := (stages (z0 := z0) (L := L)).length

/-- The state map of the whole computation. -/
def compS (s : Ix m B (Line L z0) P → Bool) : Ix m B (Line L z0) P → Bool :=
  decS (m := m) (B := B) S (Xt (preS (m := m) (B := B) S s) (Tact P m))

include S in
lemma compCl : Cl (Φs (m := m) (B := B) (q := q) S) Set.univ
    (dFin m B P (nstS (z0 := z0) (L := L))) (compS (m := m) (B := B) S) := by
  have hM := mach (m := m) (B := B) (q := q) z0 S.geo
  exact (Cl.comp hM.inj (Cl.comp hM.inj (preSCl (m := m) (B := B) S)
    (trotCl hM (recTapes (m := m) (B := B)) (P.w * Tact P m))) (decSCl (m := m) (B := B) S)).mono
    subset_rfl le_rfl

include S in
lemma fin_exists : ∃ C : Circuit (Wire L q (KsN Pp + KwN m B Pp)), IsNN C ∧
    Circuit.depth C ≤ dFin m B P (nstS (z0 := z0) (L := L)) ∧
    ∃ G : (Ix m B (Line L z0) P → Bool) → (Ix m B (Line L z0) P → Bool),
      (∀ s, G (compS (m := m) (B := B) S s) = s) ∧
      Mono (Circuit.matrix C) (ext (Φs (m := m) (B := B) (q := q) S) G) (fun _ => 1) := by
  have hM := mach (m := m) (B := B) (q := q) z0 S.geo
  obtain ⟨G, hG, h1, _⟩ := Cl.exists_inv hM.inj (compCl (m := m) (B := B) S)
  obtain ⟨C, c1, _, c3, c4⟩ := hG.circ
  exact ⟨C, c1, c3, G, h1, c4⟩

def ldMap (t : ℕ) : (Ix m B (Line L z0) P → Bool) → (Ix m B (Line L z0) P → Bool) :=
  if t = 0 then decS (m := m) (B := B) S ∘ preS (m := m) (B := B) S
  else if t ≤ Tact P m then
    decS (m := m) (B := B) S ∘ trot (recTapes (m := m) (B := B)) P.w ∘ decS (m := m) (B := B) S
  else _root_.id

include S in
lemma ld_exists (t : ℕ) : ∃ C : Circuit (Wire L q (KsN Pp + KwN m B Pp)), IsNN C ∧
    Circuit.depth C ≤ dLd m B P (nstS (z0 := z0) (L := L)) t ∧
    Mono (Circuit.matrix C) (ext (Φs (m := m) (B := B) (q := q) S)
      (ldMap (m := m) (B := B) S t)) (fun _ => 1) := by
  have hM := mach (m := m) (B := B) (q := q) z0 S.geo
  have : Cl (Φs (m := m) (B := B) (q := q) S) Set.univ
      (dLd m B P (nstS (z0 := z0) (L := L)) t) (ldMap (m := m) (B := B) S t) := by
    unfold ldMap dLd
    split_ifs
    · exact Cl.comp hM.inj (preSCl (m := m) (B := B) S) (decSCl (m := m) (B := B) S)
    · exact Cl.comp hM.inj (Cl.comp hM.inj (decSCl (m := m) (B := B) S)
        (trotCl hM (recTapes (m := m) (B := B)) P.w)) (decSCl (m := m) (B := B) S)
    · exact Run.id hM.inj _ _
  obtain ⟨C, c1, _, c3, c4⟩ := this.circ
  exact ⟨C, c1, c3, c4⟩

/-! ### The phase circuit -/

/-- The phase of the whole computation, in terms of the precomputed state. -/
def totPh (s : Ix m B (Line L z0) P → Bool) : ℂ :=
  (∏ t ∈ Finset.range (Tact P m + 1),
      flagPh (cnS (P := P) S) (zcS S) (zzS S)
        (decS (m := m) (B := B) S (Xt (preS (m := m) (B := B) S s) t))) *
    srcPh (h0S S) (fun _ J => (d.fJ J : ℂ)) (fun _ b => (d.gam b : ℂ))
      (preS (m := m) (B := B) S s)

/-- The states on which the phase circuit is used. -/
def Good0 (s : Ix m B (Line L z0) P → Bool) : Prop := ∀ t h r, ¬ IsSig t → s (t, h, r) = false

include S in
lemma rec_of (s : Ix m B (Line L z0) P → Bool) (hs : Good0 s) :
    Rec (h0S S) s (preS (m := m) (B := B) S s) := by
  refine pre_spec _ S.good (h0S S) ?_ _
    (stages_all (m := m) (B := B) (q := q) z0 S.geo S.hpos) s hs
  have := S.good.r_le
  have := S.good.N_lt
  omega

include S in
lemma ph_exists : ∃ (F : (Ix m B (Line L z0) P → Bool) → (Ix m B (Line L z0) P → Bool))
    (φ : (Ix m B (Line L z0) P → Bool) → ℂ),
    Run (Φs (m := m) (B := B) (q := q) S) Set.univ
      (dPh m B P (nstS (z0 := z0) (L := L))) F φ ∧
      ∀ s, Good0 s → F s = s ∧ φ s = totPh (m := m) (B := B) S s := by
  have hM := mach (m := m) (B := B) (q := q) z0 S.geo
  obtain ⟨preI, preICl, preI1, _⟩ := Cl.exists_inv hM.inj (preSCl (m := m) (B := B) (q := q) S)
  obtain ⟨srcF, srcφ, srcR, srcV⟩ := src_phase hM S.good (h0S S)
    (fun _ J => (d.fJ J : ℂ)) (fun _ b => (d.gam b : ℂ))
  obtain ⟨flF, flφ, flR, flV⟩ := flag_phase hM S.good (cnS (P := P) S) (zcS S) (zzS S)
    (fun h g _ i _ => cnS_le S h g i)
  have dc := decSCl (m := m) (B := B) (q := q) S
  have step := Run.comp hM.inj (Run.comp hM.inj (Run.comp hM.inj dc flR) dc)
    (trotCl hM (recTapes (m := m) (B := B)) P.w)
  have step' := step.mono (d' := dD B P + segPhD B P + dD B P + P.w * 6) subset_rfl le_rfl
  obtain ⟨Ψ, loopR, loopV⟩ := Run.listAt hM.inj _ _ (fun _ : ℕ => _)
    (List.range (Tact P m + 1)) (fun _ _ => step')
  rw [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul] at loopR
  have total := Run.comp hM.inj (preSCl (m := m) (B := B) S) (Run.comp hM.inj srcR
    (Run.comp hM.inj loopR (Run.comp hM.inj
      (trotInvCl hM (recTapes (m := m) (B := B)) (P.w * (Tact P m + 1))) preICl)))
  have total' := total.mono (d' := dPh m B P (nstS (z0 := z0) (L := L))) subset_rfl le_rfl
  refine ⟨_, _, total', fun s hs => ?_⟩
  have hR := rec_of (q := q) S s hs
  set X := preS (m := m) (B := B) S s with hX
  have srcX : srcF X = X ∧ srcφ X =
      srcPh (h0S S) (fun _ J => (d.fJ J : ℂ)) (fun _ b => (d.gam b : ℂ)) X := by
    refine srcV X fun r => ?_
    exact ⟨hR.clean _ _ _ trivial, hR.clean _ _ _ trivial⟩
  have flX : ∀ t, flF (decS (m := m) (B := B) S (Xt X t)) = decS (m := m) (B := B) S (Xt X t) ∧
      flφ (decS (m := m) (B := B) S (Xt X t)) =
        flagPh (cnS (P := P) S) (zcS S) (zzS S) (decS (m := m) (B := B) S (Xt X t)) := by
    intro t
    refine flV _ fun h r T hT => ?_
    have cl : Clean T ∧ (∀ b, T ≠ .F b) ∧ (∀ κ, T ≠ .fc κ) := by
      rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨trivial, by simp, by simp⟩
    rw [(decS_spec (m := m) (B := B) S).rest _ (decClean S s X hR t) T h r cl.2.1 cl.2.2]
    exact flags_false S s X hR t T cl.1 h r
  have X0 : Xt X 0 = X := by
    unfold Xt
    rw [Nat.mul_zero, trot_zero]
  have loop := loopV (fun t => Xt X t)
    (fun t => flagPh (cnS (P := P) S) (zcS S) (zzS S) (decS (m := m) (B := B) S (Xt X t)))
    (fun k _ => by
      simp only [List.getElem_range, Function.comp_apply]
      refine ⟨?_, ?_⟩
      · rw [(flX k).1, dec_dec S s X hR k, Xt_succ]
      · simp only [(flX k).2, mul_one, one_mul])
  rw [List.length_range, X0] at loop
  have back : trotInv (recTapes (m := m) (B := B)) (P.w * (Tact P m + 1)) (Xt X (Tact P m + 1)) =
      X := trotInv_trot _ _ _
  constructor
  · simp only [Function.comp_apply]
    rw [← hX, srcX.1, loop.1, back, hX]
    exact preI1 s
  · unfold totPh
    simp only [Function.comp_apply, mul_one, one_mul]
    rw [← hX, srcX.1, srcX.2, loop.2]

/-! ### Basis states of all wires -/

variable (z₀ : Anc L (KsN Pp + KwN m B Pp) → Bool)

open Classical in
/-- The ancilla assignment holding the register state `st`. -/
def anc (st : Ix m B (Line L z0) P → Bool) : Anc L (KsN Pp + KwN m B Pp) → Bool :=
  fun w => if h : ∃ i, Phi z0 S.geo q i = w then st h.choose else z₀ w

lemma anc_img (st : Ix m B (Line L z0) P → Bool) (i : Ix m B (Line L z0) P) :
    anc S z₀ st (Phi z0 S.geo q i) = st i := by
  have h : ∃ j, Phi (m := m) (B := B) z0 S.geo q j = Phi z0 S.geo q i := ⟨i, rfl⟩
  unfold anc
  rw [dif_pos h, Phi_inj z0 S.geo h.choose_spec]

lemma anc_off (st : Ix m B (Line L z0) P → Bool) (w : Anc L (KsN Pp + KwN m B Pp))
    (hw : ∀ i : Ix m B (Line L z0) P, Phi z0 S.geo q i ≠ w) : anc S z₀ st w = z₀ w := by
  unfold anc
  rw [dif_neg]
  exact fun ⟨i, e⟩ => hw i e

def init : Ix m B (Line L z0) P → Bool := fun i => z₀ (Phi z0 S.geo q i)

lemma anc_init : anc S z₀ (init S z₀) = z₀ := by
  funext w
  by_cases h : ∃ i : Ix m B (Line L z0) P, Phi z0 S.geo q i = w
  · obtain ⟨i, rfl⟩ := h
    rw [anc_img]
    rfl
  · exact anc_off S z₀ _ _ (not_exists.1 h)

lemma ext_anc (F : (Ix m B (Line L z0) P → Bool) → (Ix m B (Line L z0) P → Bool))
    (st : Ix m B (Line L z0) P → Bool) (dq : Dat L q → Bool) :
    ext (Φs (m := m) (B := B) (q := q) S) F (Sum.elim dq (anc S z₀ st)) =
      Sum.elim dq (anc S z₀ (F st)) := by
  have hinj := (mach (m := m) (B := B) (q := q) z0 S.geo).inj
  have e : (fun i => Sum.elim dq (anc S z₀ st) (Φs (m := m) (B := B) (q := q) S i)) = st :=
    funext fun i => anc_img S z₀ st i
  funext w
  by_cases h : ∃ i, Φs (m := m) (B := B) (q := q) S i = w
  · obtain ⟨i, rfl⟩ := h
    rw [ext_img _ hinj, e]
    exact (anc_img S z₀ (F st) i).symm
  · rw [ext_off _ _ _ _ (not_exists.1 h)]
    rcases w with w | w
    · simp only [Sum.elim_inl]
    · have no : ∀ i : Ix m B (Line L z0) P, Phi z0 S.geo q i ≠ w := fun i e' =>
        h ⟨i, congrArg Sum.inr e'⟩
      simp only [Sum.elim_inr]
      rw [anc_off S z₀ _ _ no, anc_off S z₀ _ _ no]

/-! ### The states between the time steps -/

def sttS (s0 : Ix m B (Line L z0) P → Bool) : ℕ → (Ix m B (Line L z0) P → Bool)
  | 0 => s0
  | t + 1 => decS (m := m) (B := B) S (Xt (preS (m := m) (B := B) S s0) (min t (Tact P m)))

lemma sttS_succ (s0 : Ix m B (Line L z0) P → Bool) (t : ℕ) :
    sttS S s0 (t + 1) =
      decS (m := m) (B := B) S (Xt (preS (m := m) (B := B) S s0) (min t (Tact P m))) := by
  simp only [sttS]

lemma ld_stt (s0 : Ix m B (Line L z0) P → Bool) (hs : Good0 s0) (t : ℕ) :
    ldMap (m := m) (B := B) S t (sttS S s0 t) = sttS S s0 (t + 1) := by
  have hR := rec_of (q := q) S s0 hs
  have X0 : ∀ X : Ix m B (Line L z0) P → Bool, Xt X 0 = X := fun X => by
    unfold Xt
    rw [Nat.mul_zero, trot_zero]
  unfold ldMap
  rcases t with _ | t
  · rw [if_pos rfl, sttS_succ, Nat.zero_min, X0, Function.comp_apply]
    simp only [sttS]
  rw [if_neg (Nat.succ_ne_zero t)]
  split_ifs with c
  · rw [sttS_succ S s0 (t + 1), sttS_succ S s0 t, min_eq_left (show t ≤ Tact P m by omega),
      min_eq_left c, Function.comp_apply, Function.comp_apply, dec_dec S s0 _ hR t, Xt_succ]
  · rw [id_eq, sttS_succ S s0 (t + 1), sttS_succ S s0 t,
      min_eq_right (show Tact P m ≤ t by omega), min_eq_right (show Tact P m ≤ t + 1 by omega)]

end

end

end OptLocalHamSim.Dev.Ctl
end

section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace OptLocalHamSim.Dev.Ctl

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T5 OptLocalHamSim.Dev.T16
open scoped Matrix

/-! ### The values of the carried quantities -/

section Values

variable {n : Type} [Fintype n] [DecidableEq n] (d : LCUData n) (P : Prm) (z : d.Label)
variable (X : ℕ → Bool) (J : ℕ → ℕ)

/-- The number of formula steps before slot `v`. -/
def stepsB (v : ℕ) : ℕ :=
  (Finset.univ.filter fun a : Fin d.N => a.val < v ∧ (z a).1 = false).card

lemma stepsB_succ (v : ℕ) (hv : v < d.N) :
    stepsB d z (v + 1) = stepsB d z v + (!(z ⟨v, hv⟩).1).toNat := by
  unfold stepsB
  have e : (Finset.univ.filter fun a : Fin d.N => a.val < v + 1 ∧ (z a).1 = false) =
      (Finset.univ.filter fun a : Fin d.N => a.val < v ∧ (z a).1 = false) ∪
      (if (z ⟨v, hv⟩).1 = false then {⟨v, hv⟩} else ∅) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_or_ge a.val v with c | c
      · exact Or.inl ⟨c, h2⟩
      · have : a = ⟨v, hv⟩ := Fin.ext (by simp; omega)
        subst this
        rw [if_pos h2]
        exact Or.inr (Finset.mem_singleton_self _)
    · rintro (⟨h1, h2⟩ | h)
      · exact ⟨by omega, h2⟩
      · split_ifs at h with c
        · rw [Finset.mem_singleton] at h
          subst h
          exact ⟨Nat.lt_succ_self _, c⟩
        · simp at h
  rw [e, Finset.card_union_of_disjoint]
  · cases h : (z ⟨v, hv⟩).1 <;> simp
  · refine Finset.disjoint_left.2 fun a ha h => ?_
    split_ifs at h
    · rw [Finset.mem_singleton] at h
      subst h
      exact lt_irrefl _ (Finset.mem_filter.1 ha).2.1
    · simp at h

lemma stepsB_le (v : ℕ) (hv : v ≤ d.N) : stepsB d z v ≤ v := by
  induction v with
  | zero => simp [stepsB]
  | succ v ih =>
    rw [stepsB_succ d z v hv]
    have := ih (by omega)
    cases (z ⟨v, hv⟩).1 <;> simp <;> omega

variable (hN : P.N = d.N) (hr : P.r = d.r) (hp : P.p = d.p) (hnb : d.N < 2 ^ P.nb)
  (hnt : 2 ^ P.nt = d.Lb) (hm : P.mj = d.m) (hr0 : 0 < d.r)
  (hX : ∀ v : Fin d.N, X v.val = (z v).1)
  (hJ : ∀ v : Fin d.N, J v.val = ((z v).2.2 : ℕ))

include hnb hX in
lemma cnt_eq (v : ℕ) (hv : v ≤ d.N) : cnt P X v = stepsB d z v := by
  induction v with
  | zero => simp [cnt, stepsB]
  | succ v ih =>
    have hv' : v < d.N := hv
    show jnext P (cnt P X v) (X v) = _
    unfold jnext
    have e : (!X v).toNat = (!(z ⟨v, hv'⟩).1).toNat := by rw [← hX ⟨v, hv'⟩]
    rw [ih (by omega), e, ← stepsB_succ d z v hv', Nat.mod_eq_of_lt]
    exact lt_of_le_of_lt (stepsB_le d z _ hv) (lt_of_le_of_lt hv hnb)

include hnb hX hr hr0 in
lemma dd_eq (v : ℕ) (hv : v ≤ d.N) : dd P X v = decide (d.r ≤ stepsB d z v) := by
  induction v with
  | zero =>
    have e : stepsB d z 0 = 0 := by simp [stepsB]
    rw [e]
    show false = _
    symm
    rw [decide_eq_false_iff_not]
    omega
  | succ v ih =>
    have hv' : v < d.N := hv
    show (dd P X v || decide (cnt P X (v + 1) = P.r)) = _
    rw [ih (by omega), cnt_eq d P z X hnb hX (v + 1) hv, hr, Bool.eq_iff_iff, Bool.or_eq_true,
      decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, stepsB_succ d z v hv']
    have : (!(z ⟨v, hv'⟩).1).toNat ≤ 1 := Bool.toNat_le _
    omega

lemma fsteps_eq (u : Fin d.N) : d.fsteps z u = stepsB d z u.val := rfl

include hnb hX hr hr0 in
lemma act_eq (u : Fin d.N) :
    ((!(dd P X u.val) && X u.val) = true ↔ d.IsActive z u ∧ (z u).1 = true) ∧
    ((!(dd P X u.val) && !(X u.val)) = true ↔ d.IsActive z u ∧ (z u).1 = false) := by
  have e : (!(dd P X u.val)) = true ↔ d.IsActive z u := by
    rw [dd_eq d P z X hr hnb hr0 hX u.val u.isLt.le]
    unfold LCUData.IsActive
    rw [fsteps_eq]
    simp
  rw [hX u] at *
  constructor
  · rw [Bool.and_eq_true, e]
  · rw [Bool.and_eq_true, e, Bool.not_eq_true']

include hp hnt hX hJ in
lemma bt_eq (v : ℕ) (hv : v ≤ d.N) : bt P X J v = d.btilAux z v := by
  induction v with
  | zero => rfl
  | succ v ih =>
    have hv' : v < d.N := hv
    show bnext P (bt P X J v) (J v) (X v) = _
    have e1 : X v = (z ⟨v, hv'⟩).1 := hX ⟨v, hv'⟩
    have e2 : J v = ((z ⟨v, hv'⟩).2.2 : ℕ) := hJ ⟨v, hv'⟩
    rw [ih (by omega), e1, e2]
    unfold bnext
    rw [LCUData.btilAux, dif_pos hv', hp, hnt]

end Values

lemma Dph_one (b : Bool) : Dph 1 b b = 1 := by
  unfold Dph
  rw [Matrix.diagonal_apply_eq]
  cases b <;> simp [Complex.arg_one, Real.arccos_one]

section

variable {D q m B a Pp : ℕ} {L : Fin D → ℕ} {z0 : Fin D} {P : Prm} [NeZero P.n]
variable {d : LCUData (Dat L q → Bool)} {x : Fin d.A → Site L}
variable (S : Setup L z0 P m B a Pp d x)

/-! ### The positions of the signals -/

def posReg : Unit ⊕ Fin a ⊕ Fin d.m ⊕ Fin (d.m + 3) → Tp m B × ℕ
  | .inl _ => (.sX, 0)
  | .inr (.inl i) => (.sA, i.val)
  | .inr (.inr (.inl β)) => (.sJ, β.val)
  | .inr (.inr (.inr k)) =>
    if k.val = 0 then (.sP, 0) else if k.val = 1 then (.sP, 1)
    else if k.val = 2 then (.sY, 0) else (.sZ, k.val - 3)

lemma posReg_sig (s : Unit ⊕ Fin a ⊕ Fin d.m ⊕ Fin (d.m + 3)) :
    IsSig (posReg (m := m) (B := B) (d := d) s).1 := by
  rcases s with u | i | β | k
  · trivial
  · trivial
  · trivial
  · simp only [posReg]
    split_ifs <;> trivial

include S in
lemma posReg_lt (s : Unit ⊕ Fin a ⊕ Fin d.m ⊕ Fin (d.m + 3)) :
    (posReg (m := m) (B := B) (d := d) s).2 < P.w := by
  have h1 := S.good.a_lt
  have h2 := S.good.mj_lt
  have h3 := S.good.nt_lt
  have h4 := S.good.nt0
  rw [S.Pa] at h1
  rw [S.Pm] at h2
  rcases s with u | i | β | k
  · simp only [posReg]; omega
  · simp only [posReg]; omega
  · simp only [posReg]; omega
  · have := k.isLt
    simp only [posReg]
    split_ifs <;> simp only <;> omega

def posIdx (a : ℕ) (m B : ℕ) {n : Type} (d : LCUData n) : Tp m B × ℕ → ℕ
  | (.sX, _) => 0
  | (.sA, o) => 1 + o
  | (.sJ, o) => 1 + a + o
  | (.sP, o) => 1 + a + d.m + o
  | (.sY, _) => 1 + a + d.m + 2
  | (.sZ, o) => 1 + a + d.m + 3 + o
  | _ => 0

def idxOf : Unit ⊕ Fin a ⊕ Fin d.m ⊕ Fin (d.m + 3) → ℕ
  | .inl _ => 0
  | .inr (.inl i) => 1 + i.val
  | .inr (.inr (.inl β)) => 1 + a + β.val
  | .inr (.inr (.inr k)) => 1 + a + d.m + k.val

lemma posIdx_posReg (s : Unit ⊕ Fin a ⊕ Fin d.m ⊕ Fin (d.m + 3)) :
    posIdx a m B d (posReg (m := m) (B := B) (d := d) s) = idxOf (d := d) s := by
  rcases s with u | i | β | k
  · rfl
  · rfl
  · rfl
  · have := k.isLt
    simp only [posReg, idxOf]
    split_ifs <;> simp only [posIdx] <;> omega

lemma idxOf_inj : Function.Injective (idxOf (a := a) (d := d)) := by
  intro s t h
  rcases s with u | i | β | k <;> rcases t with u' | i' | β' | k' <;> simp only [idxOf] at h
  all_goals (try (have := i.isLt)) 
  all_goals (try (have := i'.isLt))
  all_goals (try (have := β.isLt))
  all_goals (try (have := β'.isLt))
  all_goals first
    | rfl
    | (exfalso; omega)
    | (have e : i = i' := Fin.ext (by omega)
       rw [e])
    | (have e : β = β' := Fin.ext (by omega)
       rw [e])
    | (have e : k = k' := Fin.ext (by omega)
       rw [e])

lemma posReg_inj : Function.Injective (posReg (a := a) (m := m) (B := B) (d := d)) := by
  intro s t h
  refine idxOf_inj (a := a) (d := d) ?_
  rw [← posIdx_posReg (m := m) (B := B), ← posIdx_posReg (m := m) (B := B), h]

noncomputable def regS (p : Fin d.N × (Unit ⊕ Fin a ⊕ Fin d.m ⊕ Fin (d.m + 3))) :
    Ix m B (Line L z0) P :=
  ((posReg (m := m) (B := B) (d := d) p.2).1, h0S S,
    rec P (per m * p.1.val) (posReg (m := m) (B := B) (d := d) p.2).2)

noncomputable def posS (p : Fin d.N × (Unit ⊕ Fin a ⊕ Fin d.m ⊕ Fin (d.m + 3))) :
    Site L × Fin (KsN Pp) :=
  (siteR z0 S.geo (h0S S) (regS (m := m) (B := B) S p).2.2,
    eS Pp (Sum.elim id (fun _ => (0, jpos z0 S.geo (regS (m := m) (B := B) S p).2.2, false))
      (lane (regS (m := m) (B := B) S p).1 (jpos z0 S.geo (regS (m := m) (B := B) S p).2.2)
        (fpos z0 L (regS (m := m) (B := B) S p).2.2)
        (decide ((regS (m := m) (B := B) S p).2.2.val < L z0)))))

lemma Phi_reg (p : Fin d.N × (Unit ⊕ Fin a ⊕ Fin d.m ⊕ Fin (d.m + 3))) :
    Phi z0 S.geo q (regS (m := m) (B := B) S p) =
      ((posS (m := m) (B := B) S p).1,
        Fin.castAdd (KwN m B Pp) (posS (m := m) (B := B) S p).2) := by
  unfold Phi posS
  obtain ⟨y, hy⟩ := lane_sig (Pp := Pp) (regS (m := m) (B := B) S p).1
    (posReg_sig (m := m) (B := B) p.2) (jpos z0 S.geo (regS (m := m) (B := B) S p).2.2)
    (fpos z0 L (regS (m := m) (B := B) S p).2.2)
    (decide ((regS (m := m) (B := B) S p).2.2.val < L z0))
  rw [hy]
  rfl

lemma regS_inj : Function.Injective (regS (m := m) (B := B) S) := by
  intro p p' h
  obtain ⟨v, s⟩ := p
  obtain ⟨v', s'⟩ := p'
  unfold regS at h
  simp only [Prod.mk.injEq, true_and] at h
  obtain ⟨h1, h2⟩ := h
  have lt : ∀ u : Fin d.N, per m * u.val < P.Nr := fun u =>
    per_lt S.good (by rw [S.PN]; exact u.isLt)
  obtain ⟨e1, e2⟩ := rec_inj (lt v) (lt v') (posReg_lt S s) (posReg_lt S s') h2
  have hper : 0 < per m := by unfold per; omega
  have ev : v = v' := Fin.ext (Nat.eq_of_mul_eq_mul_left hper e1)
  have es : s = s' := posReg_inj (Prod.ext h1 e2)
  rw [ev, es]

lemma posS_inj : Function.Injective (posS (m := m) (B := B) S) := by
  intro p p' h
  refine regS_inj (m := m) (B := B) S (Phi_inj (q := q) z0 S.geo ?_)
  rw [Phi_reg, Phi_reg, h]

/-! ### The flags -/

noncomputable def flgS (l : Fin d.A) : Fin (KwN m B Pp) :=
  eW m B Pp (.inr (.inl (.inl ⟨flgv x l, lt_of_lt_of_le (flgv_lt_card x l) (S.hBx _)⟩)))

noncomputable def fctlS (k : Fin m) : Fin (KwN m B Pp) := eW m B Pp (.inr (.inl (.inr k)))

noncomputable def scrS (m B Pp : ℕ) : Fin (KwN m B Pp) := eW m B Pp (.inr (.inr ()))

lemma flg_inj (l l' : Fin d.A) (hx : x l = x l')
    (h : flgS (m := m) (B := B) S l = flgS (m := m) (B := B) S l') : l = l' := by
  have := (eW m B Pp).injective h
  simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.mk.injEq] at this
  exact flgv_inj x hx this

lemma fctl_ne (k : Fin m) : fctlS (B := B) (Pp := Pp) k ≠ scrS m B Pp := by
  intro h
  have := (eW m B Pp).injective h
  simp at this

lemma no_scr (s : Site L) (i : Ix m B (Line L z0) P) :
    Phi z0 S.geo q i ≠ (s, Fin.natAdd (KsN Pp) (scrS m B Pp)) := by
  intro h
  have := (Prod.mk.inj h).2
  rw [scrS, ← eK_inr] at this
  exact lane_ne_scr _ _ _ _ ((eK m B Pp).injective this)

/-- The ring position of the site coordinate. -/
lemma Phi_flat (s : Site L) (T : Tp m B) (w : LW m B Pp)
    (hl : ∀ j fo, lane (Pp := Pp) T j fo true = .inr w) :
    Phi z0 S.geo q (T, lineOf z0 S.hpos s, (((s z0).val : ℕ) : ZMod P.n)) =
      (s, Fin.natAdd (KsN Pp) (eW m B Pp w)) := by
  have hsp : (s z0).val < L z0 := (s z0).isLt
  have hpn : (s z0).val < P.n := by
    refine lt_of_lt_of_le hsp (le_trans S.geo.le ?_)
    exact Nat.mul_le_mul_right _ S.good.G_le
  have hv : (((s z0).val : ℕ) : ZMod P.n).val = (s z0).val := ZMod.val_natCast_of_lt hpn
  have hc : cpos L z0 (((s z0).val : ℕ) : ZMod P.n) = (s z0).val := by
    rw [flat_pos z0 S.geo (by rw [hv]; exact hsp), hv]
  unfold Phi
  refine Prod.ext ?_ ?_
  · show siteR z0 S.geo (lineOf z0 S.hpos s) _ = s
    unfold siteR lineOf
    dsimp only
    rw [Function.update_idem]
    have : (⟨cpos L z0 (((s z0).val : ℕ) : ZMod P.n), cpos_lt z0 S.geo _⟩ : Fin (L z0)) = s z0 :=
      Fin.ext hc
    rw [this, Function.update_eq_self]
  · show eK m B Pp _ = _
    dsimp only
    rw [decide_eq_true (show (((s z0).val : ℕ) : ZMod P.n).val < L z0 by rw [hv]; exact hsp),
      hl, eK_inr]

end

end OptLocalHamSim.Dev.Ctl
end

section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace OptLocalHamSim.Dev.Ctl

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T5 OptLocalHamSim.Dev.T16
open scoped Matrix

section Meets

variable {D q m B a Pp : ℕ} {L : Fin D → ℕ} {z0 : Fin D} {P : Prm} [NeZero P.n]
variable {d : LCUData (Dat L q → Bool)} {x : Fin d.A → Site L}
variable (S : Setup L z0 P m B a Pp d x)

include S in
/-- The circuits of the machine, with their depths and their action. -/
lemma meets (hr0 : 0 < d.r) (hQ : 0 < P.N) :
    ∃ (e : (Fin a → Bool) ≃ Fin d.A)
      (pos : Fin d.N × (Unit ⊕ Fin a ⊕ Fin d.m ⊕ Fin (d.m + 3)) → Site L × Fin (KsN Pp))
      (flg : Fin d.A → Fin (KwN m B Pp)) (fctl : Fin m → Fin (KwN m B Pp))
      (scr : Fin (KwN m B Pp))
      (Ph Fin' : Circuit (Wire L q (KsN Pp + KwN m B Pp)))
      (Ld : ℕ → Circuit (Wire L q (KsN Pp + KwN m B Pp))),
      Function.Injective pos ∧
      (∀ l l', x l = x l' → flg l = flg l' → l = l') ∧ (∀ k, fctl k ≠ scr) ∧
      IsNN Ph ∧ IsNN Fin' ∧ (∀ t, IsNN (Ld t)) ∧
      Circuit.depth Ph ≤ dPh m B P (nstS (z0 := z0) (L := L)) ∧
      Circuit.depth Fin' ≤ dFin m B P (nstS (z0 := z0) (L := L)) ∧
      (∀ t, Circuit.depth (Ld t) ≤ dLd m B P (nstS (z0 := z0) (L := L)) t) ∧
      ∀ (y : Site L × Fin (KsN Pp) → Bool) (z₀ : Anc L (KsN Pp + KwN m B Pp) → Bool),
        (∀ (s : Site L) (k : Fin (KsN Pp)), z₀ (s, Fin.castAdd (KwN m B Pp) k) = y (s, k)) →
        (∀ (s : Site L) (k : Fin (KwN m B Pp)), z₀ (s, Fin.natAdd (KsN Pp) k) = false) →
        ∀ z : d.Label,
          (∀ u, (z u).1 = y (pos (u, .inl ())) ∧
            (z u).2.1 = e (fun i => y (pos (u, .inr (.inl i)))) ∧
            ∀ β : Fin d.m, ((z u).2.2 : ℕ).testBit β = y (pos (u, .inr (.inr (.inl β))))) →
        ∃ St : ℕ → (Anc L (KsN Pp + KwN m B Pp) → Bool),
          St 0 = z₀ ∧
          (∀ (u : Wire L q (KsN Pp + KwN m B Pp) → Bool) (dq : Dat L q → Bool),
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
          (∀ t < 2 * (d.N * (m + 1)) + L z0,
            ∀ (u : Wire L q (KsN Pp + KwN m B Pp) → Bool) (dq : Dat L q → Bool),
              Circuit.matrix (Ld t) u (Sum.elim dq (St t)) =
                if u = Sum.elim dq (St (t + 1)) then 1 else 0) ∧
          (∀ (u : Wire L q (KsN Pp + KwN m B Pp) → Bool) (dq : Dat L q → Bool),
            Circuit.matrix Fin' u (Sum.elim dq (St (2 * (d.N * (m + 1)) + L z0))) =
              if u = Sum.elim dq z₀ then 1 else 0) ∧
          ∀ t < 2 * (d.N * (m + 1)) + L z0,
            (∀ s : Site L, St (t + 1) (s, Fin.natAdd (KsN Pp) scr) = false) ∧
            (∀ l : Fin d.A, St (t + 1) (x l, Fin.natAdd (KsN Pp) (flg l)) = true ↔
              ∃ v : Fin d.N, t = 2 * (v.val * (m + 1)) + (x l z0 : ℕ) / P.w ∧
                d.IsActive z v ∧ (z v).1 = true ∧ (z v).2.1 = l) ∧
            (∀ (s : Site L) (k : Fin m),
              St (t + 1) (s, Fin.natAdd (KsN Pp) (fctl k)) = true ↔
              ∃ v : Fin d.N, t = 2 * (v.val * (m + 1) + (k.val + 1)) + (s z0 : ℕ) / P.w ∧
                d.IsActive z v ∧ (z v).1 = false) := by
  have hN : P.N = d.N := S.PN
  have hw := S.good.w0
  obtain ⟨F, φ, phR, phV⟩ := ph_exists (m := m) (B := B) S
  obtain ⟨Ph, ph1, _, ph3, ph4⟩ := phR.circ
  obtain ⟨Fin', fi1, fi2, G, fiG, fi3⟩ := fin_exists (m := m) (B := B) (q := q) S
  choose Ld ld1 ld2 ld3 using fun t => ld_exists (m := m) (B := B) (q := q) S t
  refine ⟨entE z0 S.hpos x S.hA, posS (m := m) (B := B) S, flgS S, fctlS, scrS m B Pp, Ph, Fin', Ld,
    posS_inj S, flg_inj S, fctl_ne, ph1, fi1, ld1, ph3, fi2, ld2, ?_⟩
  intro y z₀ hz1 hz2 z hz
  set s0 := init (m := m) (B := B) S z₀ with hs0
  have good : Good0 s0 := by
    intro T h r hT
    obtain ⟨w, ew⟩ := lane_nsig (Pp := Pp) T hT (jpos z0 S.geo r) (fpos z0 L r)
      (decide (r.val < L z0))
    show z₀ (Phi z0 S.geo q (T, h, r)) = false
    unfold Phi
    dsimp only
    rw [ew, eK_inr]
    exact hz2 _ _
  have hR := rec_of (q := q) S s0 good
  set X := preS (m := m) (B := B) S s0 with hX
  -- the signals
  have sig : ∀ (v : Fin d.N) (r : Unit ⊕ Fin a ⊕ Fin d.m ⊕ Fin (d.m + 3)),
      sg S s0 (posReg (m := m) (B := B) (d := d) r).1 v.val
        (posReg (m := m) (B := B) (d := d) r).2 = y (posS (m := m) (B := B) S (v, r)) := by
    intro v r
    show z₀ (Phi z0 S.geo q (regS (m := m) (B := B) S (v, r))) = _
    rw [Phi_reg, hz1]
  have hXv : ∀ v : Fin d.N, sigX (h0S S) s0 v.val = (z v).1 := by
    intro v
    rw [(hz v).1]
    exact sig v (.inl ())
  have hlam : ∀ v : Fin d.N, lam S s0 v.val = (z v).2.1 := by
    intro v
    rw [(hz v).2.1]
    unfold lam
    congr 1
    funext i
    exact sig v (.inr (.inl i))
  have hJbit : ∀ v : Fin d.N, ∀ β < d.m,
      sg S s0 .sJ v.val β = ((z v).2.2 : ℕ).testBit β := by
    intro v β hβ
    rw [(hz v).2.2 ⟨β, hβ⟩]
    exact sig v (.inr (.inr (.inl ⟨β, hβ⟩)))
  have hJ : ∀ v : Fin d.N, sigJ (h0S S) s0 v.val = ((z v).2.2 : ℕ) := by
    intro v
    refine Nat.eq_of_testBit_eq fun i => ?_
    have lt1 : sigJ (h0S S) s0 v.val < 2 ^ d.m := by
      rw [← S.Pm]; exact sigJ_lt _ _ _
    have lt2 : ((z v).2.2 : ℕ) < 2 ^ d.m := (z v).2.2.isLt
    rcases Nat.lt_or_ge i d.m with c | c
    · rw [sigJ_testBit _ _ _ _ (by rw [S.Pm]; exact c)]
      exact hJbit v i c
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le lt1 (Nat.pow_le_pow_right (by omega) c)),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le lt2 (Nat.pow_le_pow_right (by omega) c))]
  have hnb : d.N < 2 ^ P.nb := by rw [← hN]; exact S.good.N_lt
  have act := fun v : Fin d.N =>
    act_eq d P z (sigX (h0S S) s0) S.Pr hnb hr0 hXv v
  have actT : ∀ v : Fin d.N, Act S s0 v.val = true ↔ d.IsActive z v ∧ (z v).1 = true :=
    fun v => (act v).1
  have qqT : ∀ v : Fin d.N, qq P (sigX (h0S S) s0) (v.val + 1) = true ↔
      d.IsActive z v ∧ (z v).1 = false := fun v => (act v).2
  have mjw := S.good.mj_lt
  have ntw := S.good.nt_lt
  have mjle := S.good.mj_le
  have slt : ∀ v < P.N, per m * v < P.Nr := fun v hv => slot_lt S s0 X hR v hv
  refine ⟨fun t => anc S z₀ (sttS (m := m) (B := B) S s0 t), ?_, ?_, ?_, ?_, ?_⟩
  · show anc S z₀ (sttS S s0 0) = z₀
    simp only [sttS]
    exact anc_init S z₀
  · -- the phases
    intro u dq
    have h := ph4 u (Sum.elim dq z₀)
    have eF : ext (Φs (m := m) (B := B) (q := q) S) F (Sum.elim dq z₀) = Sum.elim dq z₀ := by
      conv_lhs => rw [← anc_init (m := m) (B := B) S z₀]
      rw [ext_anc, ← hs0, (phV s0 good).1, hs0, anc_init]
    have ey : (fun i => (Sum.elim dq z₀ : Wire L q (KsN Pp + KwN m B Pp) → Bool)
        (Φs (m := m) (B := B) (q := q) S i)) = s0 := rfl
    dsimp only at h
    rw [eF, ey, (phV s0 good).2] at h
    rw [h]
    refine if_congr Iff.rfl ?_ rfl
    unfold totPh
    rw [← hX, flag_prod S s0 X hR]
    unfold srcPh
    rw [← Finset.prod_mul_distrib]
    rw [show P.N = d.N from hN, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun v _ => ?_
    have hv : v.val < P.N := by rw [hN]; exact v.isLt
    have hm : isMain m P (per m * v.val) = true := isMain_slot v.val hv
    have dv : per m * v.val / per m = v.val := by
      have := per_div (m := m) v.val 0 (per_pos m)
      rw [Nat.add_zero] at this
      exact this.1
    have rI : ∀ n < P.w, X (.rI, h0S S, rec P (per m * v.val) n) = Act S s0 v.val := by
      intro n hn
      rw [hR.rI _ _ _ (slt _ hv) hn, hm, Bool.true_and, dv]
      rfl
    have vJ : recVal X .rJ (h0S S) (per m * v.val) P.mj = ((z v).2.2 : ℕ) := by
      rw [← hJ v]
      unfold recVal sigJ
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [testBit_bval, testBit_bval]
      by_cases c : i < P.mj
      · rw [hR.rJ _ _ _ (slt _ hv) (lt_trans c mjw), hm, decide_eq_true c]
        simp only [Bool.true_and]
      · rw [decide_eq_false c, Bool.false_and, Bool.false_and]
    have vB : recVal X .wB (h0S S) (per m * v.val) P.nt = d.btil z v := by
      have e1 : bt P (sigX (h0S S) s0) (sigJ (h0S S) s0) (v.val + 1) = d.btil z v :=
        bt_eq d P z _ _ S.Pp_eq S.Pt hXv hJ (v.val + 1) v.isLt
      rw [← e1]
      refine Nat.eq_of_testBit_eq fun i => ?_
      unfold recVal
      rw [testBit_bval]
      by_cases c : i < P.nt
      · rw [hR.wB _ _ (slt _ hv) (lt_trans c ntw), hm, decide_eq_true c, dv]
        simp only [Bool.true_and, bits, decide_eq_true c]
      · rw [decide_eq_false c, Bool.false_and, Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (bt_lt _ _ _) (Nat.pow_le_pow_right (by omega) (not_lt.1 c)))]
    have sP : ∀ o, X (.sP, h0S S, rec P (per m * v.val) o) = sg S s0 .sP v.val o :=
      fun o => hR.sig _ _ _ trivial
    unfold srcPh1
    dsimp only
    rw [rI _ mjw, rI _ ntw, vJ, vB, sP, sP]
    by_cases hact : Act S s0 v.val = true
    swap
    · have n : ¬(d.IsActive z v ∧ (z v).1 = true) := fun c => hact ((actT v).2 c)
      rw [if_neg hact, if_neg hact, if_neg hact, one_mul, one_mul]
      exact (Finset.prod_eq_one fun k _ => if_neg n).symm
    have c := (actT v).1 hact
    rw [if_pos hact, if_pos hact, if_pos hact]
    simp only [if_pos c]
    rw [mul_comm, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, mul_assoc]
    have y0 : y (posS (m := m) (B := B) S (v, .inr (.inr (.inr 0)))) = sg S s0 .sP v.val 0 :=
      (sig v (.inr (.inr (.inr 0)))).symm
    have y1 : y (posS (m := m) (B := B) S (v, .inr (.inr (.inr (Fin.succ 0))))) =
        sg S s0 .sP v.val 1 := (sig v (.inr (.inr (.inr (Fin.succ 0))))).symm
    have y2 : y (posS (m := m) (B := B) S (v, .inr (.inr (.inr (Fin.succ (Fin.succ 0)))))) =
        sg S s0 .sY v.val 0 :=
      (sig v (.inr (.inr (.inr (Fin.succ (Fin.succ 0)))))).symm
    have y3 : ∀ β : Fin d.m,
        y (posS (m := m) (B := B) S (v, .inr (.inr (.inr β.succ.succ.succ)))) =
          sg S s0 .sZ v.val β.val := by
      intro β
      rw [← sig v]
      have e0 : (β.succ.succ.succ).val = β.val + 3 := by simp [Fin.val_succ]
      simp only [posReg, e0]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp
    have k0 : ((0 : Fin (d.m + 3))).val = 0 := rfl
    have k1 : (Fin.succ (0 : Fin (d.m + 1 + 1))).val = 1 := rfl
    have k2 : (Fin.succ (Fin.succ (0 : Fin (d.m + 1)))).val = 2 := rfl
    rw [y0, y1, y2]
    unfold Qv
    rw [hlam v]
    simp only [k0, k1, k2, if_true, one_ne_zero, if_false, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one]
    congr 2
    congr 1
    rw [show P.mj = d.m from S.Pm, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun β _ => ?_
    have n2 : β.val + 1 + 1 + 1 ≠ 2 := by omega
    have n3 : β.val + 3 ≠ 2 := by omega
    have n4 : β.val + 1 + 1 + 1 - 3 = β.val := by omega
    have n5 : β.val + 3 - 3 = β.val := by omega
    simp only [Fin.val_succ, y3, if_neg n2, if_neg n3, n4, n5, Nat.add_sub_cancel,
      hJbit v β.val β.isLt]
    have n0 : β.val + 1 + 1 + 1 ≠ 0 := by omega
    have n1 : β.val + 1 + 1 + 1 ≠ 1 := by omega
    simp only [if_neg n0, if_neg n1]
    by_cases hb : ((z v).2.2 : ℕ).testBit β.val = true
    · simp only [if_pos hb]
    · simp only [if_neg hb, Dph_one]
  · -- the time steps
    intro t _ u dq
    have h := ld3 t u (Sum.elim dq (anc S z₀ (sttS (m := m) (B := B) S s0 t)))
    rwa [ext_anc, ld_stt S s0 good] at h
  · intro u dq
    have h := fi3 u (Sum.elim dq (anc S z₀ (sttS (m := m) (B := B) S s0
      (2 * (d.N * (m + 1)) + L z0))))
    have eT : sttS (m := m) (B := B) S s0 (2 * (d.N * (m + 1)) + L z0) =
        compS (m := m) (B := B) S s0 := by
      have hG := S.G_lt
      have e2 : per m * P.N = 2 * (d.N * (m + 1)) := by rw [hN]; unfold per; ring
      have e : 2 * (d.N * (m + 1)) + L z0 = (2 * (d.N * (m + 1)) + L z0 - 1) + 1 := by omega
      rw [e, sttS_succ]
      unfold compS
      rw [min_eq_right (by unfold Tact; omega)]
    have hG : G (sttS (m := m) (B := B) S s0 (2 * (d.N * (m + 1)) + L z0)) = s0 := by
      rw [eT]
      exact fiG s0
    rw [ext_anc, hG, hs0, anc_init] at h
    exact h
  · intro t ht
    set t' := min t (Tact P m) with ht'
    have t'le : t' ≤ Tact P m := min_le_right _ _
    have est : sttS (m := m) (B := B) S s0 (t + 1) = decS S (Xt X t') := by
      rw [sttS_succ]
    have e2 : ∀ v k : ℕ, 2 * (v * (m + 1) + k) = per m * v + 2 * k := fun v k => by
      unfold per; ring
    have e3 : ∀ v : ℕ, 2 * (v * (m + 1)) = per m * v := fun v => by unfold per; ring
    have tt : ∀ v < P.N, ∀ k < per m, ∀ g < P.G,
        (t' = per m * v + k + g ↔ t = per m * v + k + g) := by
      intro v hv k hk g hg
      have : per m * v + per m ≤ per m * P.N := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ hv
      have : per m * v + k + g < Tact P m := by unfold Tact; omega
      omega
    have seg : ∀ s : Site L, (s z0).val / P.w < P.G ∧ (s z0).val % P.w < P.w ∧
        sb P ((s z0).val / P.w) + (((s z0).val % P.w : ℕ) : ZMod P.n) =
          (((s z0).val : ℕ) : ZMod P.n) ∧
        (s z0).val / P.w * P.w + (s z0).val % P.w = (s z0).val := by
      intro s
      have e : (s z0).val / P.w * P.w + (s z0).val % P.w = (s z0).val := by
        rw [mul_comm]; exact Nat.div_add_mod _ _
      refine ⟨?_, Nat.mod_lt _ hw, by rw [sb_add, e], e⟩
      rw [Nat.div_lt_iff_lt_mul hw]
      exact lt_of_lt_of_le (s z0).isLt S.geo.le
    refine ⟨fun s => ?_, fun l => ?_, fun s k => ?_⟩
    · show anc S z₀ (sttS S s0 (t + 1)) _ = false
      rw [anc_off S z₀ _ _ (fun i => no_scr S s i)]
      exact hz2 _ _
    · show anc S z₀ (sttS S s0 (t + 1)) (x l, Fin.natAdd (KsN Pp) (flgS S l)) = true ↔ _
      obtain ⟨g1, g2, g3, g4⟩ := seg (x l)
      have hb : flgv x l < B := lt_of_lt_of_le (flgv_lt_card x l) (S.hBx _)
      have reg : Phi z0 S.geo q (Tp.F (m := m) ⟨flgv x l, hb⟩, lineOf z0 S.hpos (x l),
          (((x l z0).val : ℕ) : ZMod P.n)) = (x l, Fin.natAdd (KsN Pp) (flgS S l)) :=
        Phi_flat S (x l) _ _ fun j fo => rfl
      rw [← reg, anc_img, est, ← g3,
        flag_iff S s0 X hR t' _ _ t'le g1 g2 (lineOf z0 S.hpos (x l)) ⟨flgv x l, hb⟩, g4]
      constructor
      · rintro ⟨v, hv, e, hact, hloc⟩
        have hv' : v < d.N := by rw [← hN]; exact hv
        have el : lam S s0 v = l := loc_inj z0 S.hpos x hloc
        have c := (actT ⟨v, hv'⟩).1 hact
        refine ⟨⟨v, hv'⟩, ?_, c.1, c.2, by rw [← hlam]; exact el⟩
        have := (tt v hv 0 (per_pos m) _ g1).1 (by rw [Nat.add_zero]; exact e)
        rw [e3]
        simpa only [Nat.add_zero] using this
      · rintro ⟨v, e, h1, h2, h3⟩
        have hv : v.val < P.N := by rw [hN]; exact v.isLt
        rw [e3] at e
        refine ⟨v.val, hv, ?_, (actT v).2 ⟨h1, h2⟩, ?_⟩
        · have := (tt v.val hv 0 (per_pos m) _ g1).2 (by rw [Nat.add_zero]; exact e)
          simpa only [Nat.add_zero] using this
        · rw [hlam v, h3]
          rfl
    · show anc S z₀ (sttS S s0 (t + 1)) (s, Fin.natAdd (KsN Pp) (fctlS k)) = true ↔ _
      obtain ⟨g1, g2, g3, _⟩ := seg s
      have reg : Phi z0 S.geo q (Tp.fc (B := B) k, lineOf z0 S.hpos s,
          (((s z0).val : ℕ) : ZMod P.n)) = (s, Fin.natAdd (KsN Pp) (fctlS k)) :=
        Phi_flat S s _ _ fun j fo => rfl
      have kk : 2 * k.val + 2 < per m := by
        have := k.isLt
        unfold per
        omega
      rw [← reg, anc_img, est, ← g3,
        fc_iff S s0 X hR t' _ _ t'le g1 g2 (lineOf z0 S.hpos s) k]
      constructor
      · rintro ⟨v, hv, e, hq⟩
        have hv' : v < d.N := by rw [← hN]; exact hv
        refine ⟨⟨v, hv'⟩, ?_, (qqT ⟨v, hv'⟩).1 hq⟩
        have := (tt v hv _ kk _ g1).1 e
        rw [e2, Nat.mul_add, mul_one]
        exact this
      · rintro ⟨v, e, c⟩
        have hv : v.val < P.N := by rw [hN]; exact v.isLt
        refine ⟨v.val, hv, (tt v.val hv _ kk _ g1).2 ?_, (qqT v).2 c⟩
        rw [e2, Nat.mul_add, mul_one] at e
        exact e

end Meets

end OptLocalHamSim.Dev.Ctl
end

section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace OptLocalHamSim.Dev.Ctl

open OptLocalHamSim ConstDepthUnitary OptLocalHamSim.Dev.T5 OptLocalHamSim.Dev.T16
open scoped Matrix

/-! ### Depth bounds -/

section Bounds

variable {m B : ℕ} {P : Prm} [NeZero P.n]

lemma dD_le (hw : 0 < P.w) (ha : P.a ≤ P.w) : dD B P ≤ (129 + 183 * B) * P.w := by
  unfold dD segDe
  rw [walkD_eq]
  have h1 : P.a * 21 ≤ 21 * P.w := by omega
  have h2 : 42 * P.a ≤ 42 * P.w := by omega
  have h3 : B ≤ B * P.w := Nat.le_mul_of_pos_right _ hw
  have h4 : P.w * (B * 6) = 6 * (B * P.w) := by ring
  have e : (129 + 183 * B) * P.w = 129 * P.w + 183 * (B * P.w) := by ring
  omega

lemma fl_le (hw : 0 < P.w) : segPhD B P ≤ (200 * B + 28) * P.w := by
  unfold segPhD
  have h3 : B ≤ B * P.w := Nat.le_mul_of_pos_right _ hw
  have e1 : 2 * P.w * (B * 80 + 12) = 160 * (B * P.w) + 24 * P.w := by ring
  have e2 : (200 * B + 28) * P.w = 200 * (B * P.w) + 28 * P.w := by ring
  omega

lemma dP_le (hw : 0 < P.w) (nst : ℕ) :
    dP m P nst ≤ 5 * P.w + 807 * (per m * P.N * P.w) + nst := by
  unfold dP preD slotD
  have h : per m * P.N * (400 * P.w + 400 + P.w + P.w * 6) ≤ per m * P.N * (807 * P.w) :=
    Nat.mul_le_mul_left _ (by omega)
  have e : per m * P.N * (807 * P.w) = 807 * (per m * P.N * P.w) := by ring
  omega

lemma enumD_eq (n : ℕ) : enumD n = 2 + 84 * n + 124 * 2 ^ n := by
  unfold enumD
  omega

lemma sum_dLd (nst T : ℕ) (hT : Tact P m + 1 ≤ T) :
    ∑ t ∈ Finset.range T, dLd m B P nst t ≤
      (dP m P nst + dD B P) + Tact P m * (dD B P + P.w * 6 + dD B P) := by
  rw [← Finset.sum_range_add_sum_Ico _ hT]
  have z : ∑ t ∈ Finset.Ico (Tact P m + 1) T, dLd m B P nst t = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [Finset.mem_Ico] at ht
    unfold dLd
    rw [if_neg (by omega), if_neg (by omega)]
  rw [z, Nat.add_zero, Finset.sum_range_succ']
  have e : ∀ t ∈ Finset.range (Tact P m), dLd m B P nst (t + 1) =
      dD B P + P.w * 6 + dD B P := by
    intro t ht
    rw [Finset.mem_range] at ht
    unfold dLd
    rw [if_neg (by omega), if_pos (by omega)]
  rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have e0 : dLd m B P nst 0 = dP m P nst + dD B P := by simp [dLd]
  omega

/-- The total depth in terms of `U = (Tact + 1) * w`. -/
lemma total_le (hw : 0 < P.w) (ha : P.a ≤ P.w) (nst T U : ℕ) (hT : Tact P m + 1 ≤ T)
    (hU : (Tact P m + 1) * P.w ≤ U) :
    dPh m B P nst + dFin m B P nst + ∑ t ∈ Finset.range T, dLd m B P nst t ≤
      4 * dP m P nst + srcD P + (6 * (129 + 183 * B) + (200 * B + 28) + 24) * U := by
  have s := sum_dLd (B := B) (m := m) (P := P) nst T hT
  have b1 := dD_le (B := B) hw ha
  have b2 := fl_le (B := B) hw
  set δ := 129 + 183 * B with hδ
  set φ := 200 * B + 28 with hφ
  set w := P.w with hww
  set τ := Tact P m with hτ
  have U1 : w ≤ U := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hU
  have U2 : τ * w ≤ U := le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) hU
  have D1 : dD B P ≤ δ * U := le_trans b1 (Nat.mul_le_mul_left _ U1)
  have D2 : (τ + 1) * dD B P ≤ δ * U := by
    refine le_trans (Nat.mul_le_mul_left _ b1) ?_
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ hU
  have D3 : τ * dD B P ≤ δ * U := le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) D2
  have F1 : (τ + 1) * segPhD B P ≤ φ * U := by
    refine le_trans (Nat.mul_le_mul_left _ b2) ?_
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ hU
  have h1 : dPh m B P nst ≤ 2 * dP m P nst + srcD P + (2 * δ + φ + 12) * U := by
    unfold dPh
    rw [← hτ, ← hww]
    have e : (τ + 1) * (dD B P + segPhD B P + dD B P + w * 6) =
        (τ + 1) * dD B P + (τ + 1) * segPhD B P + (τ + 1) * dD B P + 6 * ((τ + 1) * w) := by
      ring
    have e' : w * (τ + 1) * 6 = 6 * ((τ + 1) * w) := by ring
    have e'' : (2 * δ + φ + 12) * U = δ * U + δ * U + φ * U + 12 * U := by ring
    omega
  have h2 : dFin m B P nst ≤ dP m P nst + (6 + δ) * U := by
    unfold dFin
    rw [← hτ, ← hww]
    have e : w * τ * 6 = 6 * (τ * w) := by ring
    have e' : (6 + δ) * U = 6 * U + δ * U := by ring
    omega
  have h3 : ∑ t ∈ Finset.range T, dLd m B P nst t ≤ dP m P nst + (3 * δ + 6) * U := by
    refine le_trans s ?_
    have e : τ * (dD B P + w * 6 + dD B P) = τ * dD B P + 6 * (τ * w) + τ * dD B P := by ring
    have e' : (3 * δ + 6) * U = δ * U + δ * U + δ * U + 6 * U := by ring
    omega
  have e : (6 * δ + φ + 24) * U = (2 * δ + φ + 12) * U + (6 + δ) * U + (3 * δ + 6) * U := by ring
  omega

end Bounds

end OptLocalHamSim.Dev.Ctl

namespace OptLocalHamSim

open ConstDepthUnitary OptLocalHamSim.Dev.Ctl OptLocalHamSim.Dev.T5 OptLocalHamSim.Dev.T16

set_option maxHeartbeats 2000000 in
theorem chk_select_control (D q : ℕ) (hD : 1 ≤ D) (hq : 1 ≤ q) (B m wmin : ℕ) (Ctab cm cp Cpar : ℝ)
    (hcm : 0 < cm) (hcmp : cm ≤ cp) :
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
        ∀ (y : Site L × Fin Ks → Bool) (z₀ : Anc L (Ks + Kw) → Bool),
          (∀ (s : Site L) (k : Fin Ks), z₀ (s, Fin.castAdd Kw k) = y (s, k)) →
          (∀ (s : Site L) (k : Fin Kw), z₀ (s, Fin.natAdd Ks k) = false) →
          ∀ z : d.Label,
            (∀ u, (z u).1 = y (pos (u, .inl ())) ∧
              (z u).2.1 = e (fun i => y (pos (u, .inr (.inl i)))) ∧
              ∀ β : Fin d.m, ((z u).2.2 : ℕ).testBit β = y (pos (u, .inr (.inr (.inl β))))) →
          ∃ S : ℕ → (Anc L (Ks + Kw) → Bool),
            S 0 = z₀ ∧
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
            (∀ t < 2 * (d.N * (m + 1)) + L ⟨0, hD⟩,
              ∀ (u : Wire L q (Ks + Kw) → Bool) (dq : Dat L q → Bool),
                Circuit.matrix (Ld t) u (Sum.elim dq (S t)) =
                  if u = Sum.elim dq (S (t + 1)) then 1 else 0) ∧
            (∀ (u : Wire L q (Ks + Kw) → Bool) (dq : Dat L q → Bool),
              Circuit.matrix Fin' u (Sum.elim dq (S (2 * (d.N * (m + 1)) + L ⟨0, hD⟩))) =
                if u = Sum.elim dq z₀ then 1 else 0) ∧
            ∀ t < 2 * (d.N * (m + 1)) + L ⟨0, hD⟩,
              (∀ s : Site L, S (t + 1) (s, Fin.natAdd Ks scr) = false) ∧
              (∀ l : Fin d.A, S (t + 1) (x l, Fin.natAdd Ks (flg l)) = true ↔
                ∃ v : Fin d.N, t = 2 * (v.val * (m + 1)) + (x l ⟨0, hD⟩ : ℕ) / w₀ ∧
                  d.IsActive z v ∧ (z v).1 = true ∧ (z v).2.1 = l) ∧
              (∀ (s : Site L) (k : Fin m), S (t + 1) (s, Fin.natAdd Ks (fctl k)) = true ↔
                ∃ v : Fin d.N, t = 2 * (v.val * (m + 1) + (k.val + 1)) + (s ⟨0, hD⟩ : ℕ) / w₀ ∧
                  d.IsActive z v ∧ (z v).1 = false) := by
  have hcp : 0 < cp := lt_of_lt_of_le hcm hcmp
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  -- the constants
  set Pp := ⌈18 * |Cpar| * ((m : ℝ) + 1) * ((D : ℝ) + 1) / cm⌉₊ + 3 with hPp
  set τ : ℝ := 36 * ((D : ℝ) + 1) * ((m : ℝ) + 1) * |Cpar| + 2 * cp with hτ
  set U0 : ℝ := τ + cp with hU0
  set C0 : ℝ := ((6 * (129 + 183 * (B : ℝ)) + (200 * (B : ℝ) + 28) + 3440) * U0 +
    4 * (D : ℝ) * cp + 996) with hC0
  have τ0 : 0 ≤ τ := by rw [hτ]; positivity
  have U00 : 0 ≤ U0 := by rw [hU0]; linarith
  have C00 : 0 < C0 := by
    rw [hC0]
    have : 0 ≤ (6 * (129 + 183 * (B : ℝ)) + (200 * (B : ℝ) + 28) + 3440) * U0 :=
      mul_nonneg (by positivity) U00
    have : 0 ≤ 4 * (D : ℝ) * cp := by positivity
    linarith
  set Λ0 : ℝ := 1 + wmin + |Cpar| + |Real.log Ctab| + (D : ℝ) * |Real.log cp| with hΛ0
  have ev : ∀ᶠ M : ℝ in Filter.atTop,
      Λ0 ≤ Real.log M ∧ 9 * ((D : ℝ) + 1) * Real.log M ≤ cm * M / 4 ∧ 8 ≤ cm * M ∧ 3 ≤ M := by
    refine (Real.tendsto_log_atTop.eventually_ge_atTop Λ0).and (Filter.Eventually.and ?_
      (Filter.Eventually.and ?_ (Filter.eventually_ge_atTop 3)))
    · have h := Real.isLittleO_log_id_atTop.def (c := cm / (36 * ((D : ℝ) + 1)))
        (by positivity)
      filter_upwards [h, Filter.eventually_ge_atTop 1] with M hM h1
      rw [Real.norm_of_nonneg (Real.log_nonneg h1), id_eq,
        Real.norm_of_nonneg (by linarith)] at hM
      have h2 := mul_le_mul_of_nonneg_left hM (show 0 ≤ 9 * ((D : ℝ) + 1) by positivity)
      have e : 9 * ((D : ℝ) + 1) * (cm / (36 * ((D : ℝ) + 1)) * M) = cm * M / 4 := by
        field_simp
        ring
      rwa [e] at h2
    · filter_upwards [Filter.eventually_ge_atTop (8 / cm)] with M hM
      rw [div_le_iff₀ hcm] at hM
      linarith
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.1 ev
  refine ⟨M₀, C0 * ((q : ℝ) + KsN Pp + KwN m B Pp + 1), by positivity, KsN Pp, KwN m B Pp, ?_⟩
  clear_value Pp τ U0 C0 Λ0
  intro M hM L hL a ha d hA hr hpQ hrM hQM _ _ x hBx
  obtain ⟨hΛ, hsmall, h8, h3⟩ := hM₀ M hM
  set Λ := Real.log M with hΛdef
  clear_value Λ
  have Cabs := abs_nonneg Cpar
  have Cabs2 := abs_nonneg (Real.log Ctab)
  have Dabs : 0 ≤ (D : ℝ) * |Real.log cp| := by positivity
  have wm0 : (0 : ℝ) ≤ (wmin : ℝ) := Nat.cast_nonneg _
  have Λ1 : 1 ≤ Λ := by linarith
  have ΛC : |Cpar| ≤ Λ := by linarith
  have M0 : 0 < M := by linarith
  have M1 : 1 ≤ M := by linarith
  set z0 : Fin D := ⟨0, hD⟩ with hz0
  set ℓ := L z0 with hℓ
  set w := ⌈8 * ((D : ℝ) + 1) * Λ⌉₊ with hwdef
  set G := (ℓ + w - 1) / w with hGdef
  have hℓlo : cm * M ≤ (ℓ : ℝ) := (hL z0).1
  have hℓhi : (ℓ : ℝ) ≤ cp * M := (hL z0).2
  have ℓ8 : 8 ≤ ℓ := by exact_mod_cast le_trans h8 hℓlo
  have hpos : ∀ j, 0 < L j := by
    intro j
    have : (0 : ℝ) < (L j : ℝ) := lt_of_lt_of_le (by linarith) (hL j).1
    exact_mod_cast this
  -- the width
  have DΛ : 2 ≤ ((D : ℝ) + 1) * Λ := by
    have := mul_le_mul (show (2 : ℝ) ≤ D + 1 by linarith) Λ1 zero_le_one hD0.le
    linarith
  have wlo : 8 * ((D : ℝ) + 1) * Λ ≤ (w : ℝ) := Nat.le_ceil _
  have whi : (w : ℝ) ≤ 9 * ((D : ℝ) + 1) * Λ := by
    have h0 : 0 ≤ 8 * ((D : ℝ) + 1) * Λ := by positivity
    have := Nat.ceil_lt_add_one h0
    rw [← hwdef] at this
    have e : 9 * ((D : ℝ) + 1) * Λ = 8 * ((D : ℝ) + 1) * Λ + ((D : ℝ) + 1) * Λ := by ring
    linarith only [this, e, DΛ]
  clear_value w
  have w16 : 16 ≤ w := by
    have e : 8 * ((D : ℝ) + 1) * Λ = 8 * (((D : ℝ) + 1) * Λ) := by ring
    have : (16 : ℝ) ≤ (w : ℝ) := by linarith only [e, DΛ, wlo]
    exact_mod_cast this
  have wpos : 0 < w := by omega
  have wwmin : wmin < w := by
    have h1 : (wmin : ℝ) < Λ := by linarith
    have h2 : Λ ≤ 8 * ((D : ℝ) + 1) * Λ :=
      le_mul_of_one_le_left (by linarith only [Λ1]) (by linarith only [hD1])
    exact_mod_cast lt_of_lt_of_le h1 (le_trans h2 wlo)
  have wM : (w : ℝ) ≤ cm * M / 4 := le_trans whi hsmall
  have wℓ : w ≤ ℓ := by
    have : (w : ℝ) ≤ (ℓ : ℝ) := by
      have : 0 ≤ cm * M := by positivity
      linarith
    exact_mod_cast this
  -- the address length
  have haw : a < w := by
    have prodpos : 0 < ((∏ j, L j : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos fun j _ => hpos j
    have two : (0 : ℝ) < ((2 ^ a : ℕ) : ℝ) := by positivity
    have Cpos : 0 < Ctab := by
      by_contra h
      have : Ctab * ((∏ j, L j : ℕ) : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) prodpos.le
      linarith
    have prodle : ((∏ j, L j : ℕ) : ℝ) ≤ (cp * M) ^ D := by
      rw [Nat.cast_prod]
      refine le_trans (Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun j _ => (hL j).2) ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 : ((2 : ℝ)) ^ a ≤ Ctab * (cp * M) ^ D := by
      have := le_trans ha (mul_le_mul_of_nonneg_left prodle Cpos.le)
      simpa using this
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_mul Cpos.ne' (by positivity), Real.log_pow,
      Real.log_mul hcp.ne' M0.ne', ← hΛdef] at h2
    have h3' : (D : ℝ) * Real.log cp ≤ (D : ℝ) * |Real.log cp| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
    have h4 := le_abs_self (Real.log Ctab)
    have h5 : (a : ℝ) * Real.log 2 ≤ ((D : ℝ) + 1) * Λ := by
      have b1 : (D : ℝ) * Real.log cp ≤ (D : ℝ) * |Real.log cp| := h3'
      have b2 : |Real.log Ctab| + (D : ℝ) * |Real.log cp| ≤ Λ := by
        linarith only [hΛ, hΛ0, wm0, Cabs]
      have e : ((D : ℝ) + 1) * Λ = (D : ℝ) * Λ + Λ := by ring
      linarith only [h2, b1, b2, e, h4]
    have l2 := Real.log_two_gt_d9
    have h6 : (a : ℝ) * 0.69 ≤ ((D : ℝ) + 1) * Λ :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) h5
    have : (a : ℝ) < (w : ℝ) := by
      have e : 8 * ((D : ℝ) + 1) * Λ = 8 * (((D : ℝ) + 1) * Λ) := by ring
      linarith only [h6, e, wlo, DΛ]
    exact_mod_cast this
  -- the counters
  have bigpow : 3 * M ≤ (2 : ℝ) ^ (w - 1) := by
    have l2 := Real.log_two_gt_d9
    have h1 : Real.log (3 * M) ≤ Real.log ((2 : ℝ) ^ (w - 1)) := by
      rw [Real.log_mul (by norm_num) M0.ne', Real.log_pow, ← hΛdef]
      have l3 : Real.log 3 ≤ 2 * Real.log 2 := by
        have : Real.log 3 ≤ Real.log (2 ^ 2) := Real.log_le_log (by norm_num) (by norm_num)
        rwa [Real.log_pow] at this
      have e : ((w - 1 : ℕ) : ℝ) = (w : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [e]
      have w15 : 15 * Λ ≤ (w : ℝ) - 1 := by
        have e : 8 * ((D : ℝ) + 1) * Λ = 8 * (((D : ℝ) + 1) * Λ) := by ring
        have b : 2 * Λ ≤ ((D : ℝ) + 1) * Λ :=
          mul_le_mul_of_nonneg_right (by linarith only [hD1]) (by linarith only [Λ1])
        linarith only [e, b, wlo, Λ1]
      have h2 : 15 * Λ * 0.69 ≤ ((w : ℝ) - 1) * Real.log 2 :=
        mul_le_mul w15 (by linarith only [l2]) (by norm_num) (by linarith only [w15, Λ1])
      have l4 := Real.log_two_lt_d9
      linarith only [h2, l3, l4, Λ1]
    exact (Real.log_le_log_iff (by positivity) (by positivity)).1 h1
  have rM : (d.r : ℝ) ≤ M := by
    have h1 : (d.r : ℝ) * Λ ≤ Λ * M :=
      le_trans hrM (mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) ΛC) M0.le)
    rw [mul_comm Λ] at h1
    exact le_of_mul_le_mul_right h1 (by linarith)
  have QM : (d.Q : ℝ) ≤ M := by
    have h1 : (d.Q : ℝ) * Λ ≤ Λ * M :=
      le_trans hQM (mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) ΛC) M0.le)
    rw [mul_comm Λ] at h1
    exact le_of_mul_le_mul_right h1 (by linarith)
  have K0le : d.K0 ≤ d.Q := Nat.div_le_self _ _
  have Nle : d.N ≤ d.r + d.Q := by unfold LCUData.N; omega
  have Npos : 0 < d.N := by unfold LCUData.N; omega
  have N1 : d.N + 1 ≤ 2 ^ (w - 1) := by
    have : ((d.N + 1 : ℕ) : ℝ) ≤ ((2 ^ (w - 1) : ℕ) : ℝ) := by
      have h1 : (d.N : ℝ) ≤ (d.r : ℝ) + (d.Q : ℝ) := by exact_mod_cast Nle
      push_cast
      linarith
    exact_mod_cast this
  have Q1 : d.Q + 1 ≤ 2 ^ (w - 1) := by
    have : ((d.Q + 1 : ℕ) : ℝ) ≤ ((2 ^ (w - 1) : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  set nb := Nat.clog 2 (d.N + 1) with hnb
  set nt := Nat.clog 2 (d.Q + 1) with hnt
  have nbw : nb < w := by
    have := (Nat.clog_le_iff_le_pow one_lt_two).2 N1
    omega
  have ntw : nt < w := by
    have := (Nat.clog_le_iff_le_pow one_lt_two).2 Q1
    omega
  have mnt : d.m ≤ nt := Nat.clog_mono_right 2 (by omega)
  -- the ring
  have Gw1 : ℓ ≤ G * w := by
    have h1 := Nat.div_add_mod (ℓ + w - 1) w
    have h2 := Nat.mod_lt (ℓ + w - 1) wpos
    rw [← hGdef, mul_comm] at h1
    omega
  have Gw2 : G * w ≤ ℓ + w - 1 := Nat.div_mul_le_self _ _
  have Gpos : 0 < G := by
    rcases Nat.eq_zero_or_pos G with h | h
    · rw [h, zero_mul] at Gw1; omega
    · exact h
  have Gℓ : G < ℓ := by
    by_contra h
    have h1 : ℓ * w ≤ G * w := Nat.mul_le_mul_right _ (not_lt.1 h)
    have h2 : ℓ * 16 ≤ ℓ * w := Nat.mul_le_mul_left _ w16
    omega
  set P : Prm := ⟨w, 2 * Pp * G, G, a, d.m, nb, nt, d.N, d.r, d.p⟩ with hP
  have Ppos : 0 < Pp := by omega
  haveI : NeZero P.n := ⟨by
    show 2 * Pp * G * w ≠ 0
    exact (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos two_pos Ppos) Gpos) wpos).ne'⟩
  -- the number of slots fits
  have NΛ : (d.N : ℝ) * Λ ≤ 2 * |Cpar| * M := by
    have h1 : (d.N : ℝ) ≤ (d.r : ℝ) + (d.Q : ℝ) := by exact_mod_cast Nle
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ Λ by linarith)
    have h3' : Cpar * M ≤ |Cpar| * M := mul_le_mul_of_nonneg_right (le_abs_self _) M0.le
    have e : ((d.r : ℝ) + (d.Q : ℝ)) * Λ = (d.r : ℝ) * Λ + (d.Q : ℝ) * Λ := by ring
    linarith only [h2, h3', e, hrM, hQM]
  have Nm : d.N * (m + 1) ≤ (Pp - 3) * G := by
    set K := ⌈18 * |Cpar| * ((m : ℝ) + 1) * ((D : ℝ) + 1) / cm⌉₊ with hK
    have e : Pp - 3 = K := by omega
    rw [e]
    have h1 : 18 * |Cpar| * ((m : ℝ) + 1) * ((D : ℝ) + 1) ≤ (K : ℝ) * cm := by
      have := Nat.le_ceil (18 * |Cpar| * ((m : ℝ) + 1) * ((D : ℝ) + 1) / cm)
      rw [← hK, div_le_iff₀ hcm] at this
      exact this
    have h2 : cm * M ≤ (G : ℝ) * (9 * ((D : ℝ) + 1) * Λ) := by
      have a1 : (ℓ : ℝ) ≤ (G : ℝ) * (w : ℝ) := by exact_mod_cast Gw1
      have a2 := mul_le_mul_of_nonneg_left whi (Nat.cast_nonneg (α := ℝ) G)
      linarith
    have h3' : 18 * |Cpar| * ((m : ℝ) + 1) * ((D : ℝ) + 1) * M ≤
        (K : ℝ) * ((G : ℝ) * (9 * ((D : ℝ) + 1) * Λ)) := by
      have a1 := mul_le_mul_of_nonneg_right h1 M0.le
      have a2 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) K)
      calc 18 * |Cpar| * ((m : ℝ) + 1) * ((D : ℝ) + 1) * M ≤ (K : ℝ) * cm * M := a1
        _ = (K : ℝ) * (cm * M) := by ring
        _ ≤ _ := a2
    have h4 : 2 * |Cpar| * ((m : ℝ) + 1) * M ≤ (K : ℝ) * (G : ℝ) * Λ := by
      have p : 0 < 9 * ((D : ℝ) + 1) := by positivity
      refine le_of_mul_le_mul_left ?_ p
      calc 9 * ((D : ℝ) + 1) * (2 * |Cpar| * ((m : ℝ) + 1) * M)
          = 18 * |Cpar| * ((m : ℝ) + 1) * ((D : ℝ) + 1) * M := by ring
        _ ≤ _ := h3'
        _ = 9 * ((D : ℝ) + 1) * ((K : ℝ) * (G : ℝ) * Λ) := by ring
    have h5 : ((d.N : ℝ) * ((m : ℝ) + 1)) * Λ ≤ ((K : ℝ) * (G : ℝ)) * Λ := by
      have a1 := mul_le_mul_of_nonneg_right NΛ (show 0 ≤ (m : ℝ) + 1 by positivity)
      calc ((d.N : ℝ) * ((m : ℝ) + 1)) * Λ = (d.N : ℝ) * Λ * ((m : ℝ) + 1) := by ring
        _ ≤ 2 * |Cpar| * M * ((m : ℝ) + 1) := a1
        _ = 2 * |Cpar| * ((m : ℝ) + 1) * M := by ring
        _ ≤ _ := h4
    have h6 := le_of_mul_le_mul_right h5 (show 0 < Λ by linarith)
    exact_mod_cast h6
  have Nbig : per m * d.N + 2 * G + 1 ≤ 2 * Pp * G := by
    have e : per m * d.N = 2 * (d.N * (m + 1)) := by unfold per; ring
    have e2 : 2 * Pp * G = 2 * ((Pp - 3) * G) + 6 * G := by
      have : Pp = Pp - 3 + 3 := by omega
      conv_lhs => rw [this]
      ring
    omega
  have good : P.Good m := by
    refine ⟨wpos, haw, lt_of_le_of_lt mnt ntw, nbw, ntw, mnt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Nat.clog_pos one_lt_two (by omega)
    · exact Nat.clog_pos one_lt_two (by omega)
    · show d.N < 2 ^ nb
      rw [hnb]
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog one_lt_two _)
    · show d.r ≤ d.N
      unfold LCUData.N
      omega
    · show 0 < d.r
      omega
    · show 2 * (d.N * (m + 1)) + 1 ≤ 2 * Pp * G
      have e : per m * d.N = 2 * (d.N * (m + 1)) := by unfold per; ring
      omega
    · show G ≤ 2 * Pp * G
      exact Nat.le_mul_of_pos_left _ (by omega)
  have geo : Geo L z0 P Pp := by
    refine ⟨?_, Gw1, ?_, hpos z0, wℓ⟩
    · show 2 * Pp * G * w = Pp * (2 * (G * w))
      ring
    · show G * w ≤ 2 * ℓ
      omega
  have S : Setup L z0 P m B a Pp d x :=
    ⟨hpos, geo, good, hA, hBx, rfl, rfl, rfl, rfl, rfl, rfl, Nbig, Gℓ⟩
  obtain ⟨e, pos, flg, fctl, scr, Ph, Fin', Ld, h1, h2, h3', h4, h5, h6, dPhle, dFinle, dLdle,
    sem⟩ := meets S (by omega) (show 0 < d.N from Npos)
  -- the bounds
  set T := 2 * (d.N * (m + 1)) + L ⟨0, hD⟩ with hT
  set nst := nstS (z0 := z0) (L := L) with hnst
  have Tact1 : Tact P m + 1 ≤ T := by
    show per m * d.N + G + 1 ≤ 2 * (d.N * (m + 1)) + ℓ
    have e : per m * d.N = 2 * (d.N * (m + 1)) := by unfold per; ring
    omega
  have nstle : (nst : ℝ) ≤ (D : ℝ) * cp * M := by
    have h1 : nst ≤ ∑ j, L j := upto_length z0 D le_rfl
    have h2 : ((∑ j, L j : ℕ) : ℝ) ≤ (D : ℝ) * (cp * M) := by
      rw [Nat.cast_sum]
      refine le_trans (Finset.sum_le_sum fun j _ => (hL j).2) ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : (nst : ℝ) ≤ ((∑ j, L j : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have TwM : (((Tact P m + 1) * P.w : ℕ) : ℝ) ≤ U0 * M := by
    have e : (Tact P m + 1) * P.w = 2 * (m + 1) * (d.N * w) + G * w + w := by
      show (per m * d.N + G + 1) * w = _
      unfold per
      ring
    have a1 : (d.N : ℝ) * (w : ℝ) ≤ 18 * ((D : ℝ) + 1) * |Cpar| * M := by
      have b1 := mul_le_mul_of_nonneg_left whi (Nat.cast_nonneg (α := ℝ) d.N)
      have b2 := mul_le_mul_of_nonneg_left NΛ (show 0 ≤ 9 * ((D : ℝ) + 1) by positivity)
      calc (d.N : ℝ) * (w : ℝ) ≤ (d.N : ℝ) * (9 * ((D : ℝ) + 1) * Λ) := b1
        _ = 9 * ((D : ℝ) + 1) * ((d.N : ℝ) * Λ) := by ring
        _ ≤ 9 * ((D : ℝ) + 1) * (2 * |Cpar| * M) := b2
        _ = 18 * ((D : ℝ) + 1) * |Cpar| * M := by ring
    have wcp : (w : ℝ) ≤ cp * M := le_trans (by exact_mod_cast wℓ) hℓhi
    have a2 : (G : ℝ) * (w : ℝ) ≤ 2 * (cp * M) := by
      have : ((G * w : ℕ) : ℝ) ≤ ((2 * ℓ : ℕ) : ℝ) := by
        exact_mod_cast (show G * w ≤ 2 * ℓ by omega)
      push_cast at this
      linarith
    rw [e]
    push_cast
    have a3 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 2 * ((m : ℝ) + 1) by positivity)
    have e' : U0 * M = 2 * ((m : ℝ) + 1) * (18 * ((D : ℝ) + 1) * |Cpar| * M) + 2 * (cp * M) +
        cp * M := by rw [hU0, hτ]; ring
    linarith
  set U := (Tact P m + 1) * P.w with hU
  have tot := total_le (B := B) (m := m) (P := P) wpos haw.le nst T U Tact1 le_rfl
  have wU : P.w ≤ U := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have pNw : per m * P.N * P.w ≤ U := by
    refine Nat.mul_le_mul_right _ ?_
    unfold Tact
    omega
  have dPb : dP m P nst ≤ 812 * U + nst := by
    have := dP_le (m := m) (P := P) wpos nst
    omega
  have srcb : (srcD P : ℝ) ≤ 4 + 168 * (U : ℝ) + 992 * M := by
    have h2 : 2 ^ nt ≤ 4 * d.Q := by
      have := Nat.pow_pred_clog_lt_self one_lt_two (show 1 < d.Q + 1 by omega)
      rw [← hnt] at this
      have pos : 0 < nt := Nat.clog_pos one_lt_two (by omega)
      have e : 2 ^ nt = 2 * 2 ^ nt.pred := by
        conv_lhs => rw [← Nat.succ_pred_eq_of_pos pos]
        rw [pow_succ']
      omega
    have h3 : 2 ^ d.m ≤ 4 * d.Q := le_trans (Nat.pow_le_pow_right (by omega) mnt) h2
    have h4 : srcD P ≤ 4 + 168 * U + 992 * d.Q := by
      show enumD d.m + enumD nt ≤ _
      rw [enumD_eq, enumD_eq]
      have : P.w = w := rfl
      omega
    have h5 : (srcD P : ℝ) ≤ 4 + 168 * (U : ℝ) + 992 * (d.Q : ℝ) := by exact_mod_cast h4
    linarith
  have depth_total : ((dPh m B P nst + dFin m B P nst +
      ∑ t ∈ Finset.range T, dLd m B P nst t : ℕ) : ℝ) ≤ C0 * M := by
    set κ := 6 * (129 + 183 * B) + (200 * B + 28) + 24 with hκ
    have h1 : dPh m B P nst + dFin m B P nst + ∑ t ∈ Finset.range T, dLd m B P nst t ≤
        3248 * U + 4 * nst + srcD P + κ * U := by omega
    have h2 : ((dPh m B P nst + dFin m B P nst + ∑ t ∈ Finset.range T, dLd m B P nst t : ℕ) : ℝ)
        ≤ 3248 * (U : ℝ) + 4 * (nst : ℝ) + (srcD P : ℝ) + (κ : ℝ) * (U : ℝ) := by
      exact_mod_cast h1
    have h3 : C0 * M = ((κ : ℝ) + 3416) * (U0 * M) + 4 * ((D : ℝ) * cp * M) + 996 * M := by
      rw [hC0, hκ]
      push_cast
      ring
    have h4 := mul_le_mul_of_nonneg_left TwM
      (show 0 ≤ (κ : ℝ) + 3416 by positivity)
    have e : ((κ : ℝ) + 3416) * (U : ℝ) = 3248 * (U : ℝ) + 168 * (U : ℝ) + (κ : ℝ) * (U : ℝ) := by
      ring
    linarith
  have depth_le : Circuit.depth Ph + Circuit.depth Fin' +
      ∑ t ∈ Finset.range T, Circuit.depth (Ld t) ≤
      dPh m B P nst + dFin m B P nst + ∑ t ∈ Finset.range T, dLd m B P nst t :=
    Nat.add_le_add (Nat.add_le_add dPhle dFinle) (Finset.sum_le_sum fun t _ => dLdle t)
  have depthR : ((Circuit.depth Ph + Circuit.depth Fin' +
      ∑ t ∈ Finset.range T, Circuit.depth (Ld t) : ℕ) : ℝ) ≤ C0 * M :=
    le_trans (by exact_mod_cast depth_le) depth_total
  set Q := (q : ℝ) + KsN Pp + KwN m B Pp + 1 with hQdef
  have Q1' : 1 ≤ Q := by
    rw [hQdef]
    have : (0 : ℝ) ≤ (q : ℝ) + KsN Pp + KwN m B Pp := by positivity
    linarith
  refine ⟨e, pos, w, flg, fctl, scr, Ph, Fin', Ld, h1, wwmin, h2, h3', h4, h5, h6, ?_, ?_, sem⟩
  · refine le_trans depthR ?_
    refine mul_le_mul_of_nonneg_right ?_ M0.le
    exact le_mul_of_one_le_right C00.le Q1'
  · have card : Fintype.card (Wire L q (KsN Pp + KwN m B Pp)) =
        (∏ j, L j) * (q + (KsN Pp + KwN m B Pp)) := by
      show Fintype.card ((Site L × Fin q) ⊕ (Site L × Fin (KsN Pp + KwN m B Pp))) = _
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_pi, Nat.mul_add]
      simp only [Fintype.card_fin]
      ring
    set W := Fintype.card (Wire L q (KsN Pp + KwN m B Pp)) with hW
    have sz : Circuit.size Ph + Circuit.size Fin' + ∑ t ∈ Finset.range T, Circuit.size (Ld t) ≤
        (Circuit.depth Ph + Circuit.depth Fin' +
          ∑ t ∈ Finset.range T, Circuit.depth (Ld t)) * W := by
      rw [Nat.add_mul, Nat.add_mul, Finset.sum_mul]
      exact Nat.add_le_add (Nat.add_le_add (size_le_depth _) (size_le_depth _))
        (Finset.sum_le_sum fun t _ => size_le_depth _)
    have szR : ((Circuit.size Ph + Circuit.size Fin' +
        ∑ t ∈ Finset.range T, Circuit.size (Ld t) : ℕ) : ℝ) ≤ C0 * M * (W : ℝ) := by
      refine le_trans (Nat.cast_le.2 sz) ?_
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right depthR (Nat.cast_nonneg _)
    refine le_trans szR ?_
    have WQ : (W : ℝ) ≤ Q * ((∏ j, L j : ℕ) : ℝ) := by
      rw [card, Nat.cast_mul, mul_comm Q]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [hQdef]
      push_cast
      linarith
    have := mul_le_mul_of_nonneg_left WQ (mul_nonneg C00.le M0.le)
    calc C0 * M * (W : ℝ) ≤ C0 * M * (Q * ((∏ j, L j : ℕ) : ℝ)) := this
      _ = C0 * Q * ((∏ j, L j : ℕ) : ℝ) * M := by ring

end OptLocalHamSim
end

theorem solution : type_of% @OptLocalHamSim.chk_select_control := @OptLocalHamSim.chk_select_control
