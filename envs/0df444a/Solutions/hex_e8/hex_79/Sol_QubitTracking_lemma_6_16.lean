-- Prove2me | solution 1 for QubitTracking.lemma_6_16
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T14:21:46.284097+00:00
-- url     : https://prove2.me/submissions/ff0f199e-6c4c-4d9c-a049-a00619a524e1

import Definitions.hex_76.hex_1b.Def_QubitTracking_MSAdv
import Definitions.hex_45.hex_4f.Def_QubitTracking_anchorVec
import Definitions.hex_f1.hex_27.Def_QubitTracking_Gate
import Theorems.hex_77.hex_df.Thm_QubitTracking_claim_6_19

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.C

open QubitTracking

/-! ### Matrices: locality, unitarity -/

section Generic

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The split of a bit assignment into the wires of `w` and the others. -/
noncomputable def splitE {k : ℕ} (w : Fin k → ι) (hw : Function.Injective w) :
    Bits ι ≃ Bits (Fin k) × ({i : ι // ∀ j, w j ≠ i} → ZMod 2) := by
  classical
  refine
    { toFun := fun f => (f ∘ w, fun i => f i.1)
      invFun := fun p i => if h : ∀ j, w j ≠ i then p.2 ⟨i, h⟩
        else Function.extend w p.1 (fun _ => 0) i
      left_inv := ?_
      right_inv := ?_ }
  · intro f
    funext i
    by_cases h : ∀ j, w j ≠ i
    · simp [h]
    · simp only [dif_neg h]
      push Not at h
      obtain ⟨j, rfl⟩ := h
      rw [hw.extend_apply]
      rfl
  · intro p
    refine Prod.ext ?_ ?_
    · funext j
      have h : ¬ ∀ j', w j' ≠ w j := fun h => h j rfl
      simp only [Function.comp_apply, dif_neg h, hw.extend_apply]
    · funext i
      simp only [dif_pos i.2, Subtype.coe_eta]

lemma splitE_apply {k : ℕ} (w : Fin k → ι) (hw : Function.Injective w) (f : Bits ι) :
    splitE w hw f = (f ∘ w, fun i => f i.1) := rfl

open Kronecker in
lemma onWires_eq_kron {k : ℕ} (w : Fin k → ι) (hw : Function.Injective w)
    [DecidableEq ({i : ι // ∀ j, w j ≠ i} → ZMod 2)]
    (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) :
    onWires w U = (U ⊗ₖ (1 : Matrix ({i : ι // ∀ j, w j ≠ i} → ZMod 2)
      ({i : ι // ∀ j, w j ≠ i} → ZMod 2) ℂ)).submatrix (splitE w hw) (splitE w hw) := by
  ext f g
  rw [Matrix.submatrix_apply, splitE_apply, splitE_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  unfold onWires
  have h : (∀ i, (∀ j, w j ≠ i) → f i = g i) ↔
      (fun i : {i : ι // ∀ j, w j ≠ i} => f i.1) = (fun i => g i.1) := by
    constructor
    · intro h
      funext i
      exact h i.1 i.2
    · intro h i hi
      exact congrFun h ⟨i, hi⟩
  by_cases hc : ∀ i, (∀ j, w j ≠ i) → f i = g i
  · rw [if_pos hc, if_pos (h.1 hc), mul_one]
  · rw [if_neg hc, if_neg (fun e => hc (h.2 e)), mul_zero]

open Kronecker in
lemma onWires_unitary {k : ℕ} (w : Fin k → ι) (hw : Function.Injective w)
    (U : Matrix.unitaryGroup (Bits (Fin k)) ℂ) :
    onWires w (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) ∈ Matrix.unitaryGroup (Bits ι) ℂ := by
  classical
  rw [Matrix.mem_unitaryGroup_iff', onWires_eq_kron w hw, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    mul_one]
  have h := Matrix.mem_unitaryGroup_iff'.1 U.2
  rw [Matrix.star_eq_conjTranspose] at h
  rw [h, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- The permutation matrix of `τ` (`|g⟩ ↦ |τ g⟩`). -/
def permM {α : Type*} [DecidableEq α] (τ : α → α) : Matrix α α ℂ :=
  fun f g => if f = τ g then 1 else 0

lemma permM_unitary {α : Type*} [Fintype α] [DecidableEq α] (τ : α → α)
    (hτ : Function.Injective τ) : permM τ ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_apply, permM]
  rw [Finset.sum_eq_single (τ a)]
  · simp [hτ.eq_iff]
  · intro c _ hc
    simp [hc]
  · simp

variable {κ : Type} {inLen outLen : κ → ℕ}

lemma queryMat_eq_permM {a c : ℕ} (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι)
    (out : Fin c → ι) (hw : Function.Injective (Sum.elim inp out)) :
    ∃ τ : Bits ι → Bits ι, Function.Involutive τ ∧ queryMat h inp out = permM τ ∧
      (∀ g j, τ g (out j) = g (out j) + h (g ∘ inp) j) ∧
      (∀ g i, (∀ j, out j ≠ i) → τ g i = g i) := by
  classical
  have hout : Function.Injective out := fun x y e =>
    Sum.inr_injective (hw (a₁ := Sum.inr x) (a₂ := Sum.inr y) e)
  have hio : ∀ i j, out j ≠ inp i := fun i j e => by
    have := hw (a₁ := Sum.inr j) (a₂ := Sum.inl i) e
    cases this
  set τ : Bits ι → Bits ι := fun g i => g i + Function.extend out (h (g ∘ inp)) 0 i with hτ
  have h1 : ∀ g j, τ g (out j) = g (out j) + h (g ∘ inp) j := fun g j => by
    simp only [hτ, hout.extend_apply]
  have h2 : ∀ g i, (∀ j, out j ≠ i) → τ g i = g i := fun g i hi => by
    simp only [hτ]
    rw [Function.extend_apply' _ _ _ (by rintro ⟨j, e⟩; exact hi j e)]
    simp
  have hinp : ∀ g, τ g ∘ inp = g ∘ inp := fun g => by
    funext i
    exact h2 g (inp i) (hio i)
  refine ⟨τ, ?_, ?_, h1, h2⟩
  · intro g
    funext i
    have e : τ (τ g) i = τ g i + Function.extend out (h (g ∘ inp)) 0 i := by
      show τ g i + Function.extend out (h (τ g ∘ inp)) 0 i = _
      rw [hinp]
    rw [e]
    show g i + Function.extend out (h (g ∘ inp)) 0 i + Function.extend out (h (g ∘ inp)) 0 i = g i
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · ext f g
    unfold queryMat permM
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨hoff, hon⟩
      funext i
      by_cases hi : ∀ j, out j ≠ i
      · rw [h2 g i hi, hoff i hi]
      · push Not at hi
        obtain ⟨j, rfl⟩ := hi
        rw [h1, hon]
    · rintro rfl
      exact ⟨fun i hi => h2 g i hi, h1 g⟩

lemma gate_mat_unitary (orc : OracleAssign κ inLen outLen) (g : Gate ι κ inLen outLen)
    (hg : g.WellFormed) : g.mat orc ∈ Matrix.unitaryGroup (Bits ι) ℂ := by
  cases g with
  | one c U => exact onWires_unitary _ (fun a b _ => Subsingleton.elim a b) U
  | two c₁ c₂ U =>
    refine onWires_unitary _ ?_ U
    intro a b e
    have hne : c₁ ≠ c₂ := hg
    fin_cases a <;> fin_cases b <;> simp [pairWires] at e ⊢
    · exact hne e
    · exact hne e.symm
  | query k inp out =>
    obtain ⟨τ, hτ, e, _⟩ := queryMat_eq_permM (orc k) inp out hg
    show queryMat (orc k) inp out ∈ _
    rw [e]
    exact permM_unitary τ hτ.injective

section Keeps

variable {α β : Type*} [Fintype α] [DecidableEq α] (K : α → β)

end Keeps

lemma foldl_mul_acc {β α : Type*} [Monoid β] (F : α → β) (l : List α) (acc : β) :
    l.foldl (fun acc x => F x * acc) acc = l.foldl (fun acc x => F x * acc) 1 * acc := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, mul_one]
    rw [ih (F a * acc), ih (F a), mul_assoc]

lemma circMat_cons (orc : OracleAssign κ inLen outLen) (g : Gate ι κ inLen outLen)
    (gs : List (Gate ι κ inLen outLen)) :
    circMat orc (g :: gs) = circMat orc gs * g.mat orc := by
  unfold circMat
  rw [List.foldl_cons, mul_one, foldl_mul_acc (fun g : Gate ι κ inLen outLen => g.mat orc)]

/-! ### Circuits that act as permutations of the basis -/

end Generic

/-! ### The anchor state -/

section Anchor

variable {n : ℕ} (U : GL (Fin (n + n + n)) (ZMod 2)) (u' v' : Bits (Fin n))

end Anchor

/-! ### The adversary -/

section Adv

variable (n m : ℕ)

/-! #### The initial state -/

variable (on : Bool) (ω : GSample n n m m)

/-! #### The action of `𝒜⁰_M` -/

/-! #### The action of `𝒜¹_M`, `𝒜²_M` -/

end Adv

/-! #### The adversary wins whenever it does not abort -/

section Win

variable (n m : ℕ) (ω : GSample n n m m)

end Win

/-! ### The extractor cannot do better than `2^{-n}` -/

section Extract

variable (n m : ℕ) (E : BBExt n n m m n)

end Extract

/-! ### The disproof -/

end QubitTracking.Dev.C

namespace QubitTracking

open QubitTracking.Dev.C

end QubitTracking
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

section blk
variable (nh ne ns : ℕ) (hd : nh + ne + ns = d)

end blk

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

section
variable (nh ne ns : ℕ) (hd : nh + ne + ns = d) (hd' : ns + ne + nh = d)

end

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713BCore

section Norm

variable {β : Type} [Fintype β]

/-- Restriction of a vector to the basis states satisfying `S`. -/
def res (S : β → Prop) [DecidablePred S] (ψ : β → ℂ) : β → ℂ := fun f => if S f then ψ f else 0

/-- A matrix preserving the norm of every vector. -/
def Iso (M : Matrix β β ℂ) : Prop := ∀ ψ, normSq (M *ᵥ ψ) = normSq ψ

end Norm

section Run

variable {β : Type} [Fintype β] {γ : Type}

end Run

section Local

variable {ι : Type}

/-- `M` acts only on the wires in `T`. -/
structure Loc (T : ι → Prop) (M : Matrix (Bits ι) (Bits ι) ℂ) : Prop where
  supp : ∀ f g, M f g ≠ 0 → ∀ i, ¬ T i → f i = g i
  inv : ∀ f g f' g', (∀ i, ¬ T i → f i = g i) → (∀ i, ¬ T i → f' i = g' i) →
    (∀ i, T i → f' i = f i) → (∀ i, T i → g' i = g i) → M f g = M f' g'

variable [Fintype ι] [DecidableEq ι]

lemma Loc.res_comm {T : ι → Prop} {M : Matrix (Bits ι) (Bits ι) ℂ} (hM : Loc T M)
    (S : Bits ι → Prop) [DecidablePred S]
    (hS : ∀ f g : Bits ι, (∀ i, ¬ T i → f i = g i) → (S f ↔ S g)) (ψ : Bits ι → ℂ) :
    res S (M *ᵥ ψ) = M *ᵥ res S ψ := by
  funext f
  simp only [res, mulVec, dotProduct]
  split_ifs with h
  · refine Finset.sum_congr rfl (fun g _ => ?_)
    by_cases h0 : M f g = 0
    · simp [h0]
    · rw [if_pos ((hS f g (hM.supp f g h0)).1 h)]
  · symm
    refine Finset.sum_eq_zero (fun g _ => ?_)
    by_cases h0 : M f g = 0
    · simp [h0]
    · rw [if_neg (fun hg => h ((hS f g (hM.supp f g h0)).2 hg)), mul_zero]

end Local

section Gates

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma onWires_loc {k : ℕ} (w : Fin k → ι) (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) :
    Loc (fun i => ∃ j, w j = i) (onWires w U) := by
  constructor
  · intro f g h i hi
    unfold onWires at h
    split_ifs at h with hc
    · exact hc i (fun j hj => hi ⟨j, hj⟩)
    · exact absurd rfl h
  · intro f g f' g' h h' hf hg
    have e1 : f' ∘ w = f ∘ w := funext (fun j => hf _ ⟨j, rfl⟩)
    have e2 : g' ∘ w = g ∘ w := funext (fun j => hg _ ⟨j, rfl⟩)
    unfold onWires
    rw [if_pos (fun i hi => h i (fun ⟨j, hj⟩ => hi j hj)),
      if_pos (fun i hi => h' i (fun ⟨j, hj⟩ => hi j hj)), e1, e2]

lemma iso_of_conjTranspose_mul (M : Matrix ι ι ℂ) (h : Mᴴ * M = 1) : Iso M := by
  intro ψ
  have key : ∀ φ : ι → ℂ, (normSq φ : ℂ) = star φ ⬝ᵥ φ := by
    intro φ
    simp [normSq, dotProduct, Complex.normSq_eq_conj_mul_self]
  have : (normSq (M *ᵥ ψ) : ℂ) = (normSq ψ : ℂ) := by
    rw [key, key, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]
  exact_mod_cast this

lemma queryMat_loc {a c : ℕ} (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι)
    (out : Fin c → ι) :
    Loc (fun i => (∃ j, inp j = i) ∨ (∃ j, out j = i)) (queryMat h inp out) := by
  classical
  constructor
  · intro f g h0 i hi
    unfold queryMat at h0
    split_ifs at h0 with hc
    · exact hc.1 i (fun j hj => hi (Or.inr ⟨j, hj⟩))
    · exact absurd rfl h0
  · intro f g f' g' h1 h2 hf hg
    have e : g' ∘ inp = g ∘ inp := funext (fun j => hg _ (Or.inl ⟨j, rfl⟩))
    unfold queryMat
    refine if_congr (and_congr ?_ ?_) rfl rfl
    · constructor
      · intro _ i hi
        by_cases hT : (∃ j, inp j = i) ∨ (∃ j, out j = i)
        · rcases hT with ⟨j, rfl⟩ | ⟨j, hj⟩
          · rw [hf _ (Or.inl ⟨j, rfl⟩), hg _ (Or.inl ⟨j, rfl⟩)]
            exact ‹∀ i, (∀ j, out j ≠ i) → f i = g i› _ hi
          · exact absurd hj (hi j)
        · exact h2 i hT
      · intro _ i hi
        by_cases hT : (∃ j, inp j = i) ∨ (∃ j, out j = i)
        · rcases hT with ⟨j, rfl⟩ | ⟨j, hj⟩
          · rw [← hf _ (Or.inl ⟨j, rfl⟩), ← hg _ (Or.inl ⟨j, rfl⟩)]
            exact ‹∀ i, (∀ j, out j ≠ i) → f' i = g' i› _ hi
          · exact absurd hj (hi j)
        · exact h1 i hT
    · refine forall_congr' (fun j => ?_)
      rw [hf _ (Or.inr ⟨j, rfl⟩), hg _ (Or.inr ⟨j, rfl⟩), e]

variable {κ : Type} {inLen outLen : κ → ℕ}

lemma gate_loc (orc : OracleAssign κ inLen outLen) (g : Gate ι κ inLen outLen) :
    Loc g.Touches (g.mat orc) := by
  cases g with
  | one c U =>
    have e : (fun i => ∃ _j : Fin 1, c = i) = (Gate.one c U : Gate ι κ inLen outLen).Touches := by
      funext i; simp [Gate.Touches, eq_comm]
    exact e ▸ onWires_loc (fun _ : Fin 1 => c) _
  | two c₁ c₂ U =>
    have e : (fun i => ∃ j, pairWires c₁ c₂ j = i) =
        (Gate.two c₁ c₂ U : Gate ι κ inLen outLen).Touches := by
      funext i
      simp [Gate.Touches, pairWires, Fin.exists_fin_two, eq_comm]
    exact e ▸ onWires_loc (pairWires c₁ c₂) _
  | query k inp out => exact queryMat_loc _ inp out

end Gates

end QubitTracking.Dev.Q713BCore
end

section
/-! Embedding of operators on a sub-register, and the action of the elementary gates. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713D

open QubitTracking.Dev.F45

/-! ### `lift ρ M`: the operator `M` on the wires `ρ`, identity elsewhere -/

section lift

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

end lift

/-! ### one- and two-qubit actions -/

section act

variable {β : Type} [Fintype β] [DecidableEq β]

end act

/-! ### the matrices -/

/-! ### Hadamard -/

section hlayer

variable {β : Type} [Fintype β] [DecidableEq β] {κ : Type} {inLen outLen : κ → ℕ}

end hlayer

end QubitTracking.Dev.Q713D
end

section
/-! Lemma 6.20 from Lemma 6.16: the adversary with the stage values reprogrammed to two of the
`2^{m₀}` values. This file: the circuits and their action. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713I

open QubitTracking QubitTracking.Dev.C QubitTracking.Dev.Q713D QubitTracking.Dev.Q713BCore

/-! ### Generic gate actions -/

section Generic

variable {β κ : Type} [Fintype β] [DecidableEq β] {inL outL : κ → ℕ}

lemma circMat_nil' (orc : OracleAssign κ inL outL) :
    circMat (ι := β) orc [] = 1 := rfl

end Generic

/-! ### The reprogrammed adversary's gates -/

section Repl

variable {W : Type} [Fintype W] [DecidableEq W] {d m0 m1 : ℕ} (b' b'' : Bits (Fin m0))

end Repl

/-! ### The action of the replacement gates -/

section Sem

variable {ne : ℕ} {W : Type} [Fintype W] [DecidableEq W] {d m0 m1 : ℕ} (b' b'' : Bits (Fin m0))

variable (orcA : OracleAssign GOrc (gInLen d) (gOutLen m0 m1))
  (orcB : OracleAssign GOrc (gInLen d) (gOutLen 1 m1))

end Sem

end QubitTracking.Dev.Q713I
end

section
/-! Lemma 6.20 from Lemma 6.16: the reprogrammed adversary and its probabilities. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713I

open QubitTracking QubitTracking.Dev.C QubitTracking.Dev.Q713D QubitTracking.Dev.Q713BCore

/-! ### The adversary -/

section Adv

variable {ne n m0 m1 : ℕ} (A : MSAdv ne n m0 m1) (b' b'' : Bits (Fin m0))

def Diff : Prop := ∃ i, b' i ≠ b'' i

instance : Decidable (Diff b' b'') := inferInstanceAs (Decidable (∃ i, b' i ≠ b'' i))

variable {A}

section Facts

variable {mode : GameMode} (hA : A.Valid mode)
include hA

end Facts

end Adv

/-! ### Samples -/

abbrev Ke (ne n m1 : ℕ) : Type :=
  GL (Fin (n + ne + n)) (ZMod 2) × Bits (Fin n) × Bits (Fin n) × ZMod 2 × ZMod 2 ×
    Bits (Fin m1)

def mk {ne n m0 m1 : ℕ} (k : Ke ne n m1) (b : Bits (Fin m0)) : GSample ne n m0 m1 :=
  (k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1, b, k.2.2.2.2.2)

def sampleE (ne n m0 m1 : ℕ) : Ke ne n m1 × Bits (Fin m0) ≃ GSample ne n m0 m1 where
  toFun p := mk p.1 p.2
  invFun ω := ((ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1, ω.2.2.2.2.2.2), ω.2.2.2.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

lemma avg_split {ne n m0 m1 : ℕ} (f : GSample ne n m0 m1 → ℝ) :
    avg f = avg fun k : Ke ne n m1 => avg fun b : Bits (Fin m0) => f (mk k b) := by
  have h : ∑ ω, f ω = ∑ k : Ke ne n m1, ∑ b : Bits (Fin m0), f (mk k b) := by
    rw [← Equiv.sum_comp (sampleE ne n m0 m1) f, Fintype.sum_prod_type]
    rfl
  have c : Fintype.card (GSample ne n m0 m1) =
      Fintype.card (Ke ne n m1) * Fintype.card (Bits (Fin m0)) := by
    rw [← Fintype.card_prod, Fintype.card_congr (sampleE ne n m0 m1)]
  unfold avg
  rw [h, c, ← Finset.mul_sum, Nat.cast_mul, mul_inv, mul_assoc]

lemma avg_const' {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) : avg (fun _ : Ω => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]

lemma avg_mono {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => h x))
    (inv_nonneg.2 (Nat.cast_nonneg _))

lemma avg_bit (f : Bits (Fin 1) → ℝ) : avg f = (f (fun _ => 0) + f (fun _ => 1)) / 2 := by
  unfold avg
  have h : ∑ b : Bits (Fin 1), f b = ∑ z : ZMod 2, f (fun _ => z) :=
    (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 2)).symm (fun z => f (fun _ => z)) f
      (fun _ => rfl)).symm
  have c : Fintype.card (Bits (Fin 1)) = 2 := by simp
  have u : ∑ z : ZMod 2, f (fun _ => z) = f (fun _ => 0) + f (fun _ => 1) :=
    Fin.sum_univ_two (fun z : Fin 2 => f (fun _ => z))
  rw [h, c, u]
  push_cast
  ring

/-! ### The run -/

section Run

variable {ne n m0 m1 : ℕ} (A : MSAdv ne n m0 m1) (b' b'' : Bits (Fin m0))

variable {A} (hA : A.Valid .search)
include hA

/-- `𝒜⁰_M` never sees the stage values. -/
lemma afterM0_const (k : Ke ne n m1) (b c : Bits (Fin m0)) :
    A.afterM0 .search (mk k b) = A.afterM0 .search (mk k c) := by
  have e : A.gmat (gOrc .search (mk k b)) A.g0M = A.gmat (gOrc .search (mk k c)) A.g0M := by
    unfold MSAdv.gmat
    have : ∀ L : List (Gate (Fin ne ⊕ A.W) GOrc (gInLen (n + ne + n)) (gOutLen m0 m1)),
        (∀ g ∈ L, g.mat (gOrc .search (mk k b)) = g.mat (gOrc .search (mk k c))) →
        circMat (gOrc .search (mk k b)) L = circMat (gOrc .search (mk k c)) L := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons g L ih =>
        intro h
        rw [QubitTracking.Dev.C.circMat_cons, QubitTracking.Dev.C.circMat_cons,
          ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), h g List.mem_cons_self]
    refine this _ (fun g hg => ?_)
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    have hq := hA.c0M.2 g0 hg0
    cases g0 with
    | one c U => rfl
    | two c₁ c₂ U => rfl
    | query o inp out =>
      rcases hq o rfl with rfl | rfl <;> rfl
  funext f
  show (if f (.inr A.abortW) = 0 then
      (A.gmat (gOrc .search (mk k b)) A.g0M *ᵥ A.init (mk k b)) f else 0) =
    (if f (.inr A.abortW) = 0 then
      (A.gmat (gOrc .search (mk k c)) A.g0M *ᵥ A.init (mk k c)) f else 0)
  rw [e]
  rfl

end Run

/-! ### Sums over the new wires -/

section Sums

variable {ne : ℕ} {W : Type} [Fintype W] [DecidableEq W]

end Sums

end QubitTracking.Dev.Q713I
end

section
/-! Lemma 6.20 from Lemma 6.16: the estimates. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713I

open QubitTracking QubitTracking.Dev.C QubitTracking.Dev.Q713D QubitTracking.Dev.Q713BCore

/-! ### Unitarity and anchor slices -/

section Iso

variable {ne n m0 m1 : ℕ} (A : MSAdv ne n m0 m1)

lemma gate_iso {ι κ : Type} [Fintype ι] [DecidableEq ι] {inL outL : κ → ℕ}
    (orc : OracleAssign κ inL outL) (g : Gate ι κ inL outL) (hg : g.WellFormed) :
    Iso (g.mat orc) :=
  iso_of_conjTranspose_mul _
    (Matrix.mem_unitaryGroup_iff'.1 (gate_mat_unitary orc g hg))

lemma wf_inr {ι ι' κ : Type} {inL outL : κ → ℕ} (g : Gate ι κ inL outL) (hg : g.WellFormed) :
    (g.map (Sum.inr : ι → ι' ⊕ ι)).WellFormed := by
  cases g with
  | one c U => trivial
  | two c₁ c₂ U => exact fun e => hg (Sum.inr_injective e)
  | query k inp out =>
    have e : Sum.elim (Sum.inr ∘ inp) (Sum.inr ∘ out) =
        (Sum.inr : ι → ι' ⊕ ι) ∘ Sum.elim inp out := by
      funext x
      cases x <;> rfl
    show Function.Injective (Sum.elim (Sum.inr ∘ inp) (Sum.inr ∘ out))
    rw [e]
    exact Sum.inr_injective.comp hg

lemma circ_normSq (orc : OracleAssign GOrc (gInLen (n + ne + n)) (gOutLen m0 m1))
    (L : List (Gate A.W GOrc (gInLen (n + ne + n)) (gOutLen m0 m1)))
    (hL : ∀ g ∈ L, g.WellFormed) (ψ : Bits (Fin ne ⊕ A.W) → ℂ) :
    normSq (A.gmat orc L *ᵥ ψ) = normSq ψ := by
  unfold MSAdv.gmat
  induction L generalizing ψ with
  | nil => rw [List.map_nil, circMat_nil', one_mulVec]
  | cons g L ih =>
    rw [List.map_cons, QubitTracking.Dev.C.circMat_cons, ← mulVec_mulVec,
      ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)),
      gate_iso _ _ (wf_inr g (hL g List.mem_cons_self))]

/-- The slice of a vector at anchor value `x`. -/
def slc {α β : Type} (χ : Bits (α ⊕ β) → ℂ) (x : Bits α) : Bits β → ℂ :=
  fun w => χ (Sum.elim x w)

lemma sum_slc {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (F : Bits (α ⊕ β) → ℝ) : ∑ f, F f = ∑ x : Bits α, ∑ w : Bits β, F (Sum.elim x w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow α β (ZMod 2)).symm _ _
    (fun _ => rfl)).symm

lemma normSq_slc {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (χ : Bits (α ⊕ β) → ℂ) : normSq χ = ∑ x : Bits α, normSq (slc χ x) :=
  sum_slc (fun f => Complex.normSq (χ f))

lemma normSq_res_slc {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (χ : Bits (α ⊕ β) → ℂ) (x : Bits α) [DecidablePred fun f : Bits (α ⊕ β) => f ∘ Sum.inl = x] :
    normSq (res (fun f : Bits (α ⊕ β) => f ∘ Sum.inl = x) χ) = normSq (slc χ x) := by
  rw [normSq_slc, Finset.sum_eq_single x]
  · unfold normSq slc res
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [if_pos (show Sum.elim x w ∘ Sum.inl = x from rfl)]
  · intro y _ hy
    refine Finset.sum_eq_zero (fun w _ => ?_)
    unfold slc res
    rw [if_neg (show ¬ (Sum.elim y w ∘ Sum.inl = x) from hy), map_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

open Classical in
lemma circ_slc (orc : OracleAssign GOrc (gInLen (n + ne + n)) (gOutLen m0 m1))
    (L : List (Gate A.W GOrc (gInLen (n + ne + n)) (gOutLen m0 m1)))
    (hL : ∀ g ∈ L, g.WellFormed) (ψ : Bits (Fin ne ⊕ A.W) → ℂ) (x : Bits (Fin ne)) :
    normSq (slc (A.gmat orc L *ᵥ ψ) x) = normSq (slc ψ x) := by
  unfold MSAdv.gmat
  induction L generalizing ψ with
  | nil => rw [List.map_nil, circMat_nil', one_mulVec]
  | cons g L ih =>
    rw [List.map_cons, QubitTracking.Dev.C.circMat_cons, ← mulVec_mulVec,
      ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))]
    rw [← normSq_res_slc, ← normSq_res_slc]
    rw [(gate_loc orc (g.map (Sum.inr : A.W → Fin ne ⊕ A.W))).res_comm,
      gate_iso _ _ (wf_inr g (hL g List.mem_cons_self))]
    intro f f' h
    have : f ∘ Sum.inl = f' ∘ (Sum.inl : Fin ne → Fin ne ⊕ A.W) := by
      funext i
      refine h _ (fun ht => ?_)
      cases g with
      | one c U => exact Sum.inl_ne_inr ht
      | two c₁ c₂ U =>
        rcases ht with ht | ht <;> exact Sum.inl_ne_inr ht
      | query k inp out =>
        rcases ht with ⟨j, ht⟩ | ⟨j, ht⟩ <;> exact Sum.inr_ne_inl ht
    rw [this]

/-! ### Moving the final NOT to the end -/

end Iso

/-! ### The winning probability -/

open Classical in
noncomputable def winT {ne n m0 m1 : ℕ} (A : MSAdv ne n m0 m1) (ω : GSample ne n m0 m1) : ℝ :=
  ∑ f : Bits (Fin ne ⊕ A.W),
    if (∀ j, f (Sum.inr (A.b0L j)) = ω.2.2.2.2.2.1 j ∧ f (Sum.inr (A.b0R j)) = ω.2.2.2.2.2.1 j) ∧
        (∀ j, f (Sum.inr (A.b1L j)) = ω.2.2.2.2.2.2 j ∧ f (Sum.inr (A.b1R j)) = ω.2.2.2.2.2.2 j)
    then Complex.normSq (A.finalSt .search ω f) else 0

lemma winProb_eq {ne n m0 m1 : ℕ} (A : MSAdv ne n m0 m1) :
    A.winProb .search = avg fun ω => winT A ω := rfl

section Prob

variable {ne n m0 m1 : ℕ} {A : MSAdv ne n m0 m1} (b' b'' : Bits (Fin m0))
  (hA : A.Valid .search)
include hA

end Prob

/-! ### The averaged quantities -/

section Avg

variable {ne n m0 m1 : ℕ} (A : MSAdv ne n m0 m1)

noncomputable def psi (k : Ke ne n m1) (b : Bits (Fin m0)) : Bits (Fin ne ⊕ A.W) → ℂ :=
  A.beforeSplit .search (mk k b)

noncomputable def Nk (k : Ke ne n m1) : ℝ := normSq (A.afterM0 .search (mk k (0 : Bits (Fin m0))))

noncomputable def Qk (k : Ke ne n m1) (b c : Bits (Fin m0)) : ℝ :=
  ∑ x : Bits (Fin ne),
    Complex.normSq (inner' (slc (psi A k b) x) (slc (psi A k c) x)) / normSq (slc (psi A k b) x)

variable {A} (hA : A.Valid .search)
include hA

lemma normSq_afterM0 (k : Ke ne n m1) (b : Bits (Fin m0)) :
    normSq (A.afterM0 .search (mk k b)) = Nk A k := by
  unfold Nk
  rw [afterM0_const hA k b 0]

lemma notAbort_eq : A.notAbortProb .search = avg fun k : Ke ne n m1 => Nk A k := by
  unfold MSAdv.notAbortProb
  rw [avg_split]
  congr 1
  funext k
  simp only [normSq_afterM0 hA]
  exact avg_const' _

/-! #### The reprogrammed adversary -/

variable (b' b'' : Bits (Fin m0))

end Avg

end QubitTracking.Dev.Q713I
end

section
/-! Lemma 6.16 from Claim 6.19: the paper's Claim 6.18. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713I

open QubitTracking QubitTracking.Dev.C QubitTracking.Dev.Q713D QubitTracking.Dev.Q713BCore

section Two

variable {β : Type} [Fintype β]

/-- Two states of equal norm are distinguished by a coordinate projection after an isometry with
advantage at most `√(r² − |⟨u|v⟩|²)`. -/
lemma dist_bound [DecidableEq β] (U : Matrix β β ℂ) (hU : Iso U) (P : β → Prop) [DecidablePred P]
    (u v : β → ℂ) (r : ℝ) (hu : normSq u = r) (hv : normSq v = r) :
    (∑ f, if P f then Complex.normSq ((U *ᵥ u) f) else 0) -
      (∑ f, if P f then Complex.normSq ((U *ᵥ v) f) else 0) ≤
      Real.sqrt (r ^ 2 - Complex.normSq (inner' u v)) := by
  set c := inner' u v with hc
  obtain ⟨θ, hθ, hθc⟩ : ∃ θ : ℂ, Complex.normSq θ = 1 ∧ θ * c = (‖c‖ : ℂ) := by
    by_cases h : c = 0
    · exact ⟨1, map_one _, by simp [h]⟩
    · have hn : (‖c‖ : ℂ) ≠ 0 := by simpa using h
      refine ⟨(starRingEnd ℂ) c / (‖c‖ : ℂ), ?_, ?_⟩
      · rw [map_div₀, Complex.normSq_conj, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, sq,
          div_self]
        exact mul_ne_zero (norm_ne_zero_iff.2 h) (norm_ne_zero_iff.2 h)
      · rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_assoc, div_self hn, mul_one]
  set a := U *ᵥ u with ha
  set b := U *ᵥ (θ • v) with hb
  have hbv : ∀ f, Complex.normSq (b f) = Complex.normSq ((U *ᵥ v) f) := by
    intro f
    rw [hb, mulVec_smul, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, hθ, one_mul]
  have hna : normSq a = r := by rw [ha, hU, hu]
  have hnb : normSq b = r := by
    rw [← hv, ← hU v]
    exact Finset.sum_congr rfl fun f _ => hbv f
  have cross : ∑ f, (star (u f) * (θ * v f)).re = ‖c‖ := by
    have : ∑ f, star (u f) * (θ * v f) = θ * c := by
      rw [hc]
      unfold inner'
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => by ring
    rw [← Complex.re_sum, this, hθc, Complex.ofReal_re]
  have par : ∀ s : ℝ, s ^ 2 = 1 →
      normSq (fun f => u f + (s : ℂ) * (θ * v f)) = 2 * r + 2 * s * ‖c‖ := by
    intro s hs
    have e : ∀ f, Complex.normSq (u f + (s : ℂ) * (θ * v f)) =
        Complex.normSq (u f) + Complex.normSq (v f) +
          2 * s * (star (u f) * (θ * v f)).re := by
      intro f
      rw [Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, hθ,
        ← sq, hs, one_mul, one_mul]
      have : (u f * (starRingEnd ℂ) ((s : ℂ) * (θ * v f))).re =
          s * (star (u f) * (θ * v f)).re := by
        have h1 : u f * (starRingEnd ℂ) ((s : ℂ) * (θ * v f)) =
            (s : ℂ) * (starRingEnd ℂ) (star (u f) * (θ * v f)) := by
          simp only [map_mul, Complex.conj_ofReal, ← Complex.star_def, star_mul', star_star]
          ring
        rw [h1, Complex.re_ofReal_mul, Complex.conj_re]
      rw [this]
      ring
    unfold normSq
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, cross]
    unfold normSq at hu hv
    rw [hu, hv]
    ring
  have plus : normSq (fun f => a f + b f) = 2 * r + 2 * ‖c‖ := by
    have e : (fun f => a f + b f) = U *ᵥ (fun f => u f + ((1 : ℝ) : ℂ) * (θ * v f)) := by
      have : (fun f => u f + ((1 : ℝ) : ℂ) * (θ * v f)) = u + θ • v := by
        funext f
        simp
      rw [this, mulVec_add]
      rfl
    rw [e, hU, par 1 (by norm_num), mul_one]
  have minus : normSq (fun f => a f - b f) = 2 * r - 2 * ‖c‖ := by
    have e : (fun f => a f - b f) = U *ᵥ (fun f => u f + ((-1 : ℝ) : ℂ) * (θ * v f)) := by
      have : (fun f => u f + ((-1 : ℝ) : ℂ) * (θ * v f)) = u - θ • v := by
        funext f
        simp [sub_eq_add_neg]
      rw [this, mulVec_sub]
      rfl
    rw [e, hU, par (-1) (by norm_num)]
    ring
  have pt : ∀ f, (if P f then Complex.normSq (a f) else 0) -
        (if P f then Complex.normSq (b f) else 0) -
        (Complex.normSq (a f) - Complex.normSq (b f)) / 2 ≤
      (‖a f + b f‖ * ‖a f - b f‖) / 2 := by
    intro f
    have h : |Complex.normSq (a f) - Complex.normSq (b f)| ≤ ‖a f + b f‖ * ‖a f - b f‖ := by
      have e : Complex.normSq (a f) - Complex.normSq (b f) =
          ((a f + b f) * (starRingEnd ℂ) (a f - b f)).re := by
        simp only [Complex.normSq_apply, Complex.mul_re, Complex.add_re, Complex.add_im,
          Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
        ring
      rw [e]
      refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
      rw [norm_mul, RCLike.norm_conj]
    have h1 := le_abs_self (Complex.normSq (a f) - Complex.normSq (b f))
    have h2 := neg_le_abs (Complex.normSq (a f) - Complex.normSq (b f))
    split_ifs <;> linarith
  have tot := Finset.sum_le_sum (s := Finset.univ) fun f _ => pt f
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
    Finset.sum_sub_distrib] at tot
  have z : (∑ f, Complex.normSq (a f)) - ∑ f, Complex.normSq (b f) = 0 := by
    unfold normSq at hna hnb
    rw [hna, hnb, sub_self]
  rw [z, zero_div, sub_zero] at tot
  have eb : (∑ f, if P f then Complex.normSq (b f) else 0) =
      ∑ f, if P f then Complex.normSq ((U *ᵥ v) f) else 0 :=
    Finset.sum_congr rfl fun f _ => by rw [hbv]
  rw [eb] at tot
  refine tot.trans ?_
  have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun f => ‖a f + b f‖)
    (fun f => ‖a f - b f‖)
  have s1 : ∑ f, ‖a f + b f‖ ^ 2 = 2 * r + 2 * ‖c‖ := by
    rw [← plus]
    exact Finset.sum_congr rfl fun f _ => (Complex.normSq_eq_norm_sq _).symm
  have s2 : ∑ f, ‖a f - b f‖ ^ 2 = 2 * r - 2 * ‖c‖ := by
    rw [← minus]
    exact Finset.sum_congr rfl fun f _ => (Complex.normSq_eq_norm_sq _).symm
  rw [s1, s2] at cs
  have p0 : 0 ≤ 2 * r + 2 * ‖c‖ := by
    rw [← s1]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.sqrt_mul p0] at cs
  have e : (2 * r + 2 * ‖c‖) * (2 * r - 2 * ‖c‖) = 2 ^ 2 * (r ^ 2 - Complex.normSq c) := by
    rw [Complex.normSq_eq_norm_sq]
    ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq zero_le_two] at cs
  linarith

lemma sqrt_half (r s : ℝ) (hr : 0 ≤ r) (hs : s ≤ r ^ 2) (hr0 : r = 0 → s = 0) :
    Real.sqrt (r ^ 2 - s) ≤ r - s / r / 2 := by
  rcases hr.eq_or_lt with h | h
  · rw [hr0 h.symm, ← h]
    simp
  have h1 : s / r ≤ r := by
    rw [div_le_iff₀ h, ← sq]
    exact hs
  rw [Real.sqrt_le_left (by linarith)]
  have e : (r - s / r / 2) ^ 2 = r ^ 2 - s + (s / r / 2) ^ 2 := by
    field_simp
    ring
  rw [e]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Two

/-! ### Slices -/

lemma inner_zero_of_normSq' {β : Type} [Fintype β] (φ ψ : β → ℂ) (h : normSq φ = 0) :
    inner' φ ψ = 0 := by
  unfold normSq at h
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)] at h
  refine Finset.sum_eq_zero fun b hb => ?_
  rw [Complex.normSq_eq_zero.1 (h b hb), star_zero, zero_mul]

section Slices

variable {ne n m0 m1 : ℕ} {A : MSAdv ne n m0 m1} (hA : A.Valid .search)
include hA

lemma slc_norm' (k : Ke ne n m1) (b c : Bits (Fin m0)) (x : Bits (Fin ne)) :
    normSq (slc (psi A k b) x) = normSq (slc (psi A k c) x) := by
  have h : ∀ b : Bits (Fin m0), normSq (slc (psi A k b) x) =
      normSq (slc (A.afterM0 .search (mk k (0 : Bits (Fin m0)))) x) := by
    intro b
    unfold psi MSAdv.beforeSplit
    rw [circ_slc A _ _ (fun g hg => ((hA.c1M _).1 g hg).1), afterM0_const hA k b 0]
  rw [h b, h c]

lemma sum_slc_norm' (k : Ke ne n m1) (b : Bits (Fin m0)) :
    ∑ x : Bits (Fin ne), normSq (slc (psi A k b) x) = Nk A k := by
  rw [← normSq_slc]
  unfold psi MSAdv.beforeSplit
  rw [circ_normSq A _ _ (fun g hg => ((hA.c1M _).1 g hg).1), normSq_afterM0 hA]

end Slices

/-! ### The circuits after `BeforeSplit` -/

section Later

variable {ne n m0 m1 : ℕ} (A : MSAdv ne n m0 m1)

noncomputable def later (ω : GSample ne n m0 m1) :
    Matrix (Bits (Fin ne ⊕ A.W)) (Bits (Fin ne ⊕ A.W)) ℂ :=
  A.gmat (gOrc .search ω) A.g1R * A.gmat (gOrc .search ω) A.g1L *
    A.gmat (gOrc .search ω) (A.g2M 1) * A.gmat (gOrc .search ω) A.g0R *
    A.gmat (gOrc .search ω) A.g0L

def Win (ω : GSample ne n m0 m1) (f : Bits (Fin ne ⊕ A.W)) : Prop :=
  (∀ j, f (Sum.inr (A.b0L j)) = ω.2.2.2.2.2.1 j ∧ f (Sum.inr (A.b0R j)) = ω.2.2.2.2.2.1 j) ∧
    (∀ j, f (Sum.inr (A.b1L j)) = ω.2.2.2.2.2.2 j ∧ f (Sum.inr (A.b1R j)) = ω.2.2.2.2.2.2 j)

open Classical in
noncomputable def wq (ω : GSample ne n m0 m1) (χ : Bits (Fin ne ⊕ A.W) → ℂ) : ℝ :=
  ∑ f, if Win A ω f then Complex.normSq ((later A ω *ᵥ χ) f) else 0

open Classical in
lemma wq_eq (ω : GSample ne n m0 m1) (ψ : Bits (Fin ne ⊕ A.W) → ℂ)
    [DecidablePred fun f : Bits (Fin ne ⊕ A.W) =>
      (∀ j, f (Sum.inr (A.b0L j)) = ω.2.2.2.2.2.1 j ∧ f (Sum.inr (A.b0R j)) = ω.2.2.2.2.2.1 j) ∧
        (∀ j, f (Sum.inr (A.b1L j)) = ω.2.2.2.2.2.2 j ∧
          f (Sum.inr (A.b1R j)) = ω.2.2.2.2.2.2 j)] :
    (∑ f : Bits (Fin ne ⊕ A.W),
      if (∀ j, f (Sum.inr (A.b0L j)) = ω.2.2.2.2.2.1 j ∧
            f (Sum.inr (A.b0R j)) = ω.2.2.2.2.2.1 j) ∧
          (∀ j, f (Sum.inr (A.b1L j)) = ω.2.2.2.2.2.2 j ∧
            f (Sum.inr (A.b1R j)) = ω.2.2.2.2.2.2 j)
      then Complex.normSq ((A.gmat (gOrc .search ω) A.g1R *ᵥ (A.gmat (gOrc .search ω) A.g1L *ᵥ
        (A.gmat (gOrc .search ω) (A.g2M 1) *ᵥ (A.gmat (gOrc .search ω) A.g0R *ᵥ
          (A.gmat (gOrc .search ω) A.g0L *ᵥ ψ))))) f) else 0) = wq A ω ψ := by
  unfold wq later
  simp only [← mulVec_mulVec]
  exact Finset.sum_congr rfl fun f _ => if_congr Iff.rfl rfl rfl

lemma winT_wq (k : Ke ne n m1) (b : Bits (Fin m0)) :
    winT A (mk k b) = wq A (mk k b) (psi A k b) := by
  classical
  have e : A.finalSt .search (mk k b) = later A (mk k b) *ᵥ psi A k b := by
    unfold later psi
    simp only [← mulVec_mulVec]
    rfl
  unfold winT wq
  rw [e]
  exact Finset.sum_congr rfl fun f _ => if_congr Iff.rfl rfl rfl

variable {A} (hA : A.Valid .search)
include hA

lemma later_iso (ω : GSample ne n m0 m1) : Iso (later A ω) := by
  intro χ
  unfold later
  simp only [← mulVec_mulVec]
  rw [circ_normSq A _ _ (fun g hg => (hA.c1R g hg).1),
    circ_normSq A _ _ (fun g hg => (hA.c1L g hg).1),
    circ_normSq A _ _ (fun g hg => (hA.c2M _ g hg).1),
    circ_normSq A _ _ (fun g hg => (hA.c0R.1 g hg).1),
    circ_normSq A _ _ (fun g hg => (hA.c0L.1 g hg).1)]

omit hA in
open Classical in
lemma circ_res (orc : OracleAssign GOrc (gInLen (n + ne + n)) (gOutLen m0 m1))
    (L : List (Gate A.W GOrc (gInLen (n + ne + n)) (gOutLen m0 m1)))
    (x : Bits (Fin ne)) (ψ : Bits (Fin ne ⊕ A.W) → ℂ) :
    res (fun f : Bits (Fin ne ⊕ A.W) => f ∘ Sum.inl = x) (A.gmat orc L *ᵥ ψ) =
      A.gmat orc L *ᵥ res (fun f : Bits (Fin ne ⊕ A.W) => f ∘ Sum.inl = x) ψ := by
  unfold MSAdv.gmat
  induction L generalizing ψ with
  | nil => rw [List.map_nil, circMat_nil', one_mulVec, one_mulVec]
  | cons g L ih =>
    rw [List.map_cons, QubitTracking.Dev.C.circMat_cons, ← mulVec_mulVec, ih, ← mulVec_mulVec]
    congr 1
    refine (gate_loc orc (g.map (Sum.inr : A.W → Fin ne ⊕ A.W))).res_comm _ ?_ ψ
    intro f f' h
    have : f ∘ Sum.inl = f' ∘ (Sum.inl : Fin ne → Fin ne ⊕ A.W) := by
      funext i
      refine h _ (fun ht => ?_)
      cases g with
      | one c U => exact Sum.inl_ne_inr ht
      | two c₁ c₂ U => rcases ht with ht | ht <;> exact Sum.inl_ne_inr ht
      | query k inp out => rcases ht with ⟨j, ht⟩ | ⟨j, ht⟩ <;> exact Sum.inr_ne_inl ht
    rw [this]

omit hA in
open Classical in
lemma wq_slices (ω : GSample ne n m0 m1) (χ : Bits (Fin ne ⊕ A.W) → ℂ) :
    wq A ω χ = ∑ x : Bits (Fin ne),
      wq A ω (res (fun f : Bits (Fin ne ⊕ A.W) => f ∘ Sum.inl = x) χ) := by
  have h : ∀ x : Bits (Fin ne),
      later A ω *ᵥ res (fun f : Bits (Fin ne ⊕ A.W) => f ∘ Sum.inl = x) χ =
        res (fun f : Bits (Fin ne ⊕ A.W) => f ∘ Sum.inl = x) (later A ω *ᵥ χ) := by
    intro x
    unfold later
    simp only [← mulVec_mulVec, circ_res]
  unfold wq
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_eq_single (f ∘ Sum.inl)]
  · unfold res
    rw [if_pos rfl]
  · intro y _ hy
    unfold res
    rw [if_neg (Ne.symm hy), map_zero, ite_self]
  · exact fun h => absurd (Finset.mem_univ _) h

open Classical in
/-- The paper's Claim 6.18, for one key. -/
lemma claim618 (k : Ke ne n m1) (b c : Bits (Fin m0)) :
    (winT A (mk k b) + winT A (mk k c)) / 2 ≤
      (wq A (mk k b) (psi A k b) + wq A (mk k b) (psi A k c) +
        wq A (mk k c) (psi A k b) + wq A (mk k c) (psi A k c)) / 4 +
        (Nk A k / 2 - Qk A k b c / 4) := by
  have key : wq A (mk k b) (psi A k b) - wq A (mk k b) (psi A k c) +
      (wq A (mk k c) (psi A k c) - wq A (mk k c) (psi A k b)) ≤ 2 * Nk A k - Qk A k b c := by
    rw [wq_slices (mk k b) (psi A k b), wq_slices (mk k b) (psi A k c),
      wq_slices (mk k c) (psi A k c), wq_slices (mk k c) (psi A k b),
      ← sum_slc_norm' hA k b]
    unfold Qk
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    set u := res (fun f : Bits (Fin ne ⊕ A.W) => f ∘ Sum.inl = x) (psi A k b) with hu
    set v := res (fun f : Bits (Fin ne ⊕ A.W) => f ∘ Sum.inl = x) (psi A k c) with hv
    set r := normSq (slc (psi A k b) x) with hr
    set ip := inner' (slc (psi A k b) x) (slc (psi A k c) x) with hip
    have nu : normSq u = r := normSq_res_slc _ _
    have nv' : normSq v = r := by
      rw [hv, normSq_res_slc, hr]
      exact slc_norm' hA k c b x
    have iuv : inner' u v = ip := by
      rw [hip]
      unfold inner'
      have split : ∑ f, star (u f) * v f =
          ∑ y : Bits (Fin ne), ∑ w : Bits A.W,
            star (u (Sum.elim y w)) * v (Sum.elim y w) := by
        rw [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin ne) A.W (ZMod 2)) _ _
          (fun f => by
            show star (u f) * v f = star (u (Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr))) *
              v (Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr))
            rw [Sum.elim_comp_inl_inr])
      rw [split, Finset.sum_eq_single x]
      · refine Finset.sum_congr rfl fun w _ => ?_
        have e : Sum.elim x w ∘ (Sum.inl : Fin ne → Fin ne ⊕ A.W) = x := rfl
        simp only [hu, hv, res, if_pos e, slc]
      · intro y _ hy
        refine Finset.sum_eq_zero fun w _ => ?_
        have e : ¬ (Sum.elim y w ∘ (Sum.inl : Fin ne → Fin ne ⊕ A.W) = x) := hy
        simp only [hu, res, if_neg e, star_zero, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    have ivu : Complex.normSq (inner' v u) = Complex.normSq ip := by
      have : inner' v u = (starRingEnd ℂ) (inner' u v) := by
        unfold inner'
        rw [map_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [← Complex.star_def, star_mul', star_star, mul_comm]
      rw [this, Complex.normSq_conj, iuv]
    have d1 := dist_bound (later A (mk k b)) (later_iso hA _) (Win A (mk k b)) u v r nu nv'
    have d2 := dist_bound (later A (mk k c)) (later_iso hA _) (Win A (mk k c)) v u r nv' nu
    rw [iuv] at d1
    rw [ivu] at d2
    have r0 : 0 ≤ r := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have rz : r = 0 → Complex.normSq ip = 0 := by
      intro h
      rw [hip, inner_zero_of_normSq' _ _ h, map_zero]
    have le : Complex.normSq ip ≤ r ^ 2 := by
      have h1 : ‖ip‖ ≤ r := by
        have t : ‖ip‖ ≤ ∑ w, (Complex.normSq (slc (psi A k b) x w) +
            Complex.normSq (slc (psi A k c) x w)) / 2 := by
          rw [hip]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
          rw [norm_mul, norm_star, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
          nlinarith [sq_nonneg (‖slc (psi A k b) x w‖ - ‖slc (psi A k c) x w‖)]
        rw [← Finset.sum_div, Finset.sum_add_distrib] at t
        have h2 : normSq (slc (psi A k c) x) = r := slc_norm' hA k c b x
        unfold normSq at h2 hr
        rw [h2, ← hr] at t
        linarith
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h := sqrt_half r (Complex.normSq ip) r0 le rz
    unfold wq
    linarith
  rw [winT_wq, winT_wq]
  linarith

end Later

/-! ### Assembly -/

section Assembly

variable {ne n m1 : ℕ} (A : MSAdv ne n 1 m1)

open Classical in
lemma assemble (hA : A.Valid .search) (hN : 0 < A.notAbortProb .search) (ν : ℝ)
    (h : (avg fun ω : GSample ne n 1 m1 =>
            avg fun b' : ZMod 2 =>
              let O := gOrc .search ω
              let ψ := A.beforeSplit .search
                (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1, fun _ => b', ω.2.2.2.2.2.2)
              let χ := A.gmat O A.g1R *ᵥ (A.gmat O A.g1L *ᵥ
                (A.gmat O (A.g2M 1) *ᵥ (A.gmat O A.g0R *ᵥ (A.gmat O A.g0L *ᵥ ψ))))
              ∑ f : Bits (Fin ne ⊕ A.W),
                if (∀ j, f (Sum.inr (A.b0L j)) = ω.2.2.2.2.2.1 j ∧
                      f (Sum.inr (A.b0R j)) = ω.2.2.2.2.2.1 j) ∧
                    (∀ j, f (Sum.inr (A.b1L j)) = ω.2.2.2.2.2.2 j ∧
                      f (Sum.inr (A.b1R j)) = ω.2.2.2.2.2.2 j)
                then Complex.normSq (χ f) else 0) /
          A.notAbortProb .search ≤ 1 / 2 + ν) :
    (avg fun ω : GSample ne n 1 m1 =>
        ∑ x : Bits (Fin ne),
          let φ : ZMod 2 → Bits A.W → ℂ := fun b w =>
            A.beforeSplit .search
              (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1, fun _ => b, ω.2.2.2.2.2.2)
              (Sum.elim x w)
          Complex.normSq (inner' (φ 0) (φ 1)) / normSq (φ 0)) /
      A.notAbortProb .search ≤
    4 * A.lossGivenNotAbort .search + 4 * ν := by
  simp only [wq_eq] at h
  set N := A.notAbortProb .search with hNd
  set c0 : Bits (Fin 1) := fun _ => 0 with hc0
  set c1 : Bits (Fin 1) := fun _ => 1 with hc1
  have two : ∀ f : ZMod 2 → ℝ, avg f = (f 0 + f 1) / 2 := by
    intro f
    unfold avg
    have u : ∑ z : ZMod 2, f z = f 0 + f 1 := Fin.sum_univ_two (fun z : Fin 2 => f z)
    rw [u, ZMod.card]
    push_cast
    ring
  have eQ : (avg fun ω : GSample ne n 1 m1 =>
        ∑ x : Bits (Fin ne),
          let φ : ZMod 2 → Bits A.W → ℂ := fun b w =>
            A.beforeSplit .search
              (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1, fun _ => b, ω.2.2.2.2.2.2)
              (Sum.elim x w)
          Complex.normSq (inner' (φ 0) (φ 1)) / normSq (φ 0)) =
      avg fun k : Ke ne n m1 => Qk A k c0 c1 := by
    rw [avg_split]
    congr 1
    funext k
    exact (avg_const' (Ω := Bits (Fin 1)) (Qk A k c0 c1))
  set M : Ke ne n m1 → ℝ := fun k =>
    (wq A (mk k c0) (psi A k c0) + wq A (mk k c0) (psi A k c1) +
      wq A (mk k c1) (psi A k c0) + wq A (mk k c1) (psi A k c1)) / 4 with hM
  have eM : (avg fun ω : GSample ne n 1 m1 =>
        avg fun b' : ZMod 2 =>
          wq A ω (A.beforeSplit .search
            (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1, fun _ => b', ω.2.2.2.2.2.2))) =
      avg M := by
    rw [avg_split]
    congr 1
    funext k
    rw [avg_bit, two, two]
    show ((wq A (mk k c0) (psi A k c0) + wq A (mk k c0) (psi A k c1)) / 2 +
      (wq A (mk k c1) (psi A k c0) + wq A (mk k c1) (psi A k c1)) / 2) / 2 = M k
    simp only [hM]
    ring
  have win : A.winProb .search =
      avg fun k : Ke ne n m1 => (winT A (mk k c0) + winT A (mk k c1)) / 2 := by
    rw [winProb_eq, avg_split]
    congr 1
    funext k
    rw [avg_bit]
  have main : A.winProb .search ≤
      avg M + (N / 2 - (avg fun k : Ke ne n m1 => Qk A k c0 c1) / 4) := by
    rw [win]
    refine (avg_mono _ _ fun k => claim618 hA k c0 c1).trans (le_of_eq ?_)
    rw [hNd, notAbort_eq hA]
    unfold avg
    simp only [hM, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
    ring
  rw [eQ]
  rw [eM] at h
  unfold MSAdv.lossGivenNotAbort
  rw [← hNd]
  rw [div_le_iff₀ hN] at h ⊢
  have e : A.winProb .search / N * N = A.winProb .search := div_mul_cancel₀ _ hN.ne'
  have e2 : (4 * (1 - A.winProb .search / N) + 4 * ν) * N =
      4 * N - 4 * A.winProb .search + 4 * ν * N := by
    linear_combination (-4 : ℝ) * e
  rw [e2]
  linarith

end Assembly

lemma negligible_four (ν : ℕ → ℝ) (h : PPADSIS.SubexpSIS.Negligible ν) :
    PPADSIS.SubexpSIS.Negligible (fun l => 4 * ν l) := by
  refine ⟨fun l => mul_nonneg (by norm_num) (h.1 l), fun c hc => ?_⟩
  obtain ⟨l0, hl⟩ := h.2 (c + 1) (by linarith)
  refine ⟨max l0 4, fun l hll => ?_⟩
  have h4 : (4 : ℝ) ≤ (l : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hll
  have l0' : (0 : ℝ) < (l : ℝ) := by linarith
  have e : (l : ℝ) ^ (-(c + 1)) = (l : ℝ) ^ (-c) * (l : ℝ)⁻¹ := by
    rw [neg_add, Real.rpow_add l0', Real.rpow_neg_one]
  have h1 := hl l (le_trans (le_max_left _ _) hll)
  rw [e] at h1
  have h2 : (l : ℝ)⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) h4
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg l0'.le (-c))
  linarith


end QubitTracking.Dev.Q713I
end

section
/-! Lemma 6.16 from Claim 6.19: assembly. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking

open QubitTracking.Dev.Q713I

theorem chk_lemma_6_16 (n ne m1 : ℕ → ℕ) (hn : PPADSIS.SubexpSIS.PolyBounded n)
    (hne : PPADSIS.SubexpSIS.PolyBounded ne) (hm1 : PPADSIS.SubexpSIS.PolyBounded m1)
    (hnl : ∀ l, l ≤ n l) (hm1pos : ∀ l, 1 ≤ l → 1 ≤ m1 l)
    (A : (l : ℕ) → MSAdv (ne l) (n l) 1 (m1 l)) (hA : MSEfficient (m0 := fun _ => 1) A .search)
    (hε' : ∃ p : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded p ∧
      ∀ l, (1 : ℝ) ≤ (p l : ℝ) * (A l).notAbortProb .search) :
    ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
      ∀ l,
        (avg fun ω : GSample (ne l) (n l) 1 (m1 l) =>
            ∑ x : Bits (Fin (ne l)),
              let φ : ZMod 2 → Bits (A l).W → ℂ := fun b w =>
                (A l).beforeSplit .search
                  (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1, fun _ => b, ω.2.2.2.2.2.2)
                  (Sum.elim x w)
              Complex.normSq (inner' (φ 0) (φ 1)) / normSq (φ 0)) /
          (A l).notAbortProb .search ≤
        4 * (A l).lossGivenNotAbort .search + ν l := by
  obtain ⟨ν, hν, h⟩ := claim_6_19 n ne m1 hn hne hm1 hnl hm1pos A hA hε'
  obtain ⟨p, hp, hpN⟩ := hε'
  obtain ⟨q, hq, hAq⟩ := hA
  refine ⟨fun l => 4 * ν l, negligible_four ν hν, fun l => ?_⟩
  have hN : 0 < (A l).notAbortProb .search := by
    by_contra c
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (p l)) (not_lt.1 c)
    have := hpN l
    linarith
  exact assemble (A l) (hAq l).1 hN (ν l) (h l)

end QubitTracking
end

theorem solution : type_of% @QubitTracking.chk_lemma_6_16 := @QubitTracking.chk_lemma_6_16
