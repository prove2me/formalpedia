-- Prove2me | solution 1 for QubitTracking.lemma_7_1_offcoset
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T13:42:34.977056+00:00
-- url     : https://prove2.me/submissions/235da95f-71ab-4990-9fea-f7fa2233ecf2

import Definitions.hex_f1.hex_27.Def_QubitTracking_Gate
import Definitions.hex_45.hex_4f.Def_QubitTracking_anchorVec
import Definitions.hex_76.hex_1b.Def_QubitTracking_MSAdv
import Definitions.hex_e1.hex_20.Def_QubitTracking_QueryAlg
import Theorems.hex_28.hex_a4.Thm_QubitTracking_lemma_5_1

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713BCore

section Norm

variable {β : Type} [Fintype β]

end Norm

section Run

variable {β : Type} [Fintype β] {γ : Type}

/-- Apply the matrices `M g` for `g` in the list, first element first. -/
noncomputable def run (M : γ → Matrix β β ℂ) (L : List γ) (ψ : β → ℂ) : β → ℂ :=
  L.foldl (fun v g => M g *ᵥ v) ψ

lemma run_nil (M : γ → Matrix β β ℂ) (ψ : β → ℂ) : run M [] ψ = ψ := rfl

lemma run_cons (M : γ → Matrix β β ℂ) (g : γ) (L : List γ) (ψ : β → ℂ) :
    run M (g :: L) ψ = run M L (M g *ᵥ ψ) := rfl

lemma run_append (M : γ → Matrix β β ℂ) (L L' : List γ) (ψ : β → ℂ) :
    run M (L ++ L') ψ = run M L' (run M L ψ) := by
  simp [run, List.foldl_append]

lemma foldl_mul_mulVec [DecidableEq β] (M : γ → Matrix β β ℂ) (L : List γ)
    (A : Matrix β β ℂ) (ψ : β → ℂ) :
    (L.foldl (fun acc g => M g * acc) A) *ᵥ ψ = run M L (A *ᵥ ψ) := by
  induction L generalizing A with
  | nil => rfl
  | cons g L ih =>
    rw [List.foldl_cons, ih, run_cons, mulVec_mulVec]

end Run

section Local

variable {ι : Type}

variable [Fintype ι] [DecidableEq ι]

end Local

section Gates

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The basis-state permutation of a query. -/
def tau {a c : ℕ} (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι) (out : Fin c → ι)
    (f : Bits ι) : Bits ι :=
  f + fun i => ∑ j, if out j = i then h (f ∘ inp) j else 0

lemma tau_off {a c : ℕ} (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι) (out : Fin c → ι)
    (f : Bits ι) (i : ι) (hi : ∀ j, out j ≠ i) : tau h inp out f i = f i := by
  simp [tau, hi]

lemma tau_out {a c : ℕ} (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι) (out : Fin c → ι)
    (hout : Function.Injective out) (f : Bits ι) (j : Fin c) :
    tau h inp out f (out j) = f (out j) + h (f ∘ inp) j := by
  simp [tau, hout.eq_iff]

lemma tau_inp {a c : ℕ} (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι) (out : Fin c → ι)
    (hw : Function.Injective (Sum.elim inp out)) (f : Bits ι) : tau h inp out f ∘ inp = f ∘ inp := by
  funext j
  refine tau_off h inp out f (inp j) (fun j' hj' => ?_)
  have := @hw (Sum.inr j') (Sum.inl j) hj'
  simp at this

lemma tau_tau {a c : ℕ} (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι) (out : Fin c → ι)
    (hw : Function.Injective (Sum.elim inp out)) (f : Bits ι) :
    tau h inp out (tau h inp out f) = f := by
  have e := tau_inp h inp out hw f
  funext i
  show tau h inp out f i + (∑ j, if out j = i then h (tau h inp out f ∘ inp) j else 0) = f i
  rw [e]
  show f i + (∑ j, if out j = i then h (f ∘ inp) j else 0) +
    (∑ j, if out j = i then h (f ∘ inp) j else 0) = f i
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

lemma queryMat_mulVec {a c : ℕ} (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι)
    (out : Fin c → ι) (hw : Function.Injective (Sum.elim inp out)) (ψ : Bits ι → ℂ) :
    queryMat h inp out *ᵥ ψ = fun f => ψ (tau h inp out f) := by
  classical
  have hout : Function.Injective out := fun x y hxy => by
    have := @hw (Sum.inr x) (Sum.inr y) hxy
    simpa using this
  have char : ∀ f g : Bits ι, ((∀ i, (∀ j, out j ≠ i) → f i = g i) ∧
      (∀ j, f (out j) = g (out j) + h (g ∘ inp) j)) ↔ g = tau h inp out f := by
    intro f g
    constructor
    · rintro ⟨h1, h2⟩
      have : f = tau h inp out g := by
        funext i
        by_cases hi : ∃ j, out j = i
        · obtain ⟨j, rfl⟩ := hi
          rw [tau_out h inp out hout]; exact h2 j
        · have hi' : ∀ j, out j ≠ i := fun j hj => hi ⟨j, hj⟩
          rw [tau_off h inp out g i hi']; exact h1 i hi'
      rw [this, tau_tau h inp out hw]
    · rintro rfl
      refine ⟨fun i hi => (tau_off h inp out f i hi).symm, fun j => ?_⟩
      rw [tau_out h inp out hout, tau_inp h inp out hw, add_assoc,
        CharTwo.add_self_eq_zero, add_zero]
  funext f
  simp only [mulVec, dotProduct, queryMat]
  rw [Finset.sum_eq_single (tau h inp out f)]
  · rw [if_pos ((char f _).2 rfl), one_mul]
  · intro g _ hg
    rw [if_neg (fun hc => hg ((char f g).1 hc)), zero_mul]
  · simp

variable {κ : Type} {inLen outLen : κ → ℕ}

end Gates

end QubitTracking.Dev.Q713BCore
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

/-- inverse matrix of an element of GL -/
def Ui (U : GL (Fin d) (ZMod 2)) : Matrix (Fin d) (Fin d) (ZMod 2) := ((U⁻¹ : GL (Fin d) (ZMod 2)) : Matrix (Fin d) (Fin d) (ZMod 2))

def Um (U : GL (Fin d) (ZMod 2)) : Matrix (Fin d) (Fin d) (ZMod 2) := (U : Matrix (Fin d) (Fin d) (ZMod 2))

lemma Ui_mul (U : GL (Fin d) (ZMod 2)) : Ui U * Um U = 1 := by
  unfold Ui Um; rw [← Units.val_mul]; simp

lemma Um_mul (U : GL (Fin d) (ZMod 2)) : Um U * Ui U = 1 := by
  unfold Ui Um; rw [← Units.val_mul]; simp

lemma Ui_mulVec_Um (U : GL (Fin d) (ZMod 2)) (y : Bits (Fin d)) : Ui U *ᵥ (Um U *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, Ui_mul, Matrix.one_mulVec]

lemma Um_mulVec_Ui (U : GL (Fin d) (ZMod 2)) (y : Bits (Fin d)) : Um U *ᵥ (Ui U *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, Um_mul, Matrix.one_mulVec]

lemma col_eq (U : GL (Fin d) (ZMod 2)) (j : Fin d) :
    (fun i => (U : Matrix (Fin d) (Fin d) (ZMod 2)) i j) = Um U *ᵥ Pi.single j 1 := by
  ext i; simp [Um, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- membership in `colSpan` in `U⁻¹`-coordinates. -/
lemma mem_colSpan_iff (U : GL (Fin d) (ZMod 2)) (k : ℕ) (s : Bits (Fin d)) :
    s ∈ colSpan U k ↔ ∀ i : Fin d, k ≤ (i : ℕ) → (Ui U *ᵥ s) i = 0 := by
  constructor
  · intro hs
    let P : Submodule (ZMod 2) (Bits (Fin d)) :=
      { carrier := {s | ∀ i : Fin d, k ≤ (i : ℕ) → (Ui U *ᵥ s) i = 0}
        add_mem' := by
          intro a b ha hb i hi
          simp [Matrix.mulVec_add, ha i hi, hb i hi]
        zero_mem' := by intro i _; simp
        smul_mem' := by
          intro c a ha i hi
          simp [Matrix.mulVec_smul, ha i hi] }
    have : colSpan U k ≤ P := by
      unfold colSpan
      rw [Submodule.span_le]
      rintro x ⟨j, hj, rfl⟩
      intro i hi
      show (Ui U *ᵥ _) i = 0
      rw [col_eq, Ui_mulVec_Um]
      have : i ≠ j := by
        intro h; subst h; omega
      simp [Pi.single_apply, this]
    exact this hs
  · intro h
    have hs : s = ∑ j : Fin d, (Ui U *ᵥ s) j • (fun i => (U : Matrix (Fin d) (Fin d) (ZMod 2)) i j) := by
      ext i
      conv_lhs => rw [← Um_mulVec_Ui U s]
      simp [Um, Matrix.mulVec, dotProduct, mul_comm]
    rw [hs]
    refine Submodule.sum_mem _ (fun j _ => ?_)
    by_cases hj : (j : ℕ) < k
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · rw [h j (by omega)]; simp

/-- membership in the dual of `colSpan` -/
lemma mem_perp_colSpan_iff (U : GL (Fin d) (ZMod 2)) (k : ℕ) (z : Bits (Fin d)) :
    z ∈ perp (colSpan U k) ↔ ∀ j : Fin d, (j : ℕ) < k → ((Um U)ᵀ *ᵥ z) j = 0 := by
  constructor
  · intro h j hj
    have := h _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    simpa [Matrix.mulVec, dotProduct, Um, mul_comm] using this
  · intro h s hs
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hs
    · rintro x ⟨j, hj, rfl⟩
      have := h j hj
      simpa [Matrix.mulVec, dotProduct, Um, mul_comm] using this
    · simp
    · intro x y _ _ hx hy; simp [dotProduct_add, hx, hy]
    · intro a x _ hx; simp [dotProduct_smul, hx]

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

/-- block indices -/
def i1 (a b c : ℕ) (hd : a + b + c = d) (i : Fin a) : Fin d := ⟨i, by omega⟩
def i2 (a b c : ℕ) (hd : a + b + c = d) (i : Fin b) : Fin d := ⟨a + i, by omega⟩
def i3 (a b c : ℕ) (hd : a + b + c = d) (i : Fin c) : Fin d := ⟨a + b + i, by omega⟩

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

lemma sgn_one : sgn (1 : ZMod 2) = -1 := by
  unfold sgn
  have : (1 : ZMod 2).val = 1 := rfl
  rw [this]; simp

lemma sgn_zero : sgn (0 : ZMod 2) = 1 := by
  unfold sgn
  have : (0 : ZMod 2).val = 0 := rfl
  rw [this]; simp

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [h11, sgn_zero, sgn_one]

lemma sum_zero_of_flip (f : Bits (Fin d) → ℂ) (e : Bits (Fin d)) (h : ∀ c, f (c + e) = - f c) :
    ∑ c, f c = 0 := by
  have h1 : ∑ c, f (c + e) = ∑ c, f c :=
    Fintype.sum_equiv (Equiv.addRight e) (fun c => f (c + e)) f (fun c => rfl)
  have h2 : ∑ c, f (c + e) = - ∑ c, f c := by simp [h]
  have : (2 : ℂ) * ∑ c, f c = 0 := by linear_combination (-1 : ℂ) * h1 + h2
  simpa using this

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

lemma card_bits (n : ℕ) : (Fintype.card (Bits (Fin n)) : ℂ) = 2 ^ n := by
  simp [Fintype.card_fun, ZMod.card]

lemma zmod2_add_eq_zero (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  revert a b; decide

lemma char_sum (n : ℕ) (a : Bits (Fin n)) :
    ∑ p : Bits (Fin n), sgn (a ⬝ᵥ p) = if a = 0 then (2 : ℂ) ^ n else 0 := by
  classical
  by_cases ha : a = 0
  · subst ha; simp [sgn_zero, card_bits]
  · rw [if_neg ha]
    obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
      by_contra h; push Not at h; exact ha (funext h)
    have hk1 : a k = 1 := by rcases zmod2_cases (a k) with h | h; exact absurd h hk; exact h
    apply sum_zero_of_flip _ (Pi.single k 1)
    intro p
    rw [dotProduct_add, dotProduct_single, hk1, sgn_add]
    simp [sgn_one]

end QubitTracking.Dev.F45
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

open Classical in
noncomputable def lift (ρ : α → β) (M : Matrix (Bits α) (Bits α) ℂ) : Matrix (Bits β) (Bits β) ℂ :=
  fun f g => if (∀ i, (∀ j, ρ j ≠ i) → f i = g i) then M (f ∘ ρ) (g ∘ ρ) else 0

lemma onWires_eq_lift {k : ℕ} (w : Fin k → β) (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) :
    onWires w U = lift w U := by
  ext f g
  unfold onWires lift
  congr

noncomputable def ext' (ρ : α → β) (y : Bits α) (f : Bits β) : Bits β := Function.extend ρ y f

lemma ext'_comp {ρ : α → β} (hρ : Function.Injective ρ) (y : Bits α) (f : Bits β) :
    ext' ρ y f ∘ ρ = y := funext fun j => hρ.extend_apply _ _ j

lemma ext'_at {ρ : α → β} (hρ : Function.Injective ρ) (y : Bits α) (f : Bits β) (j : α) :
    ext' ρ y f (ρ j) = y j := hρ.extend_apply _ _ j

lemma ext'_off (ρ : α → β) (y : Bits α) (f : Bits β) (i : β) (hi : ∀ j, ρ j ≠ i) :
    ext' ρ y f i = f i :=
  Function.extend_apply' _ _ _ (fun ⟨j, hj⟩ => hi j hj)

lemma ext'_eq_of {ρ : α → β} (hρ : Function.Injective ρ) (f g : Bits β)
    (h : ∀ i, (∀ j, ρ j ≠ i) → f i = g i) : ext' ρ (g ∘ ρ) f = g := by
  funext i
  by_cases hi : ∃ j, ρ j = i
  · obtain ⟨j, rfl⟩ := hi
    exact ext'_at hρ _ _ _
  · rw [ext'_off ρ _ _ i (fun j hj => hi ⟨j, hj⟩)]
    exact h i (fun j hj => hi ⟨j, hj⟩)

lemma lift_mulVec {ρ : α → β} (hρ : Function.Injective ρ) (M : Matrix (Bits α) (Bits α) ℂ)
    (ψ : Bits β → ℂ) (f : Bits β) :
    (lift ρ M *ᵥ ψ) f = ∑ y : Bits α, M (f ∘ ρ) y * ψ (ext' ρ y f) := by
  classical
  have hinj : Function.Injective (fun y => ext' ρ y f) := fun a b hab => by
    rw [← ext'_comp hρ a f, ← ext'_comp hρ b f]
    exact congrArg (· ∘ ρ) hab
  simp only [mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun y => ext' ρ y f)))]
  · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold lift
    rw [if_pos (fun i hi => (ext'_off ρ y f i hi).symm), ext'_comp hρ]
  · intro g _ hg
    unfold lift
    rw [if_neg, zero_mul]
    intro h
    exact hg (Finset.mem_image.2 ⟨g ∘ ρ, Finset.mem_univ _, ext'_eq_of hρ f g h⟩)

lemma lift_one {ρ : α → β} (hρ : Function.Injective ρ) : lift ρ (1 : Matrix (Bits α) (Bits α) ℂ) = 1 := by
  classical
  ext f g
  unfold lift
  by_cases h : f = g
  · subst h; simp
  · rw [one_apply_ne h]
    split_ifs with hc
    · rw [one_apply_ne]
      intro he
      apply h
      rw [← ext'_eq_of hρ g f (fun i hi => (hc i hi).symm), he,
        ext'_eq_of hρ g g (fun _ _ => rfl)]
    · rfl

lemma lift_mul {ρ : α → β} (hρ : Function.Injective ρ) (M N : Matrix (Bits α) (Bits α) ℂ) :
    lift ρ (M * N) = lift ρ M * lift ρ N := by
  classical
  ext f h
  have e : (lift ρ M * lift ρ N) f h = (lift ρ M *ᵥ (fun g => lift ρ N g h)) f := rfl
  rw [e, lift_mulVec hρ]
  by_cases hfh : ∀ i, (∀ j, ρ j ≠ i) → f i = h i
  · have e1 : ∀ y, lift ρ N (ext' ρ y f) h = N y (h ∘ ρ) := by
      intro y
      unfold lift
      rw [if_pos (fun i hi => (ext'_off ρ y f i hi).trans (hfh i hi)), ext'_comp hρ]
    simp_rw [e1]
    unfold lift
    rw [if_pos hfh, mul_apply]
  · have e1 : ∀ y, lift ρ N (ext' ρ y f) h = 0 := by
      intro y
      unfold lift
      rw [if_neg]
      exact fun hc => hfh (fun i hi => (ext'_off ρ y f i hi).symm.trans (hc i hi))
    simp_rw [e1, mul_zero, Finset.sum_const_zero]
    unfold lift
    rw [if_neg hfh]

lemma lift_lift {γ : Type} [Fintype γ] [DecidableEq γ] {ρ : α → β} {σ : γ → α}
    (hρ : Function.Injective ρ) (M : Matrix (Bits γ) (Bits γ) ℂ) :
    lift ρ (lift σ M) = lift (ρ ∘ σ) M := by
  classical
  ext f g
  unfold lift
  rw [← ite_and]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h1, h2⟩ i hi
    by_cases hr : ∃ a, ρ a = i
    · obtain ⟨a, rfl⟩ := hr
      exact h2 a (fun j hj => hi j (by simp [hj]))
    · exact h1 i (fun j hj => hr ⟨j, hj⟩)
  · intro h
    refine ⟨fun i hi => h i (fun j hj => hi (σ j) hj), fun a ha => ?_⟩
    exact h (ρ a) (fun j hj => ha j (hρ hj))

lemma lift_onWires {ρ : α → β} (hρ : Function.Injective ρ) {k : ℕ} (w : Fin k → α)
    (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) :
    lift ρ (onWires w U) = onWires (ρ ∘ w) U := by
  rw [onWires_eq_lift, onWires_eq_lift, lift_lift hρ]

lemma lift_queryMat {ρ : α → β} (hρ : Function.Injective ρ) {a c : ℕ}
    (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → α) (out : Fin c → α) :
    lift ρ (queryMat h inp out) = queryMat h (ρ ∘ inp) (ρ ∘ out) := by
  classical
  ext f g
  unfold lift queryMat
  rw [← ite_and]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i hi => ?_, fun j => h3 j⟩
    by_cases hr : ∃ x, ρ x = i
    · obtain ⟨x, rfl⟩ := hr
      exact h2 x (fun j hj => hi j (by simp [hj]))
    · exact h1 i (fun j hj => hr ⟨j, hj⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => h1 i (fun j hj => hi (out j) hj), fun x hx => ?_, fun j => h2 j⟩
    exact h1 (ρ x) (fun j hj => hx j (hρ hj))

lemma gate_map_mat {κ : Type} {inLen outLen : κ → ℕ} {ρ : α → β} (hρ : Function.Injective ρ)
    (orc : OracleAssign κ inLen outLen) (g : Gate α κ inLen outLen) :
    (g.map ρ).mat orc = lift ρ (g.mat orc) := by
  cases g with
  | one c U =>
    show onWires (fun _ : Fin 1 => ρ c) _ = lift ρ (onWires (fun _ : Fin 1 => c) _)
    rw [lift_onWires hρ]; rfl
  | two c₁ c₂ U =>
    show onWires (pairWires (ρ c₁) (ρ c₂)) _ = lift ρ (onWires (pairWires c₁ c₂) _)
    rw [lift_onWires hρ]
    congr 1
    funext i
    fin_cases i <;> rfl
  | query k inp out =>
    show queryMat (orc k) (ρ ∘ inp) (ρ ∘ out) = lift ρ (queryMat (orc k) inp out)
    rw [lift_queryMat hρ]

lemma circMat_mulVec {κ : Type} {inLen outLen : κ → ℕ} (orc : OracleAssign κ inLen outLen)
    (gs : List (Gate β κ inLen outLen)) (ψ : Bits β → ℂ) :
    circMat orc gs *ᵥ ψ = Q713BCore.run (fun g => g.mat orc) gs ψ := by
  unfold circMat
  rw [Q713BCore.foldl_mul_mulVec, one_mulVec]

lemma circMat_append {κ : Type} {inLen outLen : κ → ℕ} (orc : OracleAssign κ inLen outLen)
    (gs hs : List (Gate β κ inLen outLen)) :
    circMat orc (gs ++ hs) = circMat orc hs * circMat orc gs := by
  refine Matrix.ext_iff_mulVec.2 fun ψ => ?_
  rw [← mulVec_mulVec, circMat_mulVec, circMat_mulVec, circMat_mulVec, Q713BCore.run_append]

lemma circMat_nil {κ : Type} {inLen outLen : κ → ℕ} (orc : OracleAssign κ inLen outLen) :
    circMat orc ([] : List (Gate β κ inLen outLen)) = 1 := rfl

lemma circMat_cons {κ : Type} {inLen outLen : κ → ℕ} (orc : OracleAssign κ inLen outLen)
    (g : Gate β κ inLen outLen) (gs : List (Gate β κ inLen outLen)) :
    circMat orc (g :: gs) = circMat orc gs * g.mat orc := by
  have : circMat orc [g] = g.mat orc := by simp [circMat]
  rw [show g :: gs = [g] ++ gs from rfl, circMat_append, this]

lemma circMat_map {κ : Type} {inLen outLen : κ → ℕ} {ρ : α → β} (hρ : Function.Injective ρ)
    (orc : OracleAssign κ inLen outLen) (gs : List (Gate α κ inLen outLen)) :
    circMat orc (gs.map (Gate.map ρ)) = lift ρ (circMat orc gs) := by
  induction gs with
  | nil => rw [List.map_nil, circMat_nil, circMat_nil, lift_one hρ]
  | cons g gs ih =>
    rw [List.map_cons, circMat_cons, circMat_cons, ih, gate_map_mat hρ, lift_mul hρ]

end lift

/-! ### one- and two-qubit actions -/

section act

variable {β : Type} [Fintype β] [DecidableEq β]

noncomputable def oneMat (M : Matrix (ZMod 2) (ZMod 2) ℂ) : Matrix (Bits (Fin 1)) (Bits (Fin 1)) ℂ :=
  fun x y => M (x 0) (y 0)

noncomputable def ctrlMat (M : ZMod 2 → Matrix (ZMod 2) (ZMod 2) ℂ) :
    Matrix (Bits (Fin 2)) (Bits (Fin 2)) ℂ :=
  fun x y => if x 0 = y 0 then M (x 0) (x 1) (y 1) else 0

lemma sum_bits1 (F : Bits (Fin 1) → ℂ) : ∑ y, F y = ∑ a : ZMod 2, F (fun _ => a) :=
  (Equiv.sum_comp (Equiv.funUnique (Fin 1) (ZMod 2)).symm F).symm

lemma sum_bits2 (F : Bits (Fin 2) → ℂ) : ∑ y, F y = ∑ a : ZMod 2, ∑ b : ZMod 2, F ![a, b] := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv (ZMod 2)).symm F, Fintype.sum_prod_type]
  rfl

lemma oneMat_unitary (M : Matrix (ZMod 2) (ZMod 2) ℂ) (h : Mᴴ * M = 1) :
    oneMat M ∈ Matrix.unitaryGroup (Bits (Fin 1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext x y
  rw [mul_apply, sum_bits1]
  have := congrFun (congrFun h (x 0)) (y 0)
  rw [mul_apply] at this
  refine this.trans ?_
  have e : x 0 = y 0 ↔ x = y := by
    constructor
    · intro h0; funext i; rw [Subsingleton.elim i 0]; exact h0
    · rintro rfl; rfl
  simp [Matrix.one_apply, e]

lemma ctrlMat_unitary (M : ZMod 2 → Matrix (ZMod 2) (ZMod 2) ℂ) (h : ∀ c, (M c)ᴴ * M c = 1) :
    ctrlMat M ∈ Matrix.unitaryGroup (Bits (Fin 2)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext x y
  rw [mul_apply, sum_bits2]
  have e : ∀ a b : ZMod 2, (star (ctrlMat M)) x ![a, b] * ctrlMat M ![a, b] y =
      if a = x 0 then (if x 0 = y 0 then (M (x 0))ᴴ (x 1) b * M (x 0) b (y 1) else 0) else 0 := by
    intro a b
    have e0 : (![a, b] : Fin 2 → ZMod 2) 0 = a := rfl
    have e1 : (![a, b] : Fin 2 → ZMod 2) 1 = b := rfl
    simp only [Matrix.star_apply, ctrlMat, e0, e1, conjTranspose_apply]
    by_cases ha : a = x 0
    · subst ha
      by_cases hy : x 0 = y 0
      · simp [hy]
      · simp [hy]
    · simp [ha]
  simp_rw [e]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hxy : x = y ↔ (x 0 = y 0 ∧ x 1 = y 1) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩; funext i; fin_cases i; exact h0; exact h1
  by_cases h0 : x 0 = y 0
  · simp only [if_pos h0]
    have := congrFun (congrFun (h (x 0)) (x 1)) (y 1)
    rw [mul_apply] at this
    rw [this]
    simp [Matrix.one_apply, hxy, h0]
  · simp only [if_neg h0, Finset.sum_const_zero]
    simp [hxy, h0]

lemma ext'_one (t : β) (a : ZMod 2) (f : Bits β) :
    ext' (fun _ : Fin 1 => t) (fun _ => a) f = Function.update f t a := by
  funext i
  by_cases h : i = t
  · subst h
    rw [Function.update_self]
    exact ext'_at (ρ := fun _ : Fin 1 => i) (fun a b _ => Subsingleton.elim a b) _ _ 0
  · rw [Function.update_of_ne h, ext'_off _ _ _ _ (fun _ hj => h hj.symm)]

lemma one_mulVec_apply (t : β) (M : Matrix (ZMod 2) (ZMod 2) ℂ) (ψ : Bits β → ℂ) (f : Bits β) :
    (onWires (fun _ : Fin 1 => t) (oneMat M) *ᵥ ψ) f =
      ∑ a : ZMod 2, M (f t) a * ψ (Function.update f t a) := by
  rw [onWires_eq_lift, lift_mulVec (fun a b _ => Subsingleton.elim a b), sum_bits1]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ext'_one]
  rfl

lemma pair_injective {c t : β} (h : c ≠ t) : Function.Injective (pairWires c t) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [pairWires] at hab ⊢
  · exact h hab
  · exact h hab.symm

lemma ext'_two {c t : β} (h : c ≠ t) (a b : ZMod 2) (f : Bits β) :
    ext' (pairWires c t) ![a, b] f = Function.update (Function.update f c a) t b := by
  funext i
  by_cases hit : i = t
  · subst hit
    rw [Function.update_self]
    exact ext'_at (pair_injective h) _ _ 1
  · rw [Function.update_of_ne hit]
    by_cases hic : i = c
    · subst hic
      rw [Function.update_self]
      exact ext'_at (pair_injective h) _ _ 0
    · rw [Function.update_of_ne hic, ext'_off]
      intro j hj
      fin_cases j
      · exact hic hj.symm
      · exact hit hj.symm

lemma ctrl_mulVec_apply {c t : β} (h : c ≠ t) (M : ZMod 2 → Matrix (ZMod 2) (ZMod 2) ℂ)
    (ψ : Bits β → ℂ) (f : Bits β) :
    (onWires (pairWires c t) (ctrlMat M) *ᵥ ψ) f =
      ∑ b : ZMod 2, M (f c) (f t) b * ψ (Function.update f t b) := by
  rw [onWires_eq_lift, lift_mulVec (pair_injective h), sum_bits2]
  have e : ∀ a b : ZMod 2, ctrlMat M (f ∘ pairWires c t) ![a, b] * ψ (ext' (pairWires c t) ![a, b] f)
      = if f c = a then M (f c) (f t) b * ψ (Function.update f t b) else 0 := by
    intro a b
    have e0 : (f ∘ pairWires c t) 0 = f c := rfl
    have e1 : (f ∘ pairWires c t) 1 = f t := rfl
    have e2 : (![a, b] : Fin 2 → ZMod 2) 0 = a := rfl
    have e3 : (![a, b] : Fin 2 → ZMod 2) 1 = b := rfl
    simp only [ctrlMat, e0, e1, e2, e3, ext'_two h]
    split_ifs with ha
    · rw [← ha, Function.update_eq_self]
    · simp
  simp_rw [e]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

end act

/-! ### the matrices -/

noncomputable def Xm : Matrix (ZMod 2) (ZMod 2) ℂ := fun a b => if a = b + 1 then 1 else 0

noncomputable def Vm : Matrix (ZMod 2) (ZMod 2) ℂ :=
  fun a b => if a = b then (1 + Complex.I) / 2 else (1 - Complex.I) / 2

lemma sum_z2 (F : ZMod 2 → ℂ) : ∑ a, F a = F 0 + F 1 := Fin.sum_univ_two F

lemma z2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma star_half_p : (starRingEnd ℂ) ((1 + Complex.I) / 2) = (1 - Complex.I) / 2 := by
  rw [map_div₀, map_add, map_one, Complex.conj_I, map_ofNat]; ring

lemma star_half_m : (starRingEnd ℂ) ((1 - Complex.I) / 2) = (1 + Complex.I) / 2 := by
  rw [map_div₀, map_sub, map_one, Complex.conj_I, map_ofNat]; ring

lemma Vm_H : Vmᴴ = fun a b => if a = b then (1 - Complex.I) / 2 else (1 + Complex.I) / 2 := by
  ext a b
  simp only [conjTranspose_apply, Vm, eq_comm (a := b)]
  split_ifs
  · exact star_half_p
  · exact star_half_m

lemma z2_10 : ((1 : ZMod 2) = 0) = False := by simp
lemma z2_01 : ((0 : ZMod 2) = 1) = False := by simp
lemma z2_11 : ((1 : ZMod 2) + 1) = 0 := by decide

lemma Vm_mul_Vm : Vm * Vm = Xm := by
  ext a b
  rw [mul_apply, sum_z2]
  rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;>
    simp only [Vm, Xm, z2_10, z2_01, z2_11, zero_add, if_true, if_false] <;>
    (ring_nf; try simp only [Complex.I_sq]) <;> ring

lemma Vm_unitary : Vmᴴ * Vm = 1 := by
  ext a b
  rw [mul_apply, sum_z2, Vm_H]
  rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;>
    simp only [Vm, Matrix.one_apply, z2_10, z2_01, if_true, if_false] <;>
    (ring_nf; try simp only [Complex.I_sq]) <;> ring

lemma Vm_unitary' : Vm * Vmᴴ = 1 := mul_eq_one_comm.1 Vm_unitary

lemma Xm_unitary : Xmᴴ * Xm = 1 := by
  ext a b
  rw [mul_apply, sum_z2]
  rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;>
    simp [Xm, Matrix.one_apply, z2_11]

noncomputable def ctl (W : Matrix (ZMod 2) (ZMod 2) ℂ) : ZMod 2 → Matrix (ZMod 2) (ZMod 2) ℂ :=
  fun c => if c = 1 then W else 1

lemma ctl_unitary (W : Matrix (ZMod 2) (ZMod 2) ℂ) (h : Wᴴ * W = 1) (c : ZMod 2) :
    (ctl W c)ᴴ * ctl W c = 1 := by
  unfold ctl
  split_ifs
  · exact h
  · simp

noncomputable def uX : Matrix.unitaryGroup (Bits (Fin 1)) ℂ :=
  ⟨oneMat Xm, oneMat_unitary _ Xm_unitary⟩

noncomputable def uCtl (W : Matrix (ZMod 2) (ZMod 2) ℂ) (h : Wᴴ * W = 1) :
    Matrix.unitaryGroup (Bits (Fin 2)) ℂ :=
  ⟨ctrlMat (ctl W), ctrlMat_unitary _ (ctl_unitary W h)⟩

noncomputable def uCX : Matrix.unitaryGroup (Bits (Fin 2)) ℂ := uCtl Xm Xm_unitary
noncomputable def uCV : Matrix.unitaryGroup (Bits (Fin 2)) ℂ := uCtl Vm Vm_unitary
noncomputable def uCVd : Matrix.unitaryGroup (Bits (Fin 2)) ℂ :=
  uCtl Vmᴴ (by rw [conjTranspose_conjTranspose]; exact Vm_unitary')

/-- The three-matrix identity behind the five-gate decomposition of the Toffoli gate. -/
lemma toff_mat (a b : ZMod 2) :
    ctl Vm a * ctl Vmᴴ (a + b) * ctl Vm b = ctl Xm (a * b) := by
  rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;>
    simp [ctl, z2_11, Vm_unitary, Vm_unitary', Vm_mul_Vm]

/-! ### Hadamard -/

lemma had_star (n : ℕ) : (hadamard (Fin n))ᴴ = hadamard (Fin n) := by
  ext x y
  have hs : ∀ z : ZMod 2, (starRingEnd ℂ) (sgn z) = sgn z := by
    intro z; simp [sgn]
  simp only [conjTranspose_apply, hadamard, star_mul', star_inv₀, star_pow]
  rw [dotProduct_comm y x]
  have h2 : star ((Real.sqrt 2 : ℂ)) = (Real.sqrt 2 : ℂ) := Complex.conj_ofReal _
  have h3 : star (sgn (x ⬝ᵥ y)) = sgn (x ⬝ᵥ y) := hs _
  rw [h2, h3]

lemma had_mul_had (n : ℕ) : hadamard (Fin n) * hadamard (Fin n) = 1 := by
  ext x y
  rw [mul_apply]
  have e : ∀ z : Bits (Fin n), hadamard (Fin n) x z * hadamard (Fin n) z y =
      ((Real.sqrt 2 : ℂ) ^ n)⁻¹ * ((Real.sqrt 2 : ℂ) ^ n)⁻¹ * sgn ((x + y) ⬝ᵥ z) := by
    intro z
    simp only [hadamard, Fintype.card_fin]
    rw [add_dotProduct, sgn_add, dotProduct_comm z y]
    ring
  simp_rw [e]
  rw [← Finset.mul_sum, char_sum]
  have h2 : x + y = 0 ↔ x = y := by
    constructor
    · intro h; funext j; exact (zmod2_add_eq_zero _ _).1 (congrFun h j)
    · intro h; funext j; exact (zmod2_add_eq_zero _ _).2 (congrFun h j)
  have hr : (Real.sqrt 2 : ℂ) ^ n * (Real.sqrt 2 : ℂ) ^ n = 2 ^ n := by
    rw [← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  rw [Matrix.one_apply]
  by_cases h : x = y
  · rw [if_pos (h2.2 h), if_pos h, ← mul_inv, hr, inv_mul_cancel₀]
    exact pow_ne_zero _ two_ne_zero
  · rw [if_neg (fun c => h (h2.1 c)), if_neg h, mul_zero]

noncomputable def uH : Matrix.unitaryGroup (Bits (Fin 1)) ℂ :=
  ⟨hadamard (Fin 1), by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, had_star, had_mul_had]⟩

noncomputable def h1 (a b : ZMod 2) : ℂ := (Real.sqrt 2 : ℂ)⁻¹ * sgn (a * b)

lemma uH_apply (x y : Bits (Fin 1)) : (uH : Matrix (Bits (Fin 1)) (Bits (Fin 1)) ℂ) x y = h1 (x 0) (y 0) := by
  show hadamard (Fin 1) x y = _
  simp [hadamard, h1, dotProduct]

section hlayer

variable {β : Type} [Fintype β] [DecidableEq β] {κ : Type} {inLen outLen : κ → ℕ}

lemma had_one_apply (orc : OracleAssign κ inLen outLen) (t : β) (ψ : Bits β → ℂ) (f : Bits β) :
    ((Gate.one t uH : Gate β κ inLen outLen).mat orc *ᵥ ψ) f =
      ∑ a : ZMod 2, h1 (f t) a * ψ (Function.update f t a) := by
  have e : (uH : Matrix (Bits (Fin 1)) (Bits (Fin 1)) ℂ) = oneMat (fun a b => h1 a b) := by
    ext x y; rw [uH_apply]; rfl
  show (onWires (fun _ : Fin 1 => t) (uH : Matrix _ _ ℂ) *ᵥ ψ) f = _
  rw [e]
  exact one_mulVec_apply t (fun a b => h1 a b) ψ f

open Classical in
/-- Product of one-qubit Hadamards over a duplicate-free list of wires. -/
lemma had_list (orc : OracleAssign κ inLen outLen) {d : ℕ} (w : Fin d → β) (hw : Function.Injective w)
    (L : List (Fin d)) (hL : L.Nodup) (ψ : Bits β → ℂ) (f : Bits β) :
    (circMat orc (L.map fun j => (Gate.one (w j) uH : Gate β κ inLen outLen)) *ᵥ ψ) f =
      ∑ y : Bits β, if (∀ i, (∀ j ∈ L, w j ≠ i) → f i = y i)
        then (∏ j ∈ L.toFinset, h1 (f (w j)) (y (w j))) * ψ y else 0 := by
  induction L using List.reverseRecOn generalizing f with
  | nil =>
    simp only [List.map_nil, circMat_nil, one_mulVec, List.toFinset_nil, Finset.prod_empty, one_mul]
    rw [Finset.sum_eq_single f]
    · simp
    · intro y _ hy
      rw [if_neg]
      intro h
      exact hy (funext fun i => (h i (by simp)).symm)
    · simp
  | append_singleton L a ih =>
    have haL : a ∉ L := by
      intro h
      rw [List.nodup_append] at hL
      exact hL.2.2 a h a (by simp) rfl
    have hL' : L.Nodup := (List.nodup_append.1 hL).1
    rw [List.map_append, circMat_append, ← mulVec_mulVec]
    have e1 : circMat orc ([a].map fun j => (Gate.one (w j) uH : Gate β κ inLen outLen)) =
        (Gate.one (w a) uH : Gate β κ inLen outLen).mat orc := by
      simp [circMat]
    rw [e1, had_one_apply]
    simp_rw [ih hL', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hprod : ∀ b : ZMod 2, (∏ j ∈ L.toFinset, h1 (Function.update f (w a) b (w j)) (y (w j))) =
        ∏ j ∈ L.toFinset, h1 (f (w j)) (y (w j)) := by
      intro b
      refine Finset.prod_congr rfl fun j hj => ?_
      have : w j ≠ w a := fun h => haL (hw h ▸ List.mem_toFinset.1 hj)
      rw [Function.update_of_ne this]
    have hcond : ∀ b : ZMod 2, (∀ i, (∀ j ∈ L, w j ≠ i) → Function.update f (w a) b i = y i) ↔
        (b = y (w a) ∧ ∀ i, (∀ j ∈ L ++ [a], w j ≠ i) → f i = y i) := by
      intro b
      constructor
      · intro h
        refine ⟨?_, fun i hi => ?_⟩
        · have := h (w a) (fun j hj he => haL (hw he ▸ hj))
          rwa [Function.update_self] at this
        · have hia : i ≠ w a := fun he => hi a (by simp) he.symm
          have := h i (fun j hj => hi j (by simp [hj]))
          rwa [Function.update_of_ne hia] at this
      · rintro ⟨hb, h⟩ i hi
        by_cases hia : i = w a
        · subst hia; rw [Function.update_self, hb]
        · rw [Function.update_of_ne hia]
          refine h i (fun j hj => ?_)
          rcases List.mem_append.1 hj with hj | hj
          · exact hi j hj
          · rw [List.mem_singleton.1 hj]; exact Ne.symm hia
    simp_rw [hprod, hcond]
    have hfin : (L ++ [a]).toFinset = insert a L.toFinset := by
      ext x; simp [or_comm]
    rw [hfin, Finset.prod_insert (by simpa using haL)]
    simp only [ite_and, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ (y (w a))]
    simp only [Finset.mem_univ, if_true]
    split_ifs
    · ring
    · rfl

lemma sgn_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) : sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [sgn_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sgn_add, ih]

/-- A layer of Hadamards on the wires `w` is `H^{⊗d}` on them. -/
lemma had_layer (orc : OracleAssign κ inLen outLen) {d : ℕ} (w : Fin d → β) (hw : Function.Injective w) :
    circMat orc ((List.finRange d).map fun j => (Gate.one (w j) uH : Gate β κ inLen outLen)) =
      onWires w (hadamard (Fin d)) := by
  classical
  refine Matrix.ext_iff_mulVec.2 fun ψ => funext fun f => ?_
  rw [had_list orc w hw _ (List.nodup_finRange d)]
  simp only [mulVec, dotProduct, onWires, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine if_congr ?_ ?_ rfl
  · simp
  · have : (List.finRange d).toFinset = Finset.univ := by ext; simp
    rw [this]
    congr 1
    unfold h1 hadamard
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, inv_pow]
    simp only [dotProduct, Function.comp, sgn_sum]

end hlayer

end QubitTracking.Dev.Q713D
end

section
/-! Reversible classical circuits from one- and two-qubit gates, and a circuit computing the dual
secret key (in particular the inverse of the change of basis). -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713D

abbrev CG (ι : Type) : Type := Gate ι Empty Empty.elim Empty.elim

noncomputable abbrev noOrc : OracleAssign Empty Empty.elim Empty.elim := fun e => e.elim

/-- Classical reversible operations. -/
inductive COp (ι : Type) : Type
  | x (t : ι)
  | cnot (c t : ι)
  | toff (a b t : ι)

namespace COp

variable {ι ι' : Type}

def target : COp ι → ι
  | x t => t
  | cnot _ t => t
  | toff _ _ t => t

def val (b : Bits ι) : COp ι → ZMod 2
  | x _ => 1
  | cnot c _ => b c
  | toff a a' _ => b a * b a'

def Ctl : COp ι → ι → Prop
  | x _, _ => False
  | cnot c _, w => w = c
  | toff a b _, w => w = a ∨ w = b

def Valid (o : COp ι) : Prop := ¬ o.Ctl o.target

def map (e : ι → ι') : COp ι → COp ι'
  | x t => x (e t)
  | cnot c t => cnot (e c) (e t)
  | toff a b t => toff (e a) (e b) (e t)

variable [DecidableEq ι]

def act (o : COp ι) (b : Bits ι) : Bits ι := Function.update b o.target (b o.target + o.val b)

noncomputable def gates : COp ι → List (CG ι)
  | x t => [.one t uX]
  | cnot c t => [.two c t uCX]
  | toff a b t =>
      if a = b then [.two a t uCX]
      else [.two b t uCV, .two a b uCX, .two b t uCVd, .two a b uCX, .two a t uCV]

lemma length_gates (o : COp ι) : o.gates.length ≤ 5 := by
  cases o with
  | x t => simp [gates]
  | cnot c t => simp [gates]
  | toff a b t =>
    simp only [gates]
    split_ifs <;> simp

lemma val_congr (o : COp ι) (b b' : Bits ι) (h : ∀ w, o.Ctl w → b w = b' w) : o.val b = o.val b' := by
  cases o with
  | x t => rfl
  | cnot c t => exact h c rfl
  | toff a a' t =>
    show b a * b a' = b' a * b' a'
    rw [h a (Or.inl rfl), h a' (Or.inr rfl)]

lemma val_act (o : COp ι) (h : o.Valid) (b : Bits ι) : o.val (o.act b) = o.val b := by
  refine val_congr _ _ _ (fun w hw => ?_)
  unfold act
  rw [Function.update_of_ne]
  rintro rfl
  exact h hw

lemma act_act (o : COp ι) (h : o.Valid) (b : Bits ι) : o.act (o.act b) = b := by
  have hv := val_act o h b
  funext w
  by_cases hw : w = o.target
  · subst hw
    unfold act at hv ⊢
    rw [Function.update_self, hv, Function.update_self, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · unfold act
    rw [Function.update_of_ne hw, Function.update_of_ne hw]

lemma wf_gates (o : COp ι) (h : o.Valid) : ∀ g ∈ o.gates, g.WellFormed := by
  cases o with
  | x t => simp [gates, Gate.WellFormed]
  | cnot c t =>
    have : c ≠ t := fun e => h (by simp [Ctl, target, e])
    simp [gates, Gate.WellFormed, this]
  | toff a b t =>
    have ha : a ≠ t := fun e => h (by simp [Ctl, target, e])
    have hb : b ≠ t := fun e => h (by simp [Ctl, target, e])
    by_cases hab : a = b
    · subst hab
      simp [gates, Gate.WellFormed, ha]
    · simp [gates, hab, Gate.WellFormed, ha, hb]

variable [Fintype ι]

lemma ctl2_apply (c t : ι) (h : c ≠ t) (W : Matrix (ZMod 2) (ZMod 2) ℂ) (hW : Wᴴ * W = 1)
    (ψ : Bits ι → ℂ) (f : Bits ι) :
    ((Gate.two c t (uCtl W hW) : CG ι).mat noOrc *ᵥ ψ) f =
      ∑ y : ZMod 2, ctl W (f c) (f t) y * ψ (Function.update f t y) :=
  ctrl_mulVec_apply h (ctl W) ψ f

lemma Xsum (z : ZMod 2) (F : ZMod 2 → ℂ) : ∑ y : ZMod 2, Xm z y * F y = F (z + 1) := by
  rw [sum_z2]
  rcases z2_cases z with rfl | rfl <;> simp [Xm, z2_11]

lemma cnot_apply (c t : ι) (h : c ≠ t) (ψ : Bits ι → ℂ) (f : Bits ι) :
    ((Gate.two c t uCX : CG ι).mat noOrc *ᵥ ψ) f = ψ (Function.update f t (f t + f c)) := by
  unfold uCX
  rw [ctl2_apply c t h]
  unfold ctl
  rcases z2_cases (f c) with h0 | h0
  · rw [h0]
    simp only [z2_01, if_false, add_zero, Function.update_eq_self]
    rw [sum_z2]
    have hu : Function.update f t (f t) = f := Function.update_eq_self t f
    rcases z2_cases (f t) with h1 | h1 <;> rw [h1] at hu ⊢ <;>
      simp [Matrix.one_apply, hu]
  · rw [h0]
    simp only [if_true]
    rw [Xsum]

lemma toff_five (a b t : ι) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (ψ : Bits ι → ℂ) (f : Bits ι) :
    (Q713BCore.run (fun g : CG ι => g.mat noOrc)
      [.two b t uCV, .two a b uCX, .two b t uCVd, .two a b uCX, .two a t uCV] ψ) f =
      ψ (Function.update f t (f t + f a * f b)) := by
  simp only [Q713BCore.run_cons, Q713BCore.run_nil]
  set ψ1 := (Gate.two b t uCV : CG ι).mat noOrc *ᵥ ψ with h1
  set ψ2 := (Gate.two a b uCX : CG ι).mat noOrc *ᵥ ψ1 with h2
  set ψ3 := (Gate.two b t uCVd : CG ι).mat noOrc *ᵥ ψ2 with h3
  set ψ4 := (Gate.two a b uCX : CG ι).mat noOrc *ᵥ ψ3 with h4
  have e1 : ∀ g : Bits ι, ψ1 g = ∑ w, ctl Vm (g b) (g t) w * ψ (Function.update g t w) :=
    fun g => ctl2_apply b t hbt Vm Vm_unitary ψ g
  have e2 : ∀ g : Bits ι, ψ2 g = ψ1 (Function.update g b (g b + g a)) :=
    fun g => cnot_apply a b hab ψ1 g
  have e3 : ∀ g : Bits ι, ψ3 g = ∑ z, ctl Vmᴴ (g b) (g t) z * ψ2 (Function.update g t z) :=
    fun g => ctl2_apply b t hbt Vmᴴ _ ψ2 g
  have e4 : ∀ g : Bits ι, ψ4 g = ψ3 (Function.update g b (g b + g a)) :=
    fun g => cnot_apply a b hab ψ3 g
  have htb : t ≠ b := fun e => hbt e.symm
  have hta : t ≠ a := fun e => hat e.symm
  have key : ∀ y : ZMod 2, ψ4 (Function.update f t y) =
      ∑ z, ctl Vmᴴ (f a + f b) y z * ∑ w, ctl Vm (f b) z w * ψ (Function.update f t w) := by
    intro y
    rw [e4, e3]
    have hb1 : Function.update f t y b + Function.update f t y a = f a + f b := by
      rw [Function.update_of_ne hbt, Function.update_of_ne hat, add_comm]
    rw [hb1]
    set g := Function.update (Function.update f t y) b (f a + f b) with hg
    have gb : g b = f a + f b := by rw [hg, Function.update_self]
    have gt : g t = y := by rw [hg, Function.update_of_ne htb, Function.update_self]
    rw [gb, gt]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    rw [e2]
    have hg' : Function.update (Function.update g t z) b
        (Function.update g t z b + Function.update g t z a) = Function.update f t z := by
      rw [Function.update_of_ne hbt, Function.update_of_ne hat, gb]
      have ga : g a = f a := by
        rw [hg, Function.update_of_ne hab, Function.update_of_ne hat]
      have : f a + f b + f a = f b := by
        rw [add_comm (f a) (f b), add_assoc, CharTwo.add_self_eq_zero, add_zero]
      rw [ga, this]
      funext i
      by_cases hib : i = b
      · subst hib
        rw [Function.update_self, Function.update_of_ne hbt]
      · rw [Function.update_of_ne hib]
        by_cases hit : i = t
        · subst hit; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hit, Function.update_of_ne hit, hg,
            Function.update_of_ne hib, Function.update_of_ne hit]
    rw [hg', e1]
    have u1 : Function.update f t z b = f b := Function.update_of_ne hbt _ _
    have u2 : Function.update f t z t = z := Function.update_self _ _ _
    rw [u1, u2]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Function.update_idem]
  have e5 : ((Gate.two a t uCV : CG ι).mat noOrc *ᵥ ψ4) f =
      ∑ y, ctl Vm (f a) (f t) y * ψ4 (Function.update f t y) := ctl2_apply a t hat Vm Vm_unitary ψ4 f
  rw [e5]
  simp_rw [key]
  have hm : ∀ w, (ctl Vm (f a) * ctl Vmᴴ (f a + f b) * ctl Vm (f b)) (f t) w =
      ctl Xm (f a * f b) (f t) w := fun w => by rw [toff_mat]
  have expand : ∑ y, ctl Vm (f a) (f t) y *
        ∑ z, ctl Vmᴴ (f a + f b) y z * ∑ w, ctl Vm (f b) z w * ψ (Function.update f t w) =
      ∑ w, (ctl Vm (f a) * ctl Vmᴴ (f a + f b) * ctl Vm (f b)) (f t) w * ψ (Function.update f t w) := by
    simp only [mul_apply, sum_z2]
    ring
  rw [expand]
  simp_rw [hm]
  unfold ctl
  rcases z2_cases (f a * f b) with h0 | h0
  · rw [h0]
    simp only [z2_01, if_false, add_zero, Function.update_eq_self]
    rw [sum_z2]
    have hu : Function.update f t (f t) = f := Function.update_eq_self t f
    rcases z2_cases (f t) with h1 | h1 <;> rw [h1] at hu ⊢ <;>
      simp [Matrix.one_apply, hu]
  · rw [h0]
    simp only [if_true]
    rw [Xsum]

lemma run_gates (o : COp ι) (h : o.Valid) (ψ : Bits ι → ℂ) :
    Q713BCore.run (fun g : CG ι => g.mat noOrc) o.gates ψ = fun f => ψ (o.act f) := by
  funext f
  cases o with
  | x t =>
    show ((Gate.one t uX : CG ι).mat noOrc *ᵥ ψ) f = ψ (Function.update f t (f t + 1))
    show (onWires (fun _ : Fin 1 => t) (oneMat Xm) *ᵥ ψ) f = _
    rw [one_mulVec_apply, Xsum]
  | cnot c t =>
    have hct : c ≠ t := fun e => h (by simp [Ctl, target, e])
    exact cnot_apply c t hct ψ f
  | toff a b t =>
    have ha : a ≠ t := fun e => h (by simp [Ctl, target, e])
    have hb : b ≠ t := fun e => h (by simp [Ctl, target, e])
    by_cases hab : a = b
    · subst hab
      have : (COp.toff a a t).gates = [.two a t uCX] := by simp [gates]
      rw [this]
      show ((Gate.two a t uCX : CG ι).mat noOrc *ᵥ ψ) f = _
      rw [cnot_apply a t ha]
      have : f a * f a = f a := by
        rcases z2_cases (f a) with h | h <;> simp [h]
      show _ = ψ (Function.update f t (f t + f a * f a))
      rw [this]
    · have : (COp.toff a b t).gates =
          [.two b t uCV, .two a b uCX, .two b t uCVd, .two a b uCX, .two a t uCV] := by
        simp [gates, hab]
      rw [this, toff_five a b t hab ha hb]
      rfl

end COp

section exec

variable {ι : Type} [DecidableEq ι]

def exec (L : List (COp ι)) (b : Bits ι) : Bits ι := L.foldl (fun b o => o.act b) b

lemma exec_append (L L' : List (COp ι)) (b : Bits ι) : exec (L ++ L') b = exec L' (exec L b) := by
  simp [exec, List.foldl_append]

noncomputable def gatesOf (L : List (COp ι)) : List (CG ι) := L.flatMap COp.gates

variable [Fintype ι]

lemma run_gatesOf (L : List (COp ι)) (h : ∀ o ∈ L, o.Valid) (ψ : Bits ι → ℂ) :
    Q713BCore.run (fun g : CG ι => g.mat noOrc) (gatesOf L) ψ =
      fun f => ψ (L.foldr (fun o b => o.act b) f) := by
  induction L generalizing ψ with
  | nil => rfl
  | cons o L ih =>
    have : gatesOf (o :: L) = o.gates ++ gatesOf L := by simp [gatesOf]
    rw [this, Q713BCore.run_append, COp.run_gates o (h o (by simp)),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

omit [Fintype ι] in
lemma exec_sum (L : List (COp ι)) (h : ∀ o ∈ L, ∀ o' ∈ L, ¬ o'.Ctl o.target) (b : Bits ι) :
    exec L b = fun w => b w + (L.map fun o => if o.target = w then o.val b else 0).sum := by
  induction L generalizing b with
  | nil => funext w; simp [exec]
  | cons o L ih =>
    have e : exec (o :: L) b = exec L (o.act b) := rfl
    rw [e, ih (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))]
    have hv : ∀ o' ∈ L, o'.val (o.act b) = o'.val b := by
      intro o' ho'
      refine COp.val_congr _ _ _ (fun w hw => ?_)
      unfold COp.act
      rw [Function.update_of_ne]
      rintro rfl
      exact h o (by simp) o' (List.mem_cons_of_mem _ ho') hw
    funext w
    have hs : (L.map fun o' => if o'.target = w then o'.val (o.act b) else 0) =
        (L.map fun o' => if o'.target = w then o'.val b else 0) :=
      List.map_congr_left fun o' ho' => by rw [hv o' ho']
    rw [hs, List.map_cons, List.sum_cons, ← add_assoc]
    congr 1
    unfold COp.act
    by_cases hw : o.target = w
    · subst hw; rw [Function.update_self, if_pos rfl]
    · rw [Function.update_of_ne (Ne.symm hw), if_neg hw, add_zero]

end exec

/-! ### the inversion circuit -/

section inv

lemma sum_map_finRange {M : Type} [AddCommMonoid M] {n : ℕ} (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [Fin.sum_univ_def]

lemma sum_map_flatMap {α β M : Type} [AddCommMonoid M] (l : List α) (g : α → List β) (f : β → M) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

lemma length_flatMap_finRange_le {α : Type} {n : ℕ} (g : Fin n → List α) (c : ℕ)
    (h : ∀ i, (g i).length ≤ c) : ((List.finRange n).flatMap g).length ≤ n * c := by
  have : ∀ l : List (Fin n), (l.flatMap g).length ≤ l.length * c := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, add_comm]
      exact add_le_add ih (h a)
  simpa using this (List.finRange n)

abbrev SK (d : ℕ) : Type := (Fin d × Fin d) ⊕ Fin d ⊕ Fin d

abbrev Reg (d : ℕ) : Type := Bool × Fin (d * d + 1) × Fin d × Fin d

abbrev AW (K d : ℕ) : Type := Fin K ⊕ SK d ⊕ Reg d

set_option synthInstance.maxSize 1000 in
instance instDecAW (K d : ℕ) : DecidableEq (AW K d) :=
  inferInstanceAs (DecidableEq (Fin K ⊕ ((Fin d × Fin d) ⊕ Fin d ⊕ Fin d) ⊕
    (Bool × Fin (d * d + 1) × Fin d × Fin d)))

set_option synthInstance.maxSize 1000 in
instance instFinAW (K d : ℕ) : Fintype (AW K d) :=
  inferInstanceAs (Fintype (Fin K ⊕ ((Fin d × Fin d) ⊕ Fin d ⊕ Fin d) ⊕
    (Bool × Fin (d * d + 1) × Fin d × Fin d)))

variable {K d : ℕ}

abbrev Pw (t : Fin (d * d + 1)) (i j : Fin d) : AW K d := .inr (.inr (false, t, i, j))
abbrev Qw (t : Fin (d * d + 1)) (i j : Fin d) : AW K d := .inr (.inr (true, t, i, j))
abbrev Uw (i j : Fin d) : AW K d := .inr (.inl (.inl (i, j)))
abbrev uw (i : Fin d) : AW K d := .inr (.inl (.inr (.inl i)))
abbrev vw (i : Fin d) : AW K d := .inr (.inl (.inr (.inr i)))

def mulOps (X Y T : Fin d → Fin d → AW K d) : List (COp (AW K d)) :=
  (List.finRange d).flatMap fun i => (List.finRange d).flatMap fun j =>
    (List.finRange d).map fun k => .toff (X i k) (Y k j) (T i j)

def copyOps (X T : Fin d → Fin d → AW K d) : List (COp (AW K d)) :=
  (List.finRange d).flatMap fun i => (List.finRange d).map fun j => .cnot (X i j) (T i j)

def initOps : List (COp (AW K d)) :=
  (List.finRange d).map fun i => .x (Pw 0 i i)

def stepOps (e : ℕ) (t : Fin (d * d)) : List (COp (AW K d)) :=
  mulOps (Pw t.castSucc) (Pw t.castSucc) (Qw t.castSucc) ++
    (if (e / 2 ^ (d * d - (t.val + 1))) % 2 = 1 then mulOps (Qw t.castSucc) Uw (Pw t.succ)
      else copyOps (Qw t.castSucc) (Pw t.succ))

def mainOps (e : ℕ) : List (COp (AW K d)) := (List.finRange (d * d)).flatMap (stepOps e)

def outOps (out : SK d → Fin K) (π : Fin d → Fin d) : List (COp (AW K d)) :=
  ((List.finRange d).flatMap fun i => (List.finRange d).map fun j =>
      .cnot (Pw (Fin.last _) (π j) i) (.inl (out (.inl (i, j))))) ++
    ((List.finRange d).map fun i => .cnot (vw i) (.inl (out (.inr (.inl i))))) ++
    ((List.finRange d).map fun i => .cnot (uw i) (.inl (out (.inr (.inr i)))))

def invOps (out : SK d → Fin K) (π : Fin d → Fin d) (e : ℕ) : List (COp (AW K d)) :=
  initOps ++ mainOps e ++ outOps out π

variable (u v : Fin d → ZMod 2) (e : ℕ)

end inv

end QubitTracking.Dev.Q713D
end

section
/-! Reversible circuits for the extractor of Lemma 7.1: compute, act, uncompute. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713H

open QubitTracking.Dev.Q713D

section gen

variable {ι : Type} [DecidableEq ι]

lemma exec_off (L : List (COp ι)) (w : ι) (h : ∀ o ∈ L, o.target ≠ w) (b : Bits ι) :
    exec L b w = b w := by
  induction L generalizing b with
  | nil => rfl
  | cons o L ih =>
    show exec L (o.act b) w = b w
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    unfold COp.act
    rw [Function.update_of_ne (Ne.symm (h o (by simp)))]

lemma exec_cancel (L : List (COp ι)) (h : ∀ o ∈ L, o.Valid) (b : Bits ι) :
    exec L.reverse (exec L b) = b := by
  induction L generalizing b with
  | nil => rfl
  | cons o L ih =>
    have e : exec (o :: L) b = exec L (o.act b) := rfl
    rw [e, List.reverse_cons, exec_append, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    exact COp.act_act o (h o (by simp)) b

/-- Operations that neither read nor write the wires of `Tg` preserve agreement off `Tg`. -/
lemma exec_agree (L : List (COp ι)) (Tg : ι → Prop)
    (h : ∀ o ∈ L, ¬ Tg o.target ∧ ∀ w, o.Ctl w → ¬ Tg w) (b b' : Bits ι)
    (hb : ∀ w, ¬ Tg w → b w = b' w) : ∀ w, ¬ Tg w → exec L b w = exec L b' w := by
  induction L generalizing b b' with
  | nil => exact hb
  | cons o L ih =>
    refine ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (o.act b) (o.act b') (fun w hw => ?_)
    have ho := h o (by simp)
    have hv : o.val b = o.val b' := COp.val_congr _ _ _ (fun x hx => hb x (ho.2 x hx))
    unfold COp.act
    rw [Function.update_apply, Function.update_apply, hv, hb _ ho.1, hb w hw]

/-- The increment of a circuit whose targets are never read. -/
def delta (D : List (COp ι)) (b : Bits ι) : Bits ι :=
  fun w => (D.map fun o => if o.target = w then o.val b else 0).sum

lemma delta_reverse (D : List (COp ι)) (b : Bits ι) : delta D.reverse b = delta D b := by
  funext w
  unfold delta
  rw [List.map_reverse, List.sum_reverse]

lemma delta_off (D : List (COp ι)) (b : Bits ι) (w : ι) (h : ∀ o ∈ D, o.target ≠ w) :
    delta D b w = 0 := by
  unfold delta
  refine List.sum_eq_zero (fun x hx => ?_)
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
  rw [if_neg (h o ho)]

/-- Compute with `C`, act with `D`, uncompute. -/
lemma sandwich [Fintype ι] (C D : List (COp ι)) (hC : ∀ o ∈ C, o.Valid)
    (h1 : ∀ o ∈ D, ∀ o' ∈ C ++ D, ¬ o'.Ctl o.target)
    (h2 : ∀ o ∈ D, ∀ o' ∈ C, o'.target ≠ o.target) (b : Bits ι) :
    exec (C ++ D ++ C.reverse) b = b + delta D (exec C b) := by
  rw [exec_append, exec_append]
  set c := exec C b with hc
  have hD : exec D c = c + delta D c := by
    rw [exec_sum D (fun o ho o' ho' => h1 o ho o' (List.mem_append_right _ ho')) c]
    rfl
  set Tg : ι → Prop := fun w => ∃ o ∈ D, o.target = w with hTg
  have hrev : ∀ o ∈ C.reverse, ¬ Tg o.target ∧ ∀ w, o.Ctl w → ¬ Tg w := by
    intro o ho
    rw [List.mem_reverse] at ho
    constructor
    · rintro ⟨o', ho', he⟩
      exact h2 o' ho' o ho he.symm
    · rintro w hw ⟨o', ho', rfl⟩
      exact h1 o' ho' o (List.mem_append_left _ ho) hw
  have hag : ∀ w, ¬ Tg w → exec D c w = c w := fun w hw =>
    exec_off D w (fun o ho he => hw ⟨o, ho, he⟩) c
  funext w
  by_cases hw : Tg w
  · have e1 : exec C.reverse (exec D c) w = exec D c w := by
      refine exec_off _ _ (fun o ho he => ?_) _
      exact (hrev o ho).1 (he ▸ hw)
    have e2 : c w = b w := by
      obtain ⟨o', ho', he⟩ := hw
      rw [hc]
      exact exec_off _ _ (fun o ho => he ▸ h2 o' ho' o ho) _
    rw [e1, hD, Pi.add_apply, Pi.add_apply, e2]
  · rw [exec_agree C.reverse Tg hrev (exec D c) c hag w hw, hc, exec_cancel C hC, Pi.add_apply,
      delta_off D _ w (fun o ho he => hw ⟨o, ho, he⟩), add_zero]

lemma foldr_act (L : List (COp ι)) (f : Bits ι) :
    L.foldr (fun o b => o.act b) f = exec L.reverse f := by
  unfold exec
  rw [List.foldl_reverse]

section push

variable {κ : Type} [DecidableEq κ] {ρ : ι → κ}

end push

/-! ### the AND chain -/

def chain : (n : ℕ) → (Fin (n + 1) → ι) → (Fin n → ι) → List (COp ι)
  | 0, a, _ => [.x (a 0)]
  | n + 1, a, s => chain n (a ∘ Fin.castSucc) (s ∘ Fin.castSucc) ++
      [.toff (a (Fin.last n).castSucc) (s (Fin.last n)) (a (Fin.last (n + 1)))]

lemma chain_target (n : ℕ) (a : Fin (n + 1) → ι) (s : Fin n → ι) :
    ∀ o ∈ chain n a s, ∃ i, o.target = a i := by
  induction n with
  | zero =>
    intro o ho
    simp only [chain, List.mem_singleton] at ho
    subst ho
    exact ⟨0, rfl⟩
  | succ n ih =>
    intro o ho
    rcases List.mem_append.1 ho with ho | ho
    · obtain ⟨i, hi⟩ := ih _ _ o ho
      exact ⟨i.castSucc, hi⟩
    · simp only [List.mem_singleton] at ho
      subst ho
      exact ⟨_, rfl⟩

lemma chain_valid (n : ℕ) (a : Fin (n + 1) → ι) (s : Fin n → ι) (ha : Function.Injective a)
    (hs : ∀ i j, s i ≠ a j) : ∀ o ∈ chain n a s, o.Valid := by
  induction n with
  | zero =>
    intro o ho
    simp only [chain, List.mem_singleton] at ho
    subst ho
    simp [COp.Valid, COp.Ctl]
  | succ n ih =>
    intro o ho
    rcases List.mem_append.1 ho with ho | ho
    · exact ih _ _ (ha.comp (Fin.castSucc_injective _)) (fun i j => hs _ _) o ho
    · simp only [List.mem_singleton] at ho
      subst ho
      simp only [COp.Valid, COp.Ctl, COp.target, not_or]
      exact ⟨fun h => (Fin.castSucc_lt_last (Fin.last n)).ne (ha h).symm, fun h => hs _ _ h.symm⟩

lemma chain_length (n : ℕ) (a : Fin (n + 1) → ι) (s : Fin n → ι) :
    (chain n a s).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [chain, ih]

lemma chain_val (n : ℕ) (a : Fin (n + 1) → ι) (s : Fin n → ι) (ha : Function.Injective a)
    (hs : ∀ i j, s i ≠ a j) (b : Bits ι) (hb : ∀ i, b (a i) = 0) :
    exec (chain n a s) b (a (Fin.last n)) = ∏ i, b (s i) := by
  induction n with
  | zero =>
    show Function.update b (a 0) (b (a 0) + 1) (a (Fin.last 0)) = _
    rw [show Fin.last 0 = (0 : Fin 1) from rfl, Function.update_self, hb, zero_add,
      Fin.prod_univ_zero]
  | succ n ih =>
    have ha' : Function.Injective (a ∘ Fin.castSucc) := ha.comp (Fin.castSucc_injective _)
    set c := exec (chain n (a ∘ Fin.castSucc) (s ∘ Fin.castSucc)) b with hc
    have e : exec (chain (n + 1) a s) b =
        (COp.toff (a (Fin.last n).castSucc) (s (Fin.last n)) (a (Fin.last (n + 1)))).act c := by
      rw [chain, exec_append]
      rfl
    have off : ∀ w, (∀ i : Fin (n + 1), a i.castSucc ≠ w) → c w = b w := by
      intro w hw
      refine exec_off _ _ (fun o ho he => ?_) _
      obtain ⟨i, hi⟩ := chain_target _ _ _ o ho
      exact hw i (hi.symm.trans he)
    have h1 : c (a (Fin.last n).castSucc) = ∏ i : Fin n, b (s i.castSucc) :=
      ih _ _ ha' (fun i j => hs _ _) (fun i => hb _)
    have h2 : c (s (Fin.last n)) = b (s (Fin.last n)) := off _ (fun i h => hs _ _ h.symm)
    have h3 : c (a (Fin.last (n + 1))) = 0 := by
      rw [off _ (fun i h => (Fin.castSucc_lt_last i).ne (ha h)), hb]
    rw [e]
    show Function.update c (a (Fin.last (n + 1)))
      (c (a (Fin.last (n + 1))) + c (a (Fin.last n).castSucc) * c (s (Fin.last n)))
      (a (Fin.last (n + 1))) = _
    rw [Function.update_self, h3, zero_add, h1, h2, Fin.prod_univ_castSucc]

end gen

lemma prod_one_add {k : ℕ} (x : Fin k → ZMod 2) :
    (∏ i, (1 + x i)) = if ∀ i, x i = 0 then 1 else 0 := by
  split_ifs with h
  · exact Finset.prod_eq_one (fun i _ => by rw [h i, add_zero])
  · push Not at h
    obtain ⟨i, hi⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have : ∀ z : ZMod 2, z ≠ 0 → 1 + z = 0 := by decide
    exact this _ hi

end QubitTracking.Dev.Q713H
end

section
/-! The extractor of Lemma 7.1: wires, query-answering circuits, program, validity, cost. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713H

open QubitTracking.Dev.Q713D QubitTracking.Dev.F45

/-! ### the wires -/

abbrev dd (n : ℕ) : ℕ := n + n + n

abbrev KK (n : ℕ) : ℕ := Fintype.card (SK (dd n))

/-- Work qubits: shifted input, coordinates, AND chain, OR chain, one product bit. -/
abbrev Wk (n m : ℕ) : Type := Fin (dd n) ⊕ Fin (dd n) ⊕ Fin (n + 1) ⊕ Fin (m + 1) ⊕ Unit

/-- Ancillas: the inversion circuit's wires (with `sk`), the value register `𝐁`, the key register,
work. -/
abbrev Anc (n m : ℕ) : Type := AW (KK n) (dd n) ⊕ (Fin m ⊕ Fin n ⊕ Wk n m)

/-- Local wires of a query-answering circuit: query input, query output, ancillas. -/
abbrev Lw (n m r : ℕ) : Type := Fin (dd n) ⊕ Fin r ⊕ Anc n m

set_option synthInstance.maxSize 4000 in
instance instDecAnc (n m : ℕ) : DecidableEq (Anc n m) := inferInstance

set_option synthInstance.maxSize 4000 in
instance instFinAnc (n m : ℕ) : Fintype (Anc n m) := inferInstance

set_option synthInstance.maxSize 4000 in
instance instDecLw (n m r : ℕ) : DecidableEq (Lw n m r) := inferInstance

set_option synthInstance.maxSize 4000 in
instance instFinLw (n m r : ℕ) : Fintype (Lw n m r) := inferInstance

variable {n m r : ℕ}

abbrev zin (j : Fin (dd n)) : Lw n m r := .inl j
abbrev yw (j : Fin r) : Lw n m r := .inr (.inl j)
abbrev anw (a : Anc n m) : Lw n m r := .inr (.inr a)

abbrev aInv (w : AW (KK n) (dd n)) : Anc n m := .inl w
abbrev aB (i : Fin m) : Anc n m := .inr (.inl i)
abbrev aK (i : Fin n) : Anc n m := .inr (.inr (.inl i))
abbrev aWk (w : Wk n m) : Anc n m := .inr (.inr (.inr w))

abbrev wzv (j : Fin (dd n)) : Lw n m r := anw (aWk (.inl j))
abbrev wwr (j : Fin (dd n)) : Lw n m r := anw (aWk (.inr (.inl j)))
abbrev wac (j : Fin (n + 1)) : Lw n m r := anw (aWk (.inr (.inr (.inl j))))
abbrev wor (j : Fin (m + 1)) : Lw n m r := anw (aWk (.inr (.inr (.inr (.inl j)))))
abbrev we : Lw n m r := anw (aWk (.inr (.inr (.inr (.inr ())))))

abbrev wBq (i : Fin m) : Lw n m r := anw (aB i)
abbrev wKq (i : Fin n) : Lw n m r := anw (aK i)

noncomputable def kk : SK (dd n) → Fin (KK n) := Fintype.equivFin _

/-- The entry `(i, j)` of `U⁻¹`, in the output block of the inversion circuit. -/
noncomputable abbrev wUinv (i j : Fin (dd n)) : Lw n m r := anw (aInv (.inl (kk (.inl (j, i)))))
abbrev wUsk (i j : Fin (dd n)) : Lw n m r := anw (aInv (.inr (.inl (.inl (i, j)))))
abbrev wu (i : Fin (dd n)) : Lw n m r := anw (aInv (.inr (.inl (.inr (.inl i)))))
abbrev wv (i : Fin (dd n)) : Lw n m r := anw (aInv (.inr (.inl (.inr (.inr i)))))

abbrev j1 (k : Fin n) : Fin (dd n) := i1 n n n rfl k
abbrev j2 (k : Fin n) : Fin (dd n) := i2 n n n rfl k
abbrev j3 (k : Fin n) : Fin (dd n) := i3 n n n rfl k

/-! ### the circuits -/

section circ

variable (sh : Fin (dd n) → Lw n m r) (M : Fin (dd n) → Fin (dd n) → Lw n m r)
  (idx : Fin n → Fin (dd n))

def L1 : List (COp (Lw n m r)) :=
  (List.finRange (dd n)).map (fun j => .cnot (zin j) (wzv j)) ++
    (List.finRange (dd n)).map (fun j => .cnot (sh j) (wzv j))

def L2 : List (COp (Lw n m r)) :=
  (List.finRange (dd n)).flatMap fun i => (List.finRange (dd n)).map fun j =>
    .toff (M i j) (wzv j) (wwr i)

def L3 : List (COp (Lw n m r)) := (List.finRange n).map fun k => .x (wwr (idx k))

/-- Compute `w = M (z + sh)` and the bit "`w` vanishes on `idx`" (in the last wire of the chain). -/
def cmpOps : List (COp (Lw n m r)) :=
  L1 sh ++ L2 M ++ L3 idx ++ chain n wac (fun k => wwr (idx k))

abbrev wc : Lw n m r := wac (Fin.last n)

abbrev wnz : Lw n m r := wor (Fin.last m)

def L5 : List (COp (Lw n m r)) := (List.finRange m).map fun k => .x (wBq k)

/-- Compute the bit `[B ≠ 0]`. -/
def orOps : List (COp (Lw n m r)) := L5 ++ chain m wor wBq ++ [.x wnz]

def sand (C D : List (COp (Lw n m r))) : List (COp (Lw n m r)) := C ++ D ++ C.reverse

end circ

noncomputable def cT : List (COp (Lw n m r)) := cmpOps wv wUinv j3

noncomputable def cS : List (COp (Lw n m r)) := cmpOps wu (fun i j => wUsk j i) j1

noncomputable def xkC : List (COp (Lw n m (m + 1))) := cT ++ orOps ++ [.toff wc wnz we]

noncomputable def xkD : List (COp (Lw n m (m + 1))) :=
  (List.finRange n).map fun i => .toff we (wwr (j2 i)) (wKq i)

noncomputable def oD : List (COp (Lw n m (m + 1))) :=
  (List.finRange m).map (fun j => .toff wc (wBq j) (yw j.castSucc)) ++
    [.x (yw (Fin.last m)), .cnot wc (yw (Fin.last m))]

noncomputable def memD : List (COp (Lw n m 1)) := [.cnot wc (yw 0)]

noncomputable def hadB {r : ℕ} : List (CG (Lw n m r)) :=
  (List.finRange m).map fun j => .one (wBq j) uH

noncomputable def mx : List (CG (Lw n m (m + 1))) :=
  hadB ++ gatesOf (sand xkC xkD) ++ hadB

noncomputable def stage0C : List (CG (Lw n m (m + 1))) := mx ++ gatesOf (sand cT oD) ++ mx

noncomputable def lcirc : (o : GOrc) → List (CG (Lw n m (gOutLen m m o)))
  | .memT => gatesOf (sand cT memD)
  | .memS => gatesOf (sand cS memD)
  | .stage0 => stage0C
  | .stage1 => []

/-! ### the extractor -/

abbrev kA (n m : ℕ) : ℕ := Fintype.card (Anc n m)

noncomputable def en (n m : ℕ) : Anc n m ≃ Fin (kA n m) := Fintype.equivFin _

noncomputable def expo (d : ℕ) : ℕ := Nat.card (GL (Fin d) (ZMod 2)) - 1

noncomputable def preOps (n m : ℕ) : List (COp (Anc n m)) :=
  (invOps (K := KK n) (d := dd n) kk id (expo (dd n))).map (COp.map aInv)

noncomputable def pre (n m : ℕ) : List (ExtStep (kA n m)) :=
  (gatesOf (preOps n m)).map fun g => .gate (g.map (en n m))

noncomputable def hsteps (n m : ℕ) : List (ExtStep (kA n m)) :=
  (List.finRange m).map fun j => .gate (.one (en n m (aB j)) uH)

noncomputable def implH (n m : ℕ) (o : GOrc) :
    List (Gate (Fin (gInLen (n + n + n) o) ⊕ Fin (gOutLen m m o) ⊕ Fin (kA n m)) Empty Empty.elim
      Empty.elim) :=
  (lcirc (n := n) (m := m) o).map (Gate.map (Sum.map id (Sum.map id (en n m))))

@[reducible] noncomputable def extH (n m : ℕ) : BBExt n n m m n where
  k := kA n m
  skW := fun j => en n m (aInv (.inr (.inl j)))
  out := fun i => en n m (aK i)
  impl := implH n m
  prog := pre n m ++ hsteps n m ++ [.call 0 false none]

/-! ### validity of the circuits -/

section

variable (sh : Fin (dd n) → Lw n m r) (M : Fin (dd n) → Fin (dd n) → Lw n m r)
  (idx : Fin n → Fin (dd n))

end

/-! ### cost -/

end QubitTracking.Dev.Q713H
end

section
/-! The semantics of the extractor of Lemma 7.1: its run, reduced to the registers `𝐀 W`, `𝐁`, `𝐊`. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713H

open QubitTracking.Dev.Q713D QubitTracking.Dev.F45

/-! ### the circuit values -/

section vals

variable {n m r : ℕ}

lemma delta_append {ι : Type} [DecidableEq ι] (L L' : List (COp ι)) (b : Bits ι) (w : ι) :
    delta (L ++ L') b w = delta L b w + delta L' b w := by
  simp [delta]

lemma delta_finRange {ι : Type} [DecidableEq ι] {k : ℕ} (h : Fin k → COp ι) (b : Bits ι) (w : ι) :
    delta ((List.finRange k).map h) b w = ∑ j, if (h j).target = w then (h j).val b else 0 := by
  unfold delta
  rw [List.map_map, sum_map_finRange]
  rfl

lemma delta_flat {ι : Type} [DecidableEq ι] {k : ℕ} (h : Fin k → List (COp ι)) (b : Bits ι) (w : ι) :
    delta ((List.finRange k).flatMap h) b w = ∑ j, delta (h j) b w := by
  unfold delta
  rw [sum_map_flatMap, sum_map_finRange]

lemma exec_delta {ι : Type} [Fintype ι] [DecidableEq ι] (L : List (COp ι))
    (h : ∀ o ∈ L, ∀ o' ∈ L, ¬ o'.Ctl o.target) (b : Bits ι) : exec L b = b + delta L b := by
  rw [exec_sum L h b]
  rfl

variable (sh : Fin (dd n) → Lw n m r) (M : Fin (dd n) → Fin (dd n) → Lw n m r)
  (idx : Fin n → Fin (dd n))

end vals

/-! ### the classical data -/

section data

variable {n m : ℕ}

variable (ω : GSample n n m m)

lemma bits_sub {ι : Type} (a b : Bits ι) : a - b = a + b := by
  funext i
  exact CharTwo.sub_eq_add _ _

end data

/-! ### the global wires -/

section glob

variable {n m r : ℕ} (A : MSAdv n n m m)

/-! operators on the reduced registers -/

/-! actions of the global circuits -/

/-! classical circuits -/

/-! the values read by the circuits -/

section read

variable (ω : GSample n n m m) (inp : Fin (dd n) → A.W) (out : Fin r → A.W)

end read

/-! the three kinds of queries -/

end glob

end QubitTracking.Dev.Q713H
end

section
/-! The off-coset leaf of Lemma 7.1: the adversary's first stages as an oracle algorithm whose only
oracle is the hidden subspace. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713L

open QubitTracking.Dev.Q713D QubitTracking.Dev.Q713H QubitTracking.Dev.F45

variable {n m : ℕ}

/-- Work wires: scratch for the anchor, coordinates, AND chain, oracle answer. -/
abbrev Aux (n m : ℕ) : Type :=
  Fin (n + n + n) ⊕ Fin (n + n + n) ⊕ Fin (n + 1) ⊕ Fin (m + 1)

variable (A : MSAdv n n m m)

/-- Wires: the oracle input register, the adversary's wires, work wires. -/
abbrev Wr : Type := Fin (n + n) ⊕ A.W ⊕ Aux n m

instance instDecAux (n m : ℕ) : DecidableEq (Aux n m) := inferInstance

instance instFinAux (n m : ℕ) : Fintype (Aux n m) := inferInstance

set_option synthInstance.maxSize 512 in
instance instDecWr : DecidableEq (Wr (n := n) (m := m) A) := by
  letI := A.wDecEq
  unfold Wr
  infer_instance

set_option synthInstance.maxSize 512 in
instance instFinWr : Fintype (Wr (n := n) (m := m) A) := by
  letI := A.wFintype
  unfold Wr
  infer_instance

variable {A}

abbrev rin (k : Fin (n + n)) : Wr A := .inl k
abbrev rW (w : A.W) : Wr A := .inr (.inl w)
abbrev rt (i : Fin (n + n + n)) : Wr A := .inr (.inr (.inl i))
abbrev rc (i : Fin (n + n + n)) : Wr A := .inr (.inr (.inr (.inl i)))
abbrev ra (i : Fin (n + 1)) : Wr A := .inr (.inr (.inr (.inr (.inl i))))
abbrev rans (i : Fin (m + 1)) : Wr A := .inr (.inr (.inr (.inr (.inr i))))

variable (A)

abbrev QG : Type := Gate (Wr A) Unit (fun _ => n + n) (fun _ => m + 1)

variable {A}

/-- A gate without oracle queries, seen as a gate of the oracle algorithm. -/
def up {ι : Type} {a b : ℕ} : CG ι → Gate ι Unit (fun _ => a) (fun _ => b)
  | .one c U => .one c U
  | .two c d U => .two c d U
  | .query k _ _ => k.elim

lemma up_mat {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ℕ}
    (orc : OracleAssign Unit (fun _ => a) (fun _ => b)) (g : CG ι) :
    (up g : Gate ι Unit (fun _ => a) (fun _ => b)).mat orc = g.mat noOrc := by
  cases g with
  | one => rfl
  | two => rfl
  | query k _ _ => exact k.elim

lemma circ_up {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ℕ}
    (orc : OracleAssign Unit (fun _ => a) (fun _ => b)) (L : List (CG ι)) :
    circMat orc (L.map up) = circMat noOrc L := by
  induction L with
  | nil => rfl
  | cons g L ih => rw [List.map_cons, circMat_cons, circMat_cons, ih, up_mat]

noncomputable def cl {a b : ℕ} (L : List (COp (Wr A))) :
    List (Gate (Wr A) Unit (fun _ => a) (fun _ => b)) :=
  (gatesOf L).map up

lemma circ_cl {a b : ℕ} (orc : OracleAssign Unit (fun _ => a) (fun _ => b))
    (L : List (COp (Wr A))) (h : ∀ o ∈ L, o.Valid) (ψ : Bits (Wr A) → ℂ) :
    circMat orc (cl L) *ᵥ ψ = fun f => ψ (exec L.reverse f) := by
  unfold cl
  rw [circ_up, circMat_mulVec, run_gatesOf L h]
  funext f
  rw [foldr_act]

/-! ### parameters -/

/-- The data fixed outside the oracle: the change of basis, the shift `u`, the coset label `y`,
the stage value `b₀`. -/
structure Par (n m : ℕ) where
  U : GL (Fin (n + n + n)) (ZMod 2)
  u : Bits (Fin (n + n + n))
  y : Bits (Fin (n + n))
  b : Bits (Fin m)

variable (P : Par n m)

/-- The last `2n` coordinates. -/
def hi (k : Fin (n + n)) : Fin (n + n + n) := ⟨n + (k : ℕ), by omega⟩

/-- The last `2n` coordinates of `U⁻¹ z`. -/
def low (z : Bits (Fin (n + n + n))) : Bits (Fin (n + n)) := fun k => (Ui P.U *ᵥ z) (hi k)

/-- The embedding of the coset label into the vessel space. -/
def wvec : Bits (Fin (n + n + n)) :=
  Um P.U *ᵥ fun i => if h : n ≤ (i : ℕ) then P.y ⟨(i : ℕ) - n, by omega⟩ else 0

variable (T : Submodule (ZMod 2) (Bits (Fin (n + n))))

open Classical in
/-- The oracles of the game, with `T + v` described by the hidden subspace `T`. -/
noncomputable def orcT : OracleAssign GOrc (gInLen (n + n + n)) (gOutLen m m) :=
  fun o => match o with
    | .memT => fun (z : Bits (Fin (n + n + n))) => fun _ => if low P z - P.y ∈ T then 1 else 0
    | .memS => fun (z : Bits (Fin (n + n + n))) => fun _ =>
        if z - P.u ∈ perp (anchorS n P.U) then 1 else 0
    | .stage0 => fun z => encOpt (if low P z - P.y ∈ T then some P.b else none)
    | .stage1 => fun _ _ => 0

open Classical in
/-- The oracle of the algorithm. -/
noncomputable def theO : OracleAssign Unit (fun _ => n + n) (fun _ => m + 1) :=
  fun _ q => encOpt (if q ∈ T then some P.b else none)

/-! ### product states -/

def clean (f : Bits (Wr A)) : Prop :=
  (∀ k, f (rin k) = 0) ∧ ∀ x : Aux n m, f (.inr (.inr x)) = 0

open Classical in
noncomputable def G (χ : Bits A.W → ℂ) : Bits (Wr A) → ℂ :=
  fun f => χ (f ∘ rW) * (if clean f then 1 else 0)

lemma rW_inj : Function.Injective (rW : A.W → Wr A) := fun _ _ h => by simpa using h

lemma G_lift (M : Matrix (Bits A.W) (Bits A.W) ℂ) (χ : Bits A.W → ℂ) :
    lift (rW : A.W → Wr A) M *ᵥ G χ = G (M *ᵥ χ) := by
  classical
  funext f
  rw [lift_mulVec rW_inj]
  unfold G
  simp only [mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : ext' rW y f ∘ (rW : A.W → Wr A) = y := ext'_comp rW_inj y f
  have h2 : clean (ext' rW y f) ↔ clean f := by
    unfold clean
    have e1 : ∀ k, ext' (rW : A.W → Wr A) y f (rin k) = f (rin k) := fun k =>
      ext'_off _ _ _ _ (fun _ h => by cases h)
    have e2 : ∀ x : Aux n m, ext' (rW : A.W → Wr A) y f (.inr (.inr x)) = f (.inr (.inr x)) :=
      fun x => ext'_off _ _ _ _ (fun _ h => by cases h)
    simp only [e1, e2]
  rw [h1]
  simp only [h2, mul_assoc]

/-! ### the gadgets -/

/-- If a circuit adds `Δ` to the basis labels, where `Δ` lives on the query output wires and equals
the oracle value on clean states, then it implements the query. -/
lemma query_of_shift {r : ℕ} (inp : Fin (n + n + n) → A.W) (out : Fin r → A.W)
    (h : Function.Injective (Sum.elim inp out)) (o : Bits (Fin (n + n + n)) → Bits (Fin r))
    (π : Bits (Wr A) → Bits (Wr A))
    (hoff : ∀ f w, (∀ j, rW (out j) ≠ w) → π f w = f w)
    (hon : ∀ f, clean f → ∀ j, π f (rW (out j)) = f (rW (out j)) + o (f ∘ rW ∘ inp) j)
    (χ : Bits A.W → ℂ) :
    (fun f => G χ (π f)) = G (queryMat o inp out *ᵥ χ) := by
  classical
  funext f
  have hout : Function.Injective out := h.comp (g := Sum.elim inp out) (f := Sum.inr)
    Sum.inr_injective
  have hc : clean (π f) ↔ clean f := by
    unfold clean
    have e1 : ∀ k, π f (rin k) = f (rin k) := fun k => hoff _ _ (fun _ h => by cases h)
    have e2 : ∀ x : Aux n m, π f (.inr (.inr x)) = f (.inr (.inr x)) :=
      fun x => hoff _ _ (fun _ h => by cases h)
    simp only [e1, e2]
  rw [Q713BCore.queryMat_mulVec _ _ _ h]
  unfold G
  simp only [hc]
  split_ifs with hf
  swap
  · rw [mul_zero, mul_zero]
  congr 2
  funext w
  show π f (rW w) = Q713BCore.tau o inp out (f ∘ rW) w
  by_cases hw : ∃ j, out j = w
  · obtain ⟨j, rfl⟩ := hw
    rw [Q713BCore.tau_out o inp out hout, hon f hf]
    rfl
  · have hw' : ∀ j, out j ≠ w := fun j hj => hw ⟨j, hj⟩
    rw [Q713BCore.tau_off o inp out _ w hw']
    exact hoff _ _ (fun j hj => hw' j (rW_inj hj))

/-! #### the `S^⊥ + u` oracle -/

variable (inp : Fin (n + n + n) → A.W)

noncomputable def sC : List (COp (Wr A)) :=
  ((List.finRange (n + n + n)).flatMap fun i => (List.finRange (n + n + n)).flatMap fun j =>
      if Um P.U j i = 1 then [.cnot (rW (inp j)) (rc i)] else []) ++
    ((List.finRange (n + n + n)).flatMap fun i =>
      if ((Um P.U)ᵀ *ᵥ P.u) i = 1 then [.x (rc i)] else []) ++
    ((List.finRange n).map fun k => .x (rc (i1 n n n rfl k)))

noncomputable def sChain : List (COp (Wr A)) :=
  chain n ra (fun k => rc (i1 n n n rfl k))

noncomputable def sD (out : Fin 1 → A.W) : List (COp (Wr A)) :=
  [.cnot (ra (Fin.last n)) (rW (out 0))]

noncomputable def sFull (out : Fin 1 → A.W) : List (COp (Wr A)) :=
  (sC P inp ++ sChain) ++ sD out ++ (sC P inp ++ sChain).reverse

lemma ra_inj : Function.Injective (ra : Fin (n + 1) → Wr A) := fun _ _ h => by simpa using h

lemma delta_ite {ι : Type} [DecidableEq ι] (c : Prop) [Decidable c] (o : COp ι) (b : Bits ι) (w : ι) :
    delta (if c then [o] else []) b w =
      if c then (if o.target = w then o.val b else 0) else 0 := by
  split_ifs <;> simp [delta, *]

lemma sC_mem (o : COp (Wr A)) (ho : o ∈ sC P inp) :
    (∃ i, o.target = rc i) ∧ ∀ w, o.Ctl w → ∃ j, w = rW (inp j) := by
  simp only [sC, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange,
    true_and] at ho
  rcases ho with (⟨i, j, ho⟩ | ⟨i, ho⟩) | ⟨k, rfl⟩
  · split_ifs at ho
    · rw [List.mem_singleton] at ho
      subst ho
      exact ⟨⟨i, rfl⟩, fun w hw => ⟨j, hw⟩⟩
    · exact absurd ho List.not_mem_nil
  · split_ifs at ho
    · rw [List.mem_singleton] at ho
      subst ho
      exact ⟨⟨i, rfl⟩, fun w hw => hw.elim⟩
    · exact absurd ho List.not_mem_nil
  · exact ⟨⟨_, rfl⟩, fun w hw => hw.elim⟩

lemma sC_valid : ∀ o ∈ sC P inp ++ sChain, o.Valid := by
  intro o ho
  rcases List.mem_append.1 ho with ho | ho
  · obtain ⟨⟨i, hi⟩, hc⟩ := sC_mem P inp o ho
    intro h
    obtain ⟨j, hj⟩ := hc _ h
    rw [hi] at hj
    cases hj
  · exact chain_valid n _ _ ra_inj (fun _ _ => by simp) o ho

lemma chain_ctl {ι : Type} (k : ℕ) (a : Fin (k + 1) → ι) (s : Fin k → ι) (w : ι)
    (ha : ∀ i, a i ≠ w) (hs : ∀ i, s i ≠ w) : ∀ o ∈ chain k a s, ¬ o.Ctl w := by
  induction k with
  | zero =>
    intro o ho
    simp only [chain, List.mem_singleton] at ho
    subst ho
    simp [COp.Ctl]
  | succ k ih =>
    intro o ho
    rcases List.mem_append.1 ho with ho | ho
    · exact ih _ _ (fun i => ha _) (fun i => hs _) o ho
    · simp only [List.mem_singleton] at ho
      subst ho
      rintro (h | h)
      · exact ha _ h.symm
      · exact hs _ h.symm

lemma s_free (o : COp (Wr A)) (ho : o ∈ sC P inp ++ sChain) (w : A.W)
    (hw : ∀ j, inp j ≠ w) : o.target ≠ rW w ∧ ¬ o.Ctl (rW w) := by
  rcases List.mem_append.1 ho with ho | ho
  · obtain ⟨⟨i, hi⟩, hc⟩ := sC_mem P inp o ho
    refine ⟨by rw [hi]; simp, fun h => ?_⟩
    obtain ⟨j, hj⟩ := hc _ h
    exact hw j (rW_inj hj).symm
  · refine ⟨?_, chain_ctl n _ _ _ (fun _ => by simp) (fun _ => by simp) o ho⟩
    obtain ⟨i, hi⟩ := chain_target _ _ _ o ho
    rw [hi]
    simp

lemma sFull_valid (out : Fin 1 → A.W) : ∀ o ∈ sFull P inp out, o.Valid := by
  intro o ho
  simp only [sFull, List.mem_append, List.mem_reverse] at ho
  rcases ho with (h | h) | h
  · exact sC_valid P inp o (List.mem_append.2 h)
  · simp only [sD, List.mem_singleton] at h
    subst h
    simp [COp.Valid, COp.Ctl, COp.target]
  · exact sC_valid P inp o (List.mem_append.2 h)

lemma sFull_exec (out : Fin 1 → A.W) (h : Function.Injective (Sum.elim inp out))
    (f : Bits (Wr A)) :
    exec (sFull P inp out).reverse f = f + delta (sD out) (exec (sC P inp ++ sChain) f) := by
  have hne : ∀ j, inp j ≠ out 0 := fun j e => by
    have := @h (Sum.inl j) (Sum.inr 0) e
    simp at this
  have e : (sFull P inp out).reverse = sFull P inp out := by
    simp only [sFull, sD, List.reverse_append, List.reverse_reverse, List.reverse_singleton,
      List.append_assoc]
  rw [e]
  unfold sFull
  refine sandwich _ _ (sC_valid P inp) (fun o ho o' ho' => ?_) (fun o ho o' ho' => ?_) f
  all_goals
    simp only [sD, List.mem_singleton] at ho
    subst ho
  · rcases List.mem_append.1 ho' with h' | h'
    · exact (s_free P inp o' h' (out 0) hne).2
    · simp only [sD, List.mem_singleton] at h'
      subst h'
      simp [COp.Ctl, COp.target]
  · exact (s_free P inp o' ho' (out 0) hne).1

lemma sval (f : Bits (Wr A)) (hf : clean f) :
    exec (sC P inp ++ sChain) f (ra (Fin.last n)) =
      open Classical in
        if (f ∘ rW ∘ inp) - P.u ∈ perp (anchorS n P.U) then 1 else 0 := by
  classical
  rw [exec_append]
  set z := f ∘ rW ∘ inp with hz
  set e := exec (sC P inp) f with he
  have hctl : ∀ o ∈ sC P inp, ∀ o' ∈ sC P inp, ¬ o'.Ctl o.target := by
    intro o ho o' ho' hc
    obtain ⟨⟨i, hi⟩, _⟩ := sC_mem P inp o ho
    obtain ⟨j, hj⟩ := (sC_mem P inp o' ho').2 _ hc
    rw [hi] at hj
    cases hj
  have ed : e = f + delta (sC P inp) f := exec_delta _ hctl f
  have ea : ∀ i, e (ra i) = 0 := by
    intro i
    rw [ed, Pi.add_apply, delta_off, add_zero]
    · exact hf.2 (.inr (.inr (.inl i)))
    · intro o ho
      obtain ⟨⟨j, hj⟩, _⟩ := sC_mem P inp o ho
      rw [hj]
      simp
  have ec : ∀ i : Fin (n + n + n), e (rc i) =
      ((Um P.U)ᵀ *ᵥ (z - P.u)) i + (if ∃ k : Fin n, i1 n n n rfl k = i then 1 else 0) := by
    intro i
    rw [ed, Pi.add_apply, show f (rc i) = 0 from hf.2 (.inr (.inl i)), zero_add]
    unfold sC
    rw [delta_append, delta_append, delta_flat, delta_flat, delta_finRange]
    have h1 : (∑ i', delta ((List.finRange (n + n + n)).flatMap fun j =>
        if Um P.U j i' = 1 then [COp.cnot (rW (inp j)) (rc i')] else []) f (rc i)) =
        ∑ j, Um P.U j i * z j := by
      rw [Finset.sum_eq_single i]
      · rw [delta_flat]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [delta_ite]
        simp only [COp.target, if_true, COp.val]
        have : ∀ a : ZMod 2, (if a = 1 then z j else 0) = a * z j := by
          intro a
          rcases zmod2_cases a with h | h <;> simp [h]
        exact this _
      · intro i' _ hi'
        rw [delta_flat]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [delta_ite]
        simp [COp.target, hi']
      · simp
    have h2 : (∑ i', delta (if ((Um P.U)ᵀ *ᵥ P.u) i' = 1 then [COp.x (rc i')] else []) f
        (rc i : Wr A)) = ((Um P.U)ᵀ *ᵥ P.u) i := by
      rw [Finset.sum_eq_single i]
      · rw [delta_ite]
        simp only [COp.target, if_true, COp.val]
        have : ∀ a : ZMod 2, (if a = 1 then (1 : ZMod 2) else 0) = a := by
          intro a
          rcases zmod2_cases a with h | h <;> simp [h]
        exact this _
      · intro i' _ hi'
        rw [delta_ite]
        simp [COp.target, hi']
      · simp
    have h3 : (∑ k : Fin n, if (COp.x (rc (i1 n n n rfl k)) : COp (Wr A)).target = rc i then
        (COp.x (rc (i1 n n n rfl k)) : COp (Wr A)).val f else 0) =
        if ∃ k : Fin n, i1 n n n rfl k = i then 1 else 0 := by
      simp only [COp.target, COp.val, rc, Sum.inr.injEq, Sum.inl.injEq]
      split_ifs with hk
      · obtain ⟨k, hk⟩ := hk
        rw [Finset.sum_eq_single k]
        · rw [if_pos hk]
        · intro k' _ hk'
          rw [if_neg]
          intro h
          apply hk'
          have := congrArg Fin.val (h.trans hk.symm)
          exact Fin.ext this
        · simp
      · exact Finset.sum_eq_zero fun k _ => if_neg fun h => hk ⟨k, h⟩
    rw [h1, h2, h3, bits_sub, Matrix.mulVec_add, Pi.add_apply]
    congr 2
  show exec (chain n ra (fun k => rc (i1 n n n rfl k))) e (ra (Fin.last n)) = _
  rw [chain_val n ra _ ra_inj (fun _ _ => by simp) e ea]
  have : ∀ k : Fin n, e (rc (i1 n n n rfl k)) =
      1 + ((Um P.U)ᵀ *ᵥ (z - P.u)) (i1 n n n rfl k) := by
    intro k
    rw [ec, if_pos ⟨k, rfl⟩, add_comm]
  simp only [this]
  rw [prod_one_add]
  refine if_congr ?_ rfl rfl
  unfold anchorS
  rw [mem_perp_colSpan_iff]
  constructor
  · intro h j hj
    exact h ⟨j, hj⟩
  · intro h k
    exact h _ k.2

lemma circ_memS (orc) (out : Fin 1 → A.W) (h : Function.Injective (Sum.elim inp out))
    (χ : Bits A.W → ℂ) :
    circMat orc (cl (a := n + n) (b := m + 1) (sFull P inp out)) *ᵥ G χ =
      G (queryMat (orcT P T .memS) inp out *ᵥ χ) := by
  rw [circ_cl _ _ (sFull_valid P inp out)]
  refine query_of_shift inp out h _ _ (fun f w hw => ?_) (fun f hf j => ?_) χ
  · rw [sFull_exec P inp out h, Pi.add_apply, delta_off, add_zero]
    intro o ho
    simp only [sD, List.mem_singleton] at ho
    subst ho
    exact hw 0
  · rw [sFull_exec P inp out h, Pi.add_apply, Fin.fin_one_eq_zero j]
    congr 1
    have : delta (sD out) (exec (sC P inp ++ sChain) f) (rW (out 0)) =
        exec (sC P inp ++ sChain) f (ra (Fin.last n)) := by
      simp [delta, sD, COp.target, COp.val]
    rw [this, sval P inp f hf]
    rfl

/-! #### the hidden-subspace oracles -/

noncomputable def qC : List (COp (Wr A)) :=
  ((List.finRange (n + n)).flatMap fun k => (List.finRange (n + n + n)).flatMap fun j =>
      if Ui P.U (hi k) j = 1 then [.cnot (rW (inp j)) (rin k)] else []) ++
    ((List.finRange (n + n)).flatMap fun k => if P.y k = 1 then [.x (rin k)] else [])

/-- The query gate: input register, answer register. -/
def qg : QG (n := n) (m := m) A := .query () rin rans

noncomputable def qFull (D : List (COp (Wr A))) : List (QG (n := n) (m := m) A) :=
  cl (qC P inp) ++ [qg] ++ cl D ++ [qg] ++ cl (qC P inp).reverse

lemma qC_mem (o : COp (Wr A)) (ho : o ∈ qC P inp) :
    (∃ k, o.target = rin k) ∧ ∀ w, o.Ctl w → ∃ j, w = rW (inp j) := by
  simp only [qC, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at ho
  rcases ho with ⟨k, j, ho⟩ | ⟨k, ho⟩
  · split_ifs at ho
    · rw [List.mem_singleton] at ho
      subst ho
      exact ⟨⟨k, rfl⟩, fun w hw => ⟨j, hw⟩⟩
    · exact absurd ho List.not_mem_nil
  · split_ifs at ho
    · rw [List.mem_singleton] at ho
      subst ho
      exact ⟨⟨k, rfl⟩, fun w hw => hw.elim⟩
    · exact absurd ho List.not_mem_nil

lemma qC_valid : ∀ o ∈ qC P inp, o.Valid := by
  intro o ho h
  obtain ⟨⟨k, hk⟩, hc⟩ := qC_mem P inp o ho
  obtain ⟨j, hj⟩ := hc _ h
  rw [hk] at hj
  cases hj

lemma qg_wf : (qg : QG (n := n) (m := m) A).WellFormed := by
  show Function.Injective (Sum.elim (rin : Fin (n + n) → Wr A) rans)
  rintro (a | a) (b | b) e <;> simp at e ⊢ <;> exact e

lemma qg_mulVec (ψ : Bits (Wr A) → ℂ) :
    (qg : QG (n := n) (m := m) A).mat (theO P T) *ᵥ ψ =
      fun f => ψ (Q713BCore.tau (theO P T ()) rin rans f) :=
  Q713BCore.queryMat_mulVec _ _ _ qg_wf ψ

/-- The basis permutation realized by the compute–query–copy–query–uncompute circuit. -/
noncomputable def qperm (D : List (COp (Wr A))) (f : Bits (Wr A)) : Bits (Wr A) :=
  exec (qC P inp).reverse (Q713BCore.tau (theO P T ()) rin rans
    (exec D.reverse (Q713BCore.tau (theO P T ()) rin rans (exec (qC P inp) f))))

lemma circ_q (D : List (COp (Wr A))) (hD : ∀ o ∈ D, o.Valid) (ψ : Bits (Wr A) → ℂ) :
    circMat (theO P T) (qFull P inp D) *ᵥ ψ = fun f => ψ (qperm P T inp D f) := by
  have hC := qC_valid P inp
  have hCr : ∀ o ∈ (qC P inp).reverse, o.Valid := fun o ho => hC o (List.mem_reverse.1 ho)
  have single : circMat (theO P T) [(qg : QG (n := n) (m := m) A)] =
      (qg : QG (n := n) (m := m) A).mat (theO P T) := by
    rw [circMat_cons, circMat_nil, one_mul]
  unfold qFull
  rw [circMat_append, circMat_append, circMat_append, circMat_append, ← mulVec_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, circ_cl _ _ hC, single, qg_mulVec,
    circ_cl _ _ hD, qg_mulVec, circ_cl _ _ hCr, List.reverse_reverse]
  rfl

/-- `D` reads only the answer register and writes only the query output wires. -/
structure CopyOk {r : ℕ} (out : Fin r → A.W) (D : List (COp (Wr A))) : Prop where
  valid : ∀ o ∈ D, o.Valid
  tgt : ∀ o ∈ D, ∃ j, o.target = rW (out j)
  ctl : ∀ o ∈ D, ∀ w, o.Ctl w → ∃ i, w = rans i

lemma qperm_eq {r : ℕ} (out : Fin r → A.W) (h : Function.Injective (Sum.elim inp out))
    (D : List (COp (Wr A))) (hD : CopyOk out D) (f : Bits (Wr A)) :
    qperm P T inp D f = f + delta D (Q713BCore.tau (theO P T ()) rin rans (exec (qC P inp) f)) := by
  set τ := Q713BCore.tau (theO P T ()) (rin : Fin (n + n) → Wr A) rans with hτ
  set c := exec (qC P inp) f with hc
  set Δ := delta D (τ c) with hΔ
  have hne : ∀ j j', inp j ≠ out j' := fun j j' e => by
    have := @h (Sum.inl j) (Sum.inr j') e
    simp at this
  have hDD : exec D.reverse (τ c) = τ c + Δ := by
    rw [exec_delta _ (fun o ho o' ho' hct => ?_), delta_reverse]
    obtain ⟨j, hj⟩ := hD.tgt o (List.mem_reverse.1 ho)
    obtain ⟨i, hi⟩ := hD.ctl o' (List.mem_reverse.1 ho') _ hct
    rw [hj] at hi
    cases hi
  have hΔoff : ∀ w, (∀ j, rW (out j) ≠ w) → Δ w = 0 := by
    intro w hw
    refine delta_off _ _ _ (fun o ho => ?_)
    obtain ⟨j, hj⟩ := hD.tgt o ho
    rw [hj]
    exact hw j
  have hΔin : ∀ k, Δ (rin k) = 0 := fun k => hΔoff _ (fun _ h => by cases h)
  have hΔans : ∀ i, Δ (rans i) = 0 := fun i => hΔoff _ (fun _ h => by cases h)
  have htau : τ (τ c + Δ) = c + Δ := by
    have e1 : (τ c + Δ) ∘ (rin : Fin (n + n) → Wr A) = c ∘ rin := by
      funext k
      rw [Function.comp, Pi.add_apply, hΔin, add_zero]
      exact Q713BCore.tau_off _ _ _ _ _ (fun _ h => by cases h)
    set g : Bits (Wr A) := fun i => ∑ j, if rans j = i then theO P T () (c ∘ rin) j else 0 with hg
    have a1 : τ c = c + g := rfl
    have a2 : τ (τ c + Δ) = (τ c + Δ) + g := by
      show (τ c + Δ) + (fun i => ∑ j, if rans j = i then
        theO P T () ((τ c + Δ) ∘ rin) j else 0) = _
      rw [e1]
    rw [a2, a1]
    funext w
    simp only [Pi.add_apply]
    have : g w + g w = 0 := CharTwo.add_self_eq_zero _
    linear_combination this
  have hrev : exec (qC P inp).reverse (c + Δ) = f + Δ := by
    set Tg : Wr A → Prop := fun w => ∃ j, rW (out j) = w with hTg
    have hops : ∀ o ∈ (qC P inp).reverse, ¬ Tg o.target ∧ ∀ w, o.Ctl w → ¬ Tg w := by
      intro o ho
      obtain ⟨⟨k, hk⟩, hct⟩ := qC_mem P inp o (List.mem_reverse.1 ho)
      constructor
      · rintro ⟨j, hj⟩
        rw [hk] at hj
        cases hj
      · rintro w hw ⟨j, hj⟩
        obtain ⟨j', hj'⟩ := hct w hw
        exact hne j' j (rW_inj (hj'.symm.trans hj.symm))
    funext w
    by_cases hw : Tg w
    · have off : ∀ g : Bits (Wr A), ∀ L : List (COp (Wr A)), (∀ o ∈ L, o ∈ qC P inp) →
          exec L g w = g w := by
        intro g L hL
        refine exec_off _ _ (fun o ho he => ?_) _
        obtain ⟨⟨k, hk⟩, _⟩ := qC_mem P inp o (hL o ho)
        obtain ⟨j, hj⟩ := hw
        rw [← he, hk] at hj
        cases hj
      rw [off _ _ (fun o ho => List.mem_reverse.1 ho), Pi.add_apply, Pi.add_apply, hc,
        off _ _ (fun o ho => ho)]
    · have hΔw : Δ w = 0 := hΔoff w (fun j hj => hw ⟨j, hj⟩)
      have := exec_agree (qC P inp).reverse Tg hops (c + Δ) c (fun x hx => by
        rw [Pi.add_apply, hΔoff x (fun j hj => hx ⟨j, hj⟩), add_zero]) w hw
      rw [this, hc, exec_cancel _ (qC_valid P inp), Pi.add_apply, hΔw, add_zero]
  show exec (qC P inp).reverse (τ (exec D.reverse (τ c))) = f + Δ
  rw [hDD, htau, hrev]

/-- On clean states the answer register receives the oracle value of the shifted coordinates. -/
lemma qvals (f : Bits (Wr A)) (hf : clean f) (i : Fin (m + 1)) :
    Q713BCore.tau (theO P T ()) rin rans (exec (qC P inp) f) (rans i) =
      theO P T () (low P (f ∘ rW ∘ inp) - P.y) i := by
  set c := exec (qC P inp) f with hc
  have ed : c = f + delta (qC P inp) f := by
    refine exec_delta _ (fun o ho o' ho' hct => ?_) f
    obtain ⟨⟨k, hk⟩, _⟩ := qC_mem P inp o ho
    obtain ⟨j, hj⟩ := (qC_mem P inp o' ho').2 _ hct
    rw [hk] at hj
    cases hj
  have hin : c ∘ (rin : Fin (n + n) → Wr A) = low P (f ∘ rW ∘ inp) - P.y := by
    funext k
    set z := f ∘ rW ∘ inp with hz
    rw [Function.comp, ed, Pi.add_apply, show f (rin k) = 0 from hf.1 k, zero_add,
      Pi.sub_apply, CharTwo.sub_eq_add]
    unfold qC
    rw [delta_append, delta_flat, delta_flat]
    have h1 : (∑ k', delta ((List.finRange (n + n + n)).flatMap fun j =>
        if Ui P.U (hi k') j = 1 then [COp.cnot (rW (inp j)) (rin k')] else []) f (rin k)) =
        low P z k := by
      rw [Finset.sum_eq_single k]
      · rw [delta_flat]
        unfold low
        simp only [mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [delta_ite]
        simp only [COp.target, if_true, COp.val]
        have : ∀ a : ZMod 2, (if a = 1 then z j else 0) = a * z j := by
          intro a
          rcases zmod2_cases a with h | h <;> simp [h]
        exact this _
      · intro k' _ hk'
        rw [delta_flat]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [delta_ite]
        simp [COp.target, hk']
      · simp
    have h2 : (∑ k', delta (if P.y k' = 1 then [COp.x (rin k')] else []) f (rin k : Wr A)) =
        P.y k := by
      rw [Finset.sum_eq_single k]
      · rw [delta_ite]
        simp only [COp.target, if_true, COp.val]
        have : ∀ a : ZMod 2, (if a = 1 then (1 : ZMod 2) else 0) = a := by
          intro a
          rcases zmod2_cases a with h | h <;> simp [h]
        exact this _
      · intro k' _ hk'
        rw [delta_ite]
        simp [COp.target, hk']
      · simp
    rw [h1, h2]
  have hans : c (rans i) = 0 := by
    rw [ed, Pi.add_apply, delta_off, add_zero]
    · exact hf.2 (.inr (.inr (.inr i)))
    · intro o ho
      obtain ⟨⟨k, hk⟩, _⟩ := qC_mem P inp o ho
      rw [hk]
      simp
  rw [Q713BCore.tau_out _ _ _ (fun a b h => by simpa using h), hans, zero_add, hin]

noncomputable def tD (out : Fin 1 → A.W) : List (COp (Wr A)) :=
  [.x (rW (out 0)), .cnot (rans (Fin.last m)) (rW (out 0))]

noncomputable def oD (out : Fin (m + 1) → A.W) : List (COp (Wr A)) :=
  (List.finRange (m + 1)).map fun j => .cnot (rans j) (rW (out j))

lemma tD_ok (out : Fin 1 → A.W) : CopyOk (m := m) out (tD out) := by
  have : ∀ o ∈ tD (m := m) out, o = .x (rW (out 0)) ∨ o = .cnot (rans (Fin.last m)) (rW (out 0)) :=
    fun o ho => by simpa [tD] using ho
  refine ⟨fun o ho => ?_, fun o ho => ?_, fun o ho w hw => ?_⟩
  · rcases this o ho with rfl | rfl <;> simp [COp.Valid, COp.Ctl, COp.target]
  · rcases this o ho with rfl | rfl <;> exact ⟨0, rfl⟩
  · rcases this o ho with rfl | rfl
    · exact hw.elim
    · exact ⟨_, hw⟩

lemma oD_ok (out : Fin (m + 1) → A.W) : CopyOk out (oD out) := by
  have : ∀ o ∈ oD out, ∃ j, o = .cnot (rans j) (rW (out j)) := by
    intro o ho
    simp only [oD, List.mem_map, List.mem_finRange, true_and] at ho
    obtain ⟨j, rfl⟩ := ho
    exact ⟨j, rfl⟩
  refine ⟨fun o ho => ?_, fun o ho => ?_, fun o ho w hw => ?_⟩
  · obtain ⟨j, rfl⟩ := this o ho
    simp [COp.Valid, COp.Ctl, COp.target]
  · obtain ⟨j, rfl⟩ := this o ho
    exact ⟨j, rfl⟩
  · obtain ⟨j, rfl⟩ := this o ho
    exact ⟨_, hw⟩

lemma circ_hidden {r : ℕ} (out : Fin r → A.W) (h : Function.Injective (Sum.elim inp out))
    (D : List (COp (Wr A))) (hD : CopyOk out D)
    (o : Bits (Fin (n + n + n)) → Bits (Fin r))
    (hval : ∀ f : Bits (Wr A), clean f → ∀ j,
      delta D (Q713BCore.tau (theO P T ()) rin rans (exec (qC P inp) f)) (rW (out j)) =
        o (f ∘ rW ∘ inp) j)
    (χ : Bits A.W → ℂ) :
    circMat (theO P T) (qFull P inp D) *ᵥ G χ = G (queryMat o inp out *ᵥ χ) := by
  rw [circ_q P T inp D hD.valid]
  refine query_of_shift inp out h _ _ (fun f w hw => ?_) (fun f hf j => ?_) χ
  · rw [qperm_eq P T inp out h D hD, Pi.add_apply, delta_off, add_zero]
    intro o' ho'
    obtain ⟨j, hj⟩ := hD.tgt o' ho'
    rw [hj]
    exact hw j
  · rw [qperm_eq P T inp out h D hD, Pi.add_apply, hval f hf]

lemma circ_memT (out : Fin 1 → A.W) (h : Function.Injective (Sum.elim inp out))
    (χ : Bits A.W → ℂ) :
    circMat (theO P T) (qFull P inp (tD (m := m) out)) *ᵥ G χ =
      G (queryMat (orcT P T .memT) inp out *ᵥ χ) := by
  classical
  refine circ_hidden P T inp out h _ (tD_ok out) _ (fun f hf j => ?_) χ
  rw [Fin.fin_one_eq_zero j]
  have : ∀ b : Bits (Wr A), delta (tD (m := m) out) b (rW (out 0)) =
      1 + b (rans (Fin.last m)) := by
    intro b
    simp [delta, tD, COp.target, COp.val]
  rw [this, qvals P T inp f hf]
  show 1 + encOpt (if low P (f ∘ rW ∘ inp) - P.y ∈ T then some P.b else none) (Fin.last m) =
    if low P (f ∘ rW ∘ inp) - P.y ∈ T then 1 else 0
  split_ifs
  · simp only [encOpt, Fin.val_last, lt_irrefl, dif_neg, not_false_eq_true, add_zero]
  · simp only [encOpt, Fin.val_last, lt_irrefl, if_false]
    decide

lemma circ_st0 (out : Fin (m + 1) → A.W) (h : Function.Injective (Sum.elim inp out))
    (χ : Bits A.W → ℂ) :
    circMat (theO P T) (qFull P inp (oD out)) *ᵥ G χ =
      G (queryMat (orcT P T .stage0) inp out *ᵥ χ) := by
  classical
  have hout : Function.Injective out := h.comp (g := Sum.elim inp out) (f := Sum.inr)
    Sum.inr_injective
  refine circ_hidden P T inp out h _ (oD_ok out) _ (fun f hf j => ?_) χ
  have : ∀ b : Bits (Wr A), delta (oD out) b (rW (out j)) = b (rans j) := by
    intro b
    unfold oD
    rw [delta_finRange, Finset.sum_eq_single j]
    · simp [COp.target, COp.val]
    · intro j' _ hj'
      rw [if_neg]
      simp only [COp.target]
      exact fun e => hj' (hout (rW_inj e))
    · simp
  rw [this, qvals P T inp f hf]
  rfl

/-! ### one adversary gate -/

noncomputable def tr : Gate A.W GOrc (gInLen (n + n + n)) (gOutLen m m) →
    List (QG (n := n) (m := m) A)
  | .one c U => [.one (rW c) U]
  | .two c d U => [.two (rW c) (rW d) U]
  | .query .memT inp out => qFull P inp (tD out)
  | .query .memS inp out => cl (sFull P inp out)
  | .query .stage0 inp out => qFull P inp (oD out)
  | .query .stage1 _ _ => []

lemma circ_tr (g : Gate A.W GOrc (gInLen (n + n + n)) (gOutLen m m)) (hg : g.WellFormed)
    (hq : ¬ g.Queries .stage1) (χ : Bits A.W → ℂ) :
    circMat (theO P T) (tr P g) *ᵥ G χ = G (g.mat (orcT P T) *ᵥ χ) := by
  have single : ∀ g' : QG (n := n) (m := m) A,
      circMat (theO P T) [g'] = g'.mat (theO P T) := fun g' => by
    rw [circMat_cons, circMat_nil, one_mul]
  cases g with
  | one c U =>
    have e : (Gate.one (rW c) U : QG (n := n) (m := m) A).mat (theO P T) =
        lift rW ((Gate.one c U : Gate A.W GOrc (gInLen (n + n + n)) (gOutLen m m)).mat
          (orcT P T)) := by
      show onWires (fun _ : Fin 1 => (rW c : Wr A)) _ = lift rW (onWires (fun _ : Fin 1 => c) _)
      rw [lift_onWires rW_inj]
      rfl
    exact (congrArg (fun M => M *ᵥ G χ) ((single _).trans e)).trans (G_lift _ χ)
  | two c d U =>
    have e : (Gate.two (rW c) (rW d) U : QG (n := n) (m := m) A).mat (theO P T) =
        lift rW ((Gate.two c d U : Gate A.W GOrc (gInLen (n + n + n)) (gOutLen m m)).mat
          (orcT P T)) := by
      show onWires (pairWires (rW c : Wr A) (rW d)) _ = lift rW (onWires (pairWires c d) _)
      rw [lift_onWires rW_inj]
      congr 1
      funext i
      fin_cases i <;> rfl
    exact (congrArg (fun M => M *ᵥ G χ) ((single _).trans e)).trans (G_lift _ χ)
  | query o inp out =>
    cases o with
    | memT => exact circ_memT P T inp out hg χ
    | memS => exact circ_memS P T inp _ out hg χ
    | stage0 => exact circ_st0 P T inp out hg χ
    | stage1 => exact absurd rfl hq

lemma circ_trs (L : GCirc A.W (n + n + n) m m)
    (hL : ∀ g ∈ L, g.WellFormed ∧ ¬ g.Queries .stage1) (χ : Bits A.W → ℂ) :
    circMat (theO P T) (L.flatMap (tr P)) *ᵥ G χ = G (circMat (orcT P T) L *ᵥ χ) := by
  induction L generalizing χ with
  | nil => simp [circMat_nil]
  | cons g L ih =>
    rw [List.flatMap_cons, circMat_append, ← mulVec_mulVec,
      circ_tr P T g (hL g (by simp)).1 (hL g (by simp)).2,
      ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)), circMat_cons, mulVec_mulVec]

/-! ### preparing the coset state -/

variable (A)

noncomputable def hPrep : List (QG (n := n) (m := m) A) :=
  ((List.finRange n).map fun k => (Gate.one (rt (i1 n n n rfl k)) uH : CG (Wr A))).map up

variable {A}
variable (vin : Fin (n + n + n) → A.W)

noncomputable def c1 : List (COp (Wr A)) :=
  (List.finRange (n + n + n)).flatMap fun i => (List.finRange (n + n + n)).flatMap fun j =>
    if Um P.U i j = 1 then [.cnot (rt j) (rW (vin i))] else []

noncomputable def c2 : List (COp (Wr A)) :=
  (List.finRange (n + n + n)).flatMap fun i => (List.finRange (n + n + n)).flatMap fun j =>
    if Ui P.U i j = 1 then [.cnot (rW (vin j)) (rt i)] else []

noncomputable def Zm : Matrix (ZMod 2) (ZMod 2) ℂ :=
  fun a b => if a = b then sgn a else 0

lemma Zm_unitary : Zmᴴ * Zm = 1 := by
  ext a b
  rw [mul_apply, sum_z2]
  have h1 : ((0 : ZMod 2) = 1) = False := by simp
  have h2 : ((1 : ZMod 2) = 0) = False := by simp
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [Zm, Matrix.one_apply, sgn_zero, sgn_one, h1, h2]

noncomputable def uZ : Matrix.unitaryGroup (Bits (Fin 1)) ℂ := ⟨oneMat Zm, oneMat_unitary _ Zm_unitary⟩

noncomputable def zL : List (QG (n := n) (m := m) A) :=
  (List.finRange (n + n + n)).flatMap fun i =>
    if P.u i = 1 then [.one (rW (vin i)) uZ] else []

noncomputable def xL : List (COp (Wr A)) :=
  (List.finRange (n + n + n)).flatMap fun i =>
    if wvec P i = 1 then [.x (rW (vin i))] else []

noncomputable def prep : List (QG (n := n) (m := m) A) :=
  hPrep A ++ cl (c1 P vin) ++ cl (c2 P vin) ++ zL P vin ++ cl (xL P vin)

lemma c1_mem (o : COp (Wr A)) (ho : o ∈ c1 P vin) :
    ∃ i j, o = .cnot (rt j) (rW (vin i)) := by
  simp only [c1, List.mem_flatMap, List.mem_finRange, true_and] at ho
  obtain ⟨i, j, ho⟩ := ho
  split_ifs at ho
  · exact ⟨i, j, List.mem_singleton.1 ho⟩
  · exact absurd ho List.not_mem_nil

lemma c2_mem (o : COp (Wr A)) (ho : o ∈ c2 P vin) :
    ∃ i j, o = .cnot (rW (vin j)) (rt i) := by
  simp only [c2, List.mem_flatMap, List.mem_finRange, true_and] at ho
  obtain ⟨i, j, ho⟩ := ho
  split_ifs at ho
  · exact ⟨i, j, List.mem_singleton.1 ho⟩
  · exact absurd ho List.not_mem_nil

lemma xL_mem (o : COp (Wr A)) (ho : o ∈ xL P vin) : ∃ i, o = .x (rW (vin i)) := by
  simp only [xL, List.mem_flatMap, List.mem_finRange, true_and] at ho
  obtain ⟨i, ho⟩ := ho
  split_ifs at ho
  · exact ⟨i, List.mem_singleton.1 ho⟩
  · exact absurd ho List.not_mem_nil

lemma c1_valid : ∀ o ∈ c1 P vin, o.Valid := fun o ho => by
  obtain ⟨i, j, rfl⟩ := c1_mem P vin o ho
  simp [COp.Valid, COp.Ctl, COp.target]

lemma c2_valid : ∀ o ∈ c2 P vin, o.Valid := fun o ho => by
  obtain ⟨i, j, rfl⟩ := c2_mem P vin o ho
  simp [COp.Valid, COp.Ctl, COp.target]

lemma xL_valid : ∀ o ∈ xL P vin, o.Valid := fun o ho => by
  obtain ⟨i, rfl⟩ := xL_mem P vin o ho
  simp [COp.Valid, COp.Ctl]

open Classical in
/-- The coset state `|S + w⟩` with phases, on the adversary's wires. -/
noncomputable def coset : Bits A.W → ℂ :=
  fun f => (if (f ∘ vin) - wvec P ∈ anchorS n P.U then
      ((Real.sqrt 2 : ℂ) ^ n)⁻¹ * sgn (((f ∘ vin) - wvec P) ⬝ᵥ P.u) else 0) *
    (if ∀ w, (∀ j, vin j ≠ w) → f w = 0 then 1 else 0)

/-- The vector put on the vessel wires. -/
noncomputable def vec (f : Bits (Wr A)) : Bits (Fin (n + n + n)) := fun i => f (rW (vin i))

noncomputable def tvec (f : Bits (Wr A)) : Bits (Fin (n + n + n)) := fun i => f (rt i)

lemma e1 (hv : Function.Injective vin) (f : Bits (Wr A)) :
    exec (c1 P vin).reverse f = f + delta (c1 P vin) f ∧
      (∀ i, delta (c1 P vin) f (rW (vin i)) = (Um P.U *ᵥ tvec f) i) := by
  constructor
  · rw [exec_delta _ (fun o ho o' ho' hct => ?_), delta_reverse]
    obtain ⟨i, j, rfl⟩ := c1_mem P vin o (List.mem_reverse.1 ho)
    obtain ⟨i', j', rfl⟩ := c1_mem P vin o' (List.mem_reverse.1 ho')
    simp [COp.Ctl, COp.target] at hct
  · intro i
    unfold c1
    rw [delta_flat, Finset.sum_eq_single i]
    · rw [delta_flat]
      simp only [mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [delta_ite]
      simp only [COp.target, if_true, COp.val, tvec]
      have : ∀ a b : ZMod 2, (if a = 1 then b else 0) = a * b := by
        intro a b
        rcases zmod2_cases a with h | h <;> simp [h]
      exact this _ _
    · intro i' _ hi'
      rw [delta_flat]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [delta_ite]
      have : (COp.cnot (rt j) (rW (vin i')) : COp (Wr A)).target ≠ rW (vin i) := fun e =>
        hi' (hv (rW_inj e))
      simp only [this, if_false, ite_self]
    · simp

lemma e2 (f : Bits (Wr A)) :
    exec (c2 P vin).reverse f = f + delta (c2 P vin) f ∧
      (∀ i, delta (c2 P vin) f (rt i) = (Ui P.U *ᵥ vec vin f) i) := by
  constructor
  · rw [exec_delta _ (fun o ho o' ho' hct => ?_), delta_reverse]
    obtain ⟨i, j, rfl⟩ := c2_mem P vin o (List.mem_reverse.1 ho)
    obtain ⟨i', j', rfl⟩ := c2_mem P vin o' (List.mem_reverse.1 ho')
    simp [COp.Ctl, COp.target] at hct
  · intro i
    unfold c2
    rw [delta_flat, Finset.sum_eq_single i]
    · rw [delta_flat]
      simp only [mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [delta_ite]
      simp only [COp.target, if_true, COp.val, vec]
      have : ∀ a b : ZMod 2, (if a = 1 then b else 0) = a * b := by
        intro a b
        rcases zmod2_cases a with h | h <;> simp [h]
      exact this _ _
    · intro i' _ hi'
      rw [delta_flat]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [delta_ite]
      have : (COp.cnot (rW (vin j)) (rt i') : COp (Wr A)).target ≠ rt i := fun e => by
        simp only [COp.target, rt, Sum.inr.injEq, Sum.inl.injEq] at e
        exact hi' e
      simp only [this, if_false, ite_self]
    · simp

/-- The state of all wires after the two linear maps. -/
noncomputable def psi2 : Bits (Wr A) → ℂ :=
  open Classical in
    fun f => if clean f ∧ (∀ w, (∀ j, vin j ≠ w) → f (rW w) = 0) ∧ vec vin f ∈ anchorS n P.U
      then ((Real.sqrt 2 : ℂ) ^ n)⁻¹ else 0

open Classical in
/-- `H^{⊗n}` on the first `n` scratch wires, applied to the all-zero state. -/
lemma had_prep (orc : OracleAssign Unit (fun _ => n + n) (fun _ => m + 1)) :
    circMat orc (hPrep A) *ᵥ (fun f : Bits (Wr A) => if f = 0 then 1 else 0) =
      fun f => if (∀ w, (∀ k : Fin n, rt (i1 n n n rfl k) ≠ w) → f w = 0)
        then ((Real.sqrt 2 : ℂ) ^ n)⁻¹ else 0 := by
  set w : Fin n → Wr A := fun k => rt (i1 n n n rfl k) with hw
  have hwi : Function.Injective w := fun a b h => by
    simp only [hw, rt, Sum.inr.injEq, Sum.inl.injEq] at h
    exact Fin.ext (congrArg Fin.val h :)
  unfold hPrep
  rw [circ_up, had_layer noOrc w hwi, onWires_eq_lift]
  funext f
  rw [lift_mulVec hwi]
  have key : ∀ y : Bits (Fin n), (ext' w y f = 0) ↔ y = 0 ∧ ∀ x, (∀ k, w k ≠ x) → f x = 0 := by
    intro y
    constructor
    · intro h
      refine ⟨?_, fun x hx => ?_⟩
      · rw [← ext'_comp hwi y f, h]
        rfl
      · rw [← ext'_off w y f x hx, h]
        rfl
    · rintro ⟨rfl, h⟩
      funext x
      by_cases hx : ∃ k, w k = x
      · obtain ⟨k, rfl⟩ := hx
        rw [ext'_at hwi]
        rfl
      · rw [ext'_off w _ f x (fun k hk => hx ⟨k, hk⟩)]
        exact h x (fun k hk => hx ⟨k, hk⟩)
  simp only [key, ite_and, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (0 : Bits (Fin n))]
  simp only [Finset.mem_univ, if_true]
  split_ifs
  · simp [hadamard, sgn_zero]
  · rfl

lemma prep_lin (hv : Function.Injective vin) :
    circMat (theO P T) (hPrep A ++ cl (c1 P vin) ++ cl (c2 P vin)) *ᵥ
      (fun f : Bits (Wr A) => open Classical in if f = 0 then 1 else 0) = psi2 P vin := by
  classical
  rw [circMat_append, circMat_append, ← mulVec_mulVec, ← mulVec_mulVec, had_prep,
    circ_cl _ _ (c1_valid P vin), circ_cl _ _ (c2_valid P vin)]
  funext f
  unfold psi2
  set g := exec (c2 P vin).reverse f with hg
  set h := exec (c1 P vin).reverse g with hh
  refine if_congr ?_ rfl rfl
  have hg1 : g = f + delta (c2 P vin) f := (e2 P vin f).1
  have hh1 : h = g + delta (c1 P vin) g := (e1 P vin hv g).1
  have off2 : ∀ x, (∀ i, rt i ≠ x) → g x = f x := by
    intro x hx
    rw [hg1, Pi.add_apply, delta_off, add_zero]
    intro o ho
    obtain ⟨i, j, rfl⟩ := c2_mem P vin o ho
    exact hx i
  have off1 : ∀ x, (∀ i, rW (vin i) ≠ x) → h x = g x := by
    intro x hx
    rw [hh1, Pi.add_apply, delta_off, add_zero]
    intro o ho
    obtain ⟨i, j, rfl⟩ := c1_mem P vin o ho
    exact hx i
  have gt : tvec g = tvec f + Ui P.U *ᵥ vec vin f := by
    funext i
    show g (rt i) = _
    rw [hg1, Pi.add_apply, (e2 P vin f).2]
    rfl
  have gv : vec vin g = vec vin f := by
    funext i
    exact off2 _ (fun _ h => by cases h)
  have hv' : vec vin h = vec vin f + Um P.U *ᵥ tvec g := by
    funext i
    show h (rW (vin i)) = _
    rw [hh1, Pi.add_apply, (e1 P vin hv g).2, show g (rW (vin i)) = vec vin f i from congrFun gv i]
    rfl
  have ht : tvec h = tvec g := by
    funext i
    exact off1 _ (fun _ h => by cases h)
  have self : ∀ a : Bits (Fin (n + n + n)), a + a = 0 := fun a => by
    funext i
    exact CharTwo.add_self_eq_zero _
  have hvz : vec vin h = 0 ↔ tvec f = 0 := by
    rw [hv', gt, Matrix.mulVec_add, Um_mulVec_Ui]
    have : vec vin f + (Um P.U *ᵥ tvec f + vec vin f) = Um P.U *ᵥ tvec f := by
      rw [add_comm (Um P.U *ᵥ tvec f), ← add_assoc, self, zero_add]
    rw [this]
    constructor
    · intro h0
      have := congrArg (fun a => Ui P.U *ᵥ a) h0
      simpa only [Ui_mulVec_Um, Matrix.mulVec_zero] using this
    · intro h0
      rw [h0, Matrix.mulVec_zero]
  have key : (∀ w, (∀ k : Fin n, rt (i1 n n n rfl k) ≠ w) → h w = 0) ↔
      (vec vin h = 0 ∧ (∀ i : Fin (n + n + n), n ≤ (i : ℕ) → tvec h i = 0)) ∧
        ((∀ k, h (rin k) = 0) ∧ (∀ i, h (rc i) = 0) ∧ (∀ i, h (ra i) = 0) ∧
          (∀ i, h (rans i) = 0)) ∧ (∀ w, (∀ j, vin j ≠ w) → h (rW w) = 0) := by
    constructor
    · intro H
      refine ⟨⟨funext fun i => H _ (fun _ h => by cases h), fun i hi => H _ (fun k e => ?_)⟩,
        ⟨fun k => H _ (fun _ h => by cases h), fun i => H _ (fun _ h => by cases h),
          fun i => H _ (fun _ h => by cases h), fun i => H _ (fun _ h => by cases h)⟩,
        fun w _ => H _ (fun _ h => by cases h)⟩
      simp only [rt, Sum.inr.injEq, Sum.inl.injEq] at e
      have := congrArg Fin.val e
      have := k.2
      simp only [i1] at *
      omega
    · rintro ⟨⟨H1, H2⟩, ⟨H3, H4, H5, H6⟩, H7⟩ w hw
      rcases w with k | w | i | i | i | i
      · exact H3 k
      · by_cases hj : ∃ j, vin j = w
        · obtain ⟨j, rfl⟩ := hj
          exact congrFun H1 j
        · exact H7 w (fun j h => hj ⟨j, h⟩)
      · by_cases hi : (i : ℕ) < n
        · exact absurd rfl (hw ⟨i, hi⟩)
        · exact H2 i (by omega)
      · exact H4 i
      · exact H5 i
      · exact H6 i
  have same : ∀ x : Wr A, (∀ i, rt i ≠ x) → (∀ i, rW (vin i) ≠ x) → h x = f x := fun x a b =>
    (off1 x b).trans (off2 x a)
  rw [key, hvz, ht]
  have s1 : ∀ k, h (rin k) = f (rin k) := fun k =>
    same _ (fun _ h => by cases h) (fun _ h => by cases h)
  have s2 : ∀ i, h (rc i) = f (rc i) := fun k =>
    same _ (fun _ h => by cases h) (fun _ h => by cases h)
  have s3 : ∀ i, h (ra i) = f (ra i) := fun k =>
    same _ (fun _ h => by cases h) (fun _ h => by cases h)
  have s4 : ∀ i, h (rans i) = f (rans i) := fun k =>
    same _ (fun _ h => by cases h) (fun _ h => by cases h)
  have s5 : (∀ w, (∀ j, vin j ≠ w) → h (rW w) = 0) ↔
      ∀ w, (∀ j, vin j ≠ w) → f (rW w) = 0 := by
    refine forall_congr' fun w => forall_congr' fun hw => ?_
    rw [same (rW w) (fun _ h => by cases h) (fun i e => hw i (rW_inj e))]
  simp only [s1, s2, s3, s4, s5]
  have hS : vec vin f ∈ anchorS n P.U ↔
      ∀ i : Fin (n + n + n), n ≤ (i : ℕ) → (Ui P.U *ᵥ vec vin f) i = 0 := by
    unfold anchorS
    exact mem_colSpan_iff _ _ _
  constructor
  · rintro ⟨⟨t0, ts⟩, ⟨a1, a2, a3, a4⟩, a5⟩
    refine ⟨⟨a1, fun x => ?_⟩, a5, hS.2 (fun i hi => ?_)⟩
    · rcases x with i | i | i | i
      · exact congrFun t0 i
      · exact a2 i
      · exact a3 i
      · exact a4 i
    · have := ts i hi
      rw [gt, t0, zero_add] at this
      exact this
  · rintro ⟨⟨a1, a2⟩, a5, a6⟩
    have t0 : tvec f = 0 := funext fun i => a2 (.inl i)
    refine ⟨⟨t0, fun i hi => ?_⟩, ⟨a1, fun i => a2 (.inr (.inl i)),
      fun i => a2 (.inr (.inr (.inl i))), fun i => a2 (.inr (.inr (.inr i)))⟩, a5⟩
    rw [gt, t0, zero_add]
    exact hS.1 a6 i hi

lemma z_list (orc : OracleAssign Unit (fun _ => n + n) (fun _ => m + 1))
    (L : List (Fin (n + n + n))) (ψ : Bits (Wr A) → ℂ) :
    circMat orc (L.flatMap fun i =>
        if P.u i = 1 then [.one (rW (vin i)) uZ] else []) *ᵥ ψ =
      fun f => (L.map fun i => sgn (P.u i * f (rW (vin i)))).prod * ψ f := by
  induction L generalizing ψ with
  | nil => simp [circMat_nil]
  | cons i L ih =>
    rw [List.flatMap_cons, circMat_append, ← mulVec_mulVec]
    have h1 : circMat orc (if P.u i = 1 then
          [(.one (rW (vin i)) uZ : QG (n := n) (m := m) A)] else []) *ᵥ ψ =
        fun f => sgn (P.u i * f (rW (vin i))) * ψ f := by
      rcases zmod2_cases (P.u i) with h | h
      · rw [h, if_neg (by simp), circMat_nil, one_mulVec]
        funext f
        rw [zero_mul, sgn_zero, one_mul]
      · rw [h, if_pos rfl, circMat_cons, circMat_nil, one_mul]
        funext f
        show (onWires (fun _ : Fin 1 => (rW (vin i) : Wr A)) (oneMat Zm) *ᵥ ψ) f = _
        rw [one_mulVec_apply, one_mul]
        rw [Finset.sum_eq_single (f (rW (vin i)))]
        · rw [Function.update_eq_self]
          simp [Zm]
        · intro b _ hb
          simp [Zm, Ne.symm hb]
        · simp
    rw [h1, ih]
    funext f
    rw [List.map_cons, List.prod_cons]
    ring

lemma circ_prep (hv : Function.Injective vin) :
    circMat (theO P T) (prep P vin) *ᵥ
      (fun f : Bits (Wr A) => open Classical in if f = 0 then 1 else 0) = G (coset P vin) := by
  classical
  have hz : ∀ ψ : Bits (Wr A) → ℂ, circMat (theO P T) (zL P vin) *ᵥ ψ =
      fun f => sgn (vec vin f ⬝ᵥ P.u) * ψ f := by
    intro ψ
    unfold zL
    rw [z_list]
    funext f
    rw [← Fin.prod_univ_def, dotProduct, sgn_sum]
    refine congrArg (· * ψ f) (Finset.prod_congr rfl fun i _ => ?_)
    rw [mul_comm]
    rfl
  unfold prep
  rw [circMat_append, circMat_append, ← mulVec_mulVec, ← mulVec_mulVec, prep_lin P T vin hv, hz,
    circ_cl _ _ (xL_valid P vin)]
  funext f
  set g := exec (xL P vin).reverse f with hg
  have hg1 : g = f + delta (xL P vin) f := by
    rw [hg, exec_delta _ (fun o _ o' ho' => ?_), delta_reverse]
    obtain ⟨i, rfl⟩ := xL_mem P vin o' (List.mem_reverse.1 ho')
    simp [COp.Ctl]
  have off : ∀ x, (∀ i, rW (vin i) ≠ x) → g x = f x := by
    intro x hx
    rw [hg1, Pi.add_apply, delta_off, add_zero]
    intro o ho
    obtain ⟨i, rfl⟩ := xL_mem P vin o ho
    exact hx i
  have gv : vec vin g = vec vin f - wvec P := by
    funext i
    show g (rW (vin i)) = f (rW (vin i)) - wvec P i
    rw [hg1, Pi.add_apply, CharTwo.sub_eq_add]
    congr 1
    unfold xL
    rw [delta_flat, Finset.sum_eq_single i]
    · rw [delta_ite]
      simp only [COp.target, if_true, COp.val]
      have : ∀ a : ZMod 2, (if a = 1 then (1 : ZMod 2) else 0) = a := by
        intro a
        rcases zmod2_cases a with h | h <;> simp [h]
      exact this _
    · intro i' _ hi'
      rw [delta_ite]
      have : (COp.x (rW (vin i')) : COp (Wr A)).target ≠ rW (vin i) := fun e =>
        hi' (hv (rW_inj e))
      simp only [this, if_false, ite_self]
    · simp
  have hc : clean g ↔ clean f := by
    unfold clean
    have a1 : ∀ k, g (rin k) = f (rin k) := fun k => off _ (fun _ h => by cases h)
    have a2 : ∀ x : Aux n m, g (.inr (.inr x)) = f (.inr (.inr x)) := fun x =>
      off _ (fun _ h => by cases h)
    simp only [a1, a2]
  have ho : (∀ w, (∀ j, vin j ≠ w) → g (rW w) = 0) ↔ ∀ w, (∀ j, vin j ≠ w) → f (rW w) = 0 := by
    refine forall_congr' fun w => forall_congr' fun hw => ?_
    rw [off (rW w) (fun i e => hw i (rW_inj e))]
  show sgn (vec vin g ⬝ᵥ P.u) * psi2 P vin g = G (coset P vin) f
  unfold psi2 G coset
  have e3 : (f ∘ (rW : A.W → Wr A)) ∘ vin = vec vin f := rfl
  have e4 : (∀ w, (∀ j, vin j ≠ w) → (f ∘ (rW : A.W → Wr A)) w = 0) =
      (∀ w, (∀ j, vin j ≠ w) → f (rW w) = 0) := rfl
  simp only [hc, ho, gv, e3, e4]
  by_cases h1 : clean f
  · by_cases h2 : ∀ w, (∀ j, vin j ≠ w) → f (rW w) = 0
    · by_cases h3 : vec vin f - wvec P ∈ anchorS n P.U
      · rw [if_pos ⟨h1, h2, h3⟩, if_pos h3, if_pos h2, if_pos h1]
        ring
      · rw [if_neg (fun h => h3 h.2.2), if_neg h3]
        simp
    · rw [if_neg (fun h => h2 h.2.1), if_neg h2]
      simp
  · rw [if_neg (fun h => h1 h.1), if_neg h1]
    simp

/-! ### the whole algorithm -/

/-- Prepare the coset state, then run the adversary gates `L`. -/
noncomputable def alg (L : GCirc A.W (n + n + n) m m) : List (QG (n := n) (m := m) A) :=
  prep P vin ++ L.flatMap (tr P)

lemma circ_alg (hv : Function.Injective vin) (L : GCirc A.W (n + n + n) m m)
    (hL : ∀ g ∈ L, g.WellFormed ∧ ¬ g.Queries .stage1) :
    circMat (theO P T) (alg P vin L) *ᵥ
      (fun f : Bits (Wr A) => open Classical in if f = 0 then 1 else 0) =
      G (circMat (orcT P T) L *ᵥ coset P vin) := by
  unfold alg
  rw [circMat_append, ← mulVec_mulVec, circ_prep P T vin hv, circ_trs P T L hL]

/-! ### well-formedness and size -/

lemma wf_cl (L : List (COp (Wr A))) (h : ∀ o ∈ L, o.Valid) :
    ∀ g ∈ cl (a := n + n) (b := m + 1) L, g.WellFormed := by
  intro g hg
  unfold cl at hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  obtain ⟨o, ho, hg'⟩ := List.mem_flatMap.1 hg'
  have := COp.wf_gates o (h o ho) g' hg'
  cases g' with
  | one => trivial
  | two => exact this
  | query k _ _ => exact k.elim

lemma wf_qFull (D : List (COp (Wr A))) (hD : ∀ o ∈ D, o.Valid) :
    ∀ g ∈ qFull P inp D, g.WellFormed := by
  intro g hg
  simp only [qFull, List.mem_append, List.mem_singleton] at hg
  rcases hg with (((hg | rfl) | hg) | rfl) | hg
  · exact wf_cl _ (qC_valid P inp) g hg
  · exact qg_wf
  · exact wf_cl _ hD g hg
  · exact qg_wf
  · exact wf_cl _ (fun o ho => qC_valid P inp o (List.mem_reverse.1 ho)) g hg

lemma wf_tr (g : Gate A.W GOrc (gInLen (n + n + n)) (gOutLen m m)) (hg : g.WellFormed) :
    ∀ g' ∈ tr P g, g'.WellFormed := by
  cases g with
  | one c U =>
    intro g' h
    simp only [tr, List.mem_singleton] at h
    subst h
    trivial
  | two c d U =>
    intro g' h
    simp only [tr, List.mem_singleton] at h
    subst h
    exact fun e => hg (rW_inj e)
  | query o inp out =>
    cases o with
    | memT => exact wf_qFull P inp _ (tD_ok out).valid
    | memS => exact wf_cl _ (sFull_valid P inp out)
    | stage0 => exact wf_qFull P inp _ (oD_ok out).valid
    | stage1 => intro g' h; exact absurd h List.not_mem_nil

lemma wf_alg (L : GCirc A.W (n + n + n) m m) (hL : ∀ g ∈ L, g.WellFormed) :
    ∀ g ∈ alg P vin L, g.WellFormed := by
  intro g hg
  simp only [alg, prep, List.mem_append] at hg
  rcases hg with ((((hg | hg) | hg) | hg) | hg) | hg
  · unfold hPrep at hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hg'
    trivial
  · exact wf_cl _ (c1_valid P vin) g hg
  · exact wf_cl _ (c2_valid P vin) g hg
  · simp only [zL, List.mem_flatMap, List.mem_finRange, true_and] at hg
    obtain ⟨i, hg⟩ := hg
    split_ifs at hg
    · rw [List.mem_singleton] at hg
      subst hg
      trivial
    · exact absurd hg List.not_mem_nil
  · exact wf_cl _ (xL_valid P vin) g hg
  · obtain ⟨g', hg', hg⟩ := List.mem_flatMap.1 hg
    exact wf_tr P g' (hL g' hg') g hg

lemma len_cl {a b : ℕ} (L : List (COp (Wr A))) :
    (cl (a := a) (b := b) L).length ≤ L.length * 5 := by
  unfold cl
  rw [List.length_map]
  induction L with
  | nil => simp [gatesOf]
  | cons o L ih =>
    have e : gatesOf (o :: L) = o.gates ++ gatesOf L := by simp [gatesOf]
    rw [e, List.length_append, List.length_cons]
    have := COp.length_gates o
    omega

lemma len_flat_ite {α : Type} {k : ℕ} (c : Fin k → Prop) [DecidablePred c] (x : Fin k → α) :
    ((List.finRange k).flatMap fun i => if c i then [x i] else []).length ≤ k := by
  refine (length_flatMap_finRange_le _ 1 fun i => ?_).trans_eq (mul_one k)
  split_ifs <;> simp

lemma len_flat2 {α : Type} {k l : ℕ} (c : Fin k → Fin l → Prop) [∀ i j, Decidable (c i j)]
    (x : Fin k → Fin l → α) :
    ((List.finRange k).flatMap fun i => (List.finRange l).flatMap fun j =>
      if c i j then [x i j] else []).length ≤ k * l :=
  length_flatMap_finRange_le _ l fun i => len_flat_ite (c i) (x i)

/-- A common size bound. -/
def sz (n m : ℕ) : ℕ := (n + n + n) * (n + n + n) + 2 * (n + n + n) + (n + n) + (n + 1) + m + 3

lemma len_qC : (qC P inp).length ≤ sz n m := by
  unfold qC sz
  rw [List.length_append]
  have h1 := len_flat2 (k := n + n) (l := n + n + n) (fun k j => Ui P.U (hi k) j = 1)
    (fun k j => (COp.cnot (rW (inp j)) (rin k) : COp (Wr A)))
  have h2 := len_flat_ite (k := n + n) (fun k => P.y k = 1)
    (fun k => (COp.x (rin k) : COp (Wr A)))
  have h3 : (n + n) * (n + n + n) ≤ (n + n + n) * (n + n + n) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

lemma len_sC : (sC P inp ++ sChain).length ≤ sz n m := by
  unfold sC sChain sz
  rw [List.length_append, List.length_append, List.length_append, chain_length, List.length_map,
    List.length_finRange]
  have h1 := len_flat2 (k := n + n + n) (l := n + n + n) (fun i j => Um P.U j i = 1)
    (fun i j => (COp.cnot (rW (inp j)) (rc i) : COp (Wr A)))
  have h2 := len_flat_ite (k := n + n + n) (fun i => ((Um P.U)ᵀ *ᵥ P.u) i = 1)
    (fun i => (COp.x (rc i) : COp (Wr A)))
  omega

lemma len_qFull (D : List (COp (Wr A))) (hD : D.length ≤ m + 2) :
    (qFull P inp D).length ≤ 15 * sz n m := by
  unfold qFull
  simp only [List.length_append, List.length_singleton]
  have h1 := len_qC P inp
  have h2 := len_cl (a := n + n) (b := m + 1) (qC P inp)
  have h3 := len_cl (a := n + n) (b := m + 1) (qC P inp).reverse
  have h4 := len_cl (a := n + n) (b := m + 1) D
  rw [List.length_reverse] at h3
  have h5 : m + 3 ≤ sz n m := by unfold sz; omega
  omega

lemma len_tr (g : Gate A.W GOrc (gInLen (n + n + n)) (gOutLen m m)) :
    (tr P g).length ≤ 15 * sz n m := by
  have h5 : m + 3 ≤ sz n m := by unfold sz; omega
  cases g with
  | one c U => simp only [tr, List.length_singleton]; omega
  | two c d U => simp only [tr, List.length_singleton]; omega
  | query o inp out =>
    cases o with
    | memT => exact len_qFull P inp _ (by simp [tD])
    | memS =>
      refine (len_cl _).trans ?_
      have h1 := len_sC P inp
      unfold sFull
      simp only [List.length_append, List.length_reverse, sD, List.length_singleton] at h1 ⊢
      omega
    | stage0 =>
      exact len_qFull P inp _ (by
        show (oD (m := m) out).length ≤ m + 2
        simp only [oD, List.length_map, List.length_finRange]
        omega)
    | stage1 => exact Nat.zero_le _

lemma len_alg (L : GCirc A.W (n + n + n) m m) :
    (alg P vin L).length ≤ 40 * sz n m + L.length * (15 * sz n m) := by
  have h1 : (L.flatMap (tr P)).length ≤ L.length * (15 * sz n m) := by
    induction L with
    | nil => simp
    | cons g L ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, add_comm]
      exact add_le_add ih (len_tr P g)
  have h2 : (prep P vin).length ≤ 40 * sz n m := by
    unfold prep hPrep zL
    simp only [List.length_append, List.length_map, List.length_finRange]
    have a1 := len_cl (a := n + n) (b := m + 1) (c1 P vin)
    have a2 := len_cl (a := n + n) (b := m + 1) (c2 P vin)
    have a3 := len_cl (a := n + n) (b := m + 1) (xL P vin)
    have b1 : (c1 P vin).length ≤ (n + n + n) * (n + n + n) := by
      unfold c1
      exact length_flatMap_finRange_le _ (n + n + n) fun i => len_flat_ite _ _
    have b2 : (c2 P vin).length ≤ (n + n + n) * (n + n + n) := by
      unfold c2
      exact length_flatMap_finRange_le _ (n + n + n) fun i => len_flat_ite _ _
    have b3 : (xL P vin).length ≤ n + n + n :=
      len_flat_ite (k := n + n + n) (fun i => wvec P i = 1)
        (fun i => (COp.x (rW (vin i)) : COp (Wr A)))
    have b4 := len_flat_ite (k := n + n + n) (fun i => P.u i = 1)
      (fun i => (Gate.one (rW (vin i)) uZ : QG (n := n) (m := m) A))
    have : (n + n + n) * (n + n + n) + 2 * (n + n + n) + n + 3 ≤ sz n m := by unfold sz; omega
    omega
  unfold alg
  rw [List.length_append]
  omega

end QubitTracking.Dev.Q713L
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713F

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

lemma gate_mat_local (orc : OracleAssign κ inLen outLen) (g : Gate ι κ inLen outLen)
    (f f' : Bits ι) (hM : g.mat orc f f' ≠ 0) (i : ι) (hi : ¬ g.Touches i) : f i = f' i := by
  cases g with
  | one c U =>
    simp only [Gate.mat, onWires] at hM
    split_ifs at hM with h
    · exact h i (fun _ e => hi e.symm)
    · exact absurd rfl hM
  | two c₁ c₂ U =>
    simp only [Gate.mat, onWires] at hM
    split_ifs at hM with h
    · refine h i (fun j e => hi ?_)
      fin_cases j <;> simp [pairWires] at e
      · exact Or.inl e.symm
      · exact Or.inr e.symm
    · exact absurd rfl hM
  | query k inp out =>
    simp only [Gate.mat, queryMat] at hM
    split_ifs at hM with h
    · exact h.1 i (fun j e => hi (Or.inr ⟨j, e⟩))
    · exact absurd rfl hM

section Keeps

variable {α β : Type*} [Fintype α] [DecidableEq α] (K : α → β)

end Keeps

/-! ### Circuits that act as permutations of the basis -/

end Generic

/-! ### Column spans -/


end QubitTracking.Dev.Q713F
end

section
/-! The off-coset leaf: subspace hiding (Lemma 5.1) and a counting bound. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713L

open QubitTracking.Dev.Q713D QubitTracking.Dev.Q713H QubitTracking.Dev.F45
open PPADSIS.SubexpSIS

/-! ### transitivity of linear automorphisms -/

lemma exists_equiv_map {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (T T' : Submodule (ZMod 2) V)
    (h : Module.finrank (ZMod 2) T = Module.finrank (ZMod 2) T') :
    ∃ e : V ≃ₗ[ZMod 2] V, T.map e.toLinearMap = T' := by
  obtain ⟨C, hC⟩ := T.exists_isCompl
  obtain ⟨C', hC'⟩ := T'.exists_isCompl
  have h' : Module.finrank (ZMod 2) C = Module.finrank (ZMod 2) C' := by
    have a := Submodule.finrank_add_eq_of_isCompl hC
    have b := Submodule.finrank_add_eq_of_isCompl hC'
    omega
  set e : V ≃ₗ[ZMod 2] V := (Submodule.prodEquivOfIsCompl T C hC).symm ≪≫ₗ
    ((LinearEquiv.ofFinrankEq T T' h).prodCongr (LinearEquiv.ofFinrankEq C C' h')) ≪≫ₗ
      Submodule.prodEquivOfIsCompl T' C' hC' with he
  refine ⟨e, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have e1 : (Submodule.prodEquivOfIsCompl T C hC).symm x = (⟨x, hx⟩, 0) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left T C hC ⟨x, hx⟩
    show e x ∈ T'
    rw [he]
    simp [e1]
  · rw [LinearEquiv.finrank_map_eq, h]

variable {n m : ℕ}

abbrev Q2 (n : ℕ) : Type := Bits (Fin (n + n))

abbrev Aut (n : ℕ) : Type := Q2 n ≃ₗ[ZMod 2] Q2 n

noncomputable instance instFinAut (n : ℕ) : Fintype (Aut n) := by
  haveI : Finite (Aut n) := Finite.of_injective (fun e : Aut n => (e : Q2 n → Q2 n))
    DFunLike.coe_injective
  exact Fintype.ofFinite _

noncomputable instance instFinSub (n : ℕ) : Fintype (Submodule (ZMod 2) (Q2 n)) := by
  haveI : Finite (Submodule (ZMod 2) (Q2 n)) :=
    Finite.of_injective (fun T : Submodule (ZMod 2) (Q2 n) => (T : Set (Q2 n)))
      SetLike.coe_injective
  exact Fintype.ofFinite _

instance (n : ℕ) : Nonempty (Aut n) := ⟨LinearEquiv.refl _ _⟩

/-- The hidden subspace of the real game, in quotient coordinates. -/
def T0 (n : ℕ) : Submodule (ZMod 2) (Q2 n) where
  carrier := {q | ∀ k : Fin (n + n), n ≤ (k : ℕ) → q k = 0}
  add_mem' := by
    intro a b ha hb k hk
    simp [ha k hk, hb k hk]
  zero_mem' := by
    intro k _
    rfl
  smul_mem' := by
    intro c a ha k hk
    simp [ha k hk]

lemma finrank_T0 : Module.finrank (ZMod 2) (T0 n) = n := by
  have e : T0 n ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun q k => q.1 (Fin.castAdd n k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun a => ⟨Fin.append a 0, fun k hk => by
        revert hk
        refine Fin.addCases (fun i hi => ?_) (fun i _ => ?_) k
        · simp only [Fin.val_castAdd] at hi
          have := i.2
          omega
        · rw [Fin.append_right]
          rfl⟩
      left_inv := fun q => by
        apply Subtype.ext
        funext k
        show Fin.append (fun k => q.1 (Fin.castAdd n k)) 0 k = q.1 k
        refine Fin.addCases (fun i => ?_) (fun i => ?_) k
        · rw [Fin.append_left]
        · rw [Fin.append_right]
          exact (q.2 _ (by simp)).symm
      right_inv := fun a => by
        funext k
        show Fin.append a 0 (Fin.castAdd n k) = a k
        rw [Fin.append_left] }
  rw [e.finrank_eq, Module.finrank_fin_fun]

open Classical in
noncomputable def Phi (n : ℕ) : Finset (Submodule (ZMod 2) (Q2 n)) :=
  Finset.univ.filter fun T => Module.finrank (ZMod 2) T = n

lemma mem_Phi (T : Submodule (ZMod 2) (Q2 n)) : T ∈ Phi n ↔ Module.finrank (ZMod 2) T = n := by
  simp [Phi]

abbrev img (B : Aut n) : Submodule (ZMod 2) (Q2 n) := (T0 n).map B.toLinearMap

lemma img_mem (B : Aut n) : img B ∈ Phi n := by
  rw [mem_Phi, LinearEquiv.finrank_map_eq, finrank_T0]

/-- A uniform automorphism applied to `T0` is a uniform `n`-dimensional subspace. -/
lemma avg_img (g : Submodule (ZMod 2) (Q2 n) → ℂ) :
    (Fintype.card (Aut n) : ℂ)⁻¹ * ∑ B : Aut n, g (img B) =
      ((Phi n).card : ℂ)⁻¹ * ∑ T ∈ Phi n, g T := by
  classical
  set fib : Submodule (ZMod 2) (Q2 n) → Finset (Aut n) :=
    fun T => Finset.univ.filter fun B => img B = T with hfib
  have hconst : ∀ T ∈ Phi n, (fib T).card = (fib (T0 n)).card := by
    intro T hT
    obtain ⟨e, he⟩ := exists_equiv_map (T0 n) T (by rw [finrank_T0, (mem_Phi T).1 hT])
    have key : ∀ B : Aut n, img (B ≪≫ₗ e) = (img B).map e.toLinearMap := by
      intro B
      show (T0 n).map (e.toLinearMap ∘ₗ B.toLinearMap) = _
      rw [Submodule.map_comp]
    symm
    refine Finset.card_bij (fun B _ => B ≪≫ₗ e) (fun B hB => ?_) (fun B _ C _ h => ?_)
      (fun C hC => ?_)
    · simp only [hfib, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
      have : img B = T0 n := hB
      rw [key, this, he]
    · apply LinearEquiv.ext
      intro x
      have := LinearEquiv.congr_fun h x
      exact e.injective this
    · refine ⟨C ≪≫ₗ e.symm, ?_, ?_⟩
      · simp only [hfib, Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
        have h1 : img (C ≪≫ₗ e.symm) = (img C).map e.symm.toLinearMap := by
          show (T0 n).map (e.symm.toLinearMap ∘ₗ C.toLinearMap) = _
          rw [Submodule.map_comp]
        rw [h1, hC, ← he, ← Submodule.map_comp]
        have : e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id := by
          ext x
          simp
        rw [this, Submodule.map_id]
      · apply LinearEquiv.ext
        intro x
        simp
  have hsum : ∀ g : Submodule (ZMod 2) (Q2 n) → ℂ,
      ∑ B : Aut n, g (img B) = (fib (T0 n)).card * ∑ T ∈ Phi n, g T := by
    intro g
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun B : Aut n => img B) (t := Phi n)
      (fun B _ => img_mem B), Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [← hconst T hT]
    rw [Finset.sum_congr rfl (g := fun _ => g T) (fun B hB => by
      rw [(Finset.mem_filter.1 hB).2]), Finset.sum_const, nsmul_eq_mul]
  have hcard := hsum (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at hcard
  have hpos : (Fintype.card (Aut n) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hc0 : ((fib (T0 n)).card : ℂ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hcard
    exact hpos hcard
  rw [hsum, hcard, mul_inv, mul_assoc, ← mul_assoc (((Phi n).card : ℂ)⁻¹), mul_comm (((Phi n).card : ℂ)⁻¹),
    mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]

open Classical in
/-- A fixed nonzero vector lies in a uniform `n`-dimensional subspace with probability at most
`2^{-n}`. -/
lemma count_mem (q : Q2 n) (hq : q ≠ 0) :
    ((Finset.univ.filter fun B : Aut n => q ∈ img B).card : ℝ) ≤
      (Fintype.card (Aut n) : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
  set N : Q2 n → ℕ := fun q => (Finset.univ.filter fun B : Aut n => q ∈ img B).card with hN
  have span1 : ∀ p : Q2 n, p ≠ 0 → Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {p}) = 1 :=
    fun p hp => finrank_span_singleton hp
  have hconst : ∀ p : Q2 n, p ≠ 0 → N p = N q := by
    intro p hp
    obtain ⟨e, he⟩ := exists_equiv_map (Submodule.span (ZMod 2) {q})
      (Submodule.span (ZMod 2) {p}) (by rw [span1 q hq, span1 p hp])
    have heq : e q = p := by
      have h1 : e q ∈ Submodule.span (ZMod 2) {p} := by
        rw [← he]
        exact ⟨q, Submodule.mem_span_singleton_self q, rfl⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
      rcases zmod2_cases c with h | h
      · rw [h, zero_smul] at hc
        exact absurd (e.injective (by rw [← hc, map_zero])) hq
      · rw [h, one_smul] at hc
        exact hc.symm
    have key : ∀ (B : Aut n) (x : Q2 n), e x ∈ img (B ≪≫ₗ e) ↔ x ∈ img B := by
      intro B x
      have : img (B ≪≫ₗ e) = (img B).map e.toLinearMap := by
        show (T0 n).map (e.toLinearMap ∘ₗ B.toLinearMap) = _
        rw [Submodule.map_comp]
      rw [this]
      exact ⟨fun ⟨y, hy, h⟩ => e.injective h ▸ hy, fun h => ⟨x, h, rfl⟩⟩
    symm
    refine Finset.card_bij (fun B _ => B ≪≫ₗ e) (fun B hB => ?_) (fun B _ C _ h => ?_)
      (fun C hC => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
      rw [← heq, key]
      exact hB
    · apply LinearEquiv.ext
      intro x
      exact e.injective (LinearEquiv.congr_fun h x)
    · have hCe : (C ≪≫ₗ e.symm) ≪≫ₗ e = C := by
        apply LinearEquiv.ext
        intro x
        simp
      refine ⟨C ≪≫ₗ e.symm, ?_, hCe⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
      rw [← key (C ≪≫ₗ e.symm) q, hCe, heq]
      exact hC
  -- double counting
  have hB : ∀ B : Aut n,
      (Finset.univ.filter fun p : Q2 n => p ≠ 0 ∧ p ∈ img B).card = 2 ^ n - 1 := by
    intro B
    have e1 : (Finset.univ.filter fun p : Q2 n => p ≠ 0 ∧ p ∈ img B) =
        (Finset.univ.filter fun p : Q2 n => p ∈ img B).erase 0 := by
      ext p
      simp [Finset.mem_erase]
    rw [e1, Finset.card_erase_of_mem (by simp)]
    congr 1
    rw [← Fintype.card_subtype]
    have : Fintype.card (img B) = 2 ^ n := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, (mem_Phi _).1 (img_mem B)]
    rw [← this]
  have hd : ∑ p ∈ Finset.univ.filter (fun p : Q2 n => p ≠ 0), N p =
      Fintype.card (Aut n) * (2 ^ n - 1) := by
    have : ∑ p ∈ Finset.univ.filter (fun p : Q2 n => p ≠ 0), N p =
        ∑ B : Aut n, (Finset.univ.filter fun p : Q2 n => p ≠ 0 ∧ p ∈ img B).card := by
      simp only [hN, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : p ≠ 0
      · simp [h]
      · simp [not_not.1 h]
    rw [this, Finset.sum_congr rfl (fun B _ => hB B), Finset.sum_const, smul_eq_mul,
      Finset.card_univ]
  have hnz : (Finset.univ.filter fun p : Q2 n => p ≠ 0).card = 2 ^ (n + n) - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp [ZMod.card]
  have hL : ∑ p ∈ Finset.univ.filter (fun p : Q2 n => p ≠ 0), N p = (2 ^ (n + n) - 1) * N q := by
    rw [Finset.sum_congr rfl (g := fun _ => N q) (fun p hp => hconst p (Finset.mem_filter.1 hp).2),
      Finset.sum_const, smul_eq_mul, hnz]
  have hmain : (2 ^ (n + n) - 1) * N q = Fintype.card (Aut n) * (2 ^ n - 1) := by rw [← hL, hd]
  have hn1 : 1 ≤ n := by
    by_contra h
    have : n = 0 := by omega
    subst this
    exact hq (funext fun i => i.elim0)
  have hx : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn1
  have hr : ((2 : ℝ) ^ n * 2 ^ n - 1) * (N q : ℝ) = (Fintype.card (Aut n) : ℝ) * (2 ^ n - 1) := by
    have h1 : 1 ≤ 2 ^ (n + n) := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have := congrArg (fun k : ℕ => (k : ℝ)) hmain
    simp only [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one] at this
    rw [pow_add] at this
    exact this
  have hr2 : ((2 : ℝ) ^ n + 1) * (N q : ℝ) = (Fintype.card (Aut n) : ℝ) := by
    have h0 : (2 : ℝ) ^ n - 1 ≠ 0 := by
      intro h
      linarith
    apply mul_right_cancel₀ h0
    rw [← hr]
    ring
  show (N q : ℝ) ≤ _
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have : (0 : ℝ) ≤ N q := Nat.cast_nonneg _
  nlinarith

/-! ### the change of basis `U ↦ U · diag(1, B)` -/

noncomputable def split (n : ℕ) : Bits (Fin (n + n + n)) ≃ₗ[ZMod 2] Bits (Fin n) × Q2 n where
  toFun z := (fun i => z ⟨i, by omega⟩, fun k => z (hi k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := fun i => if h : (i : ℕ) < n then p.1 ⟨i, h⟩ else p.2 ⟨(i : ℕ) - n, by omega⟩
  left_inv z := by
    funext i
    simp only
    split_ifs with h
    · rfl
    · refine congrArg z (Fin.ext ?_)
      simp only [hi]
      omega
  right_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
    · simp only
      rw [dif_pos i.2]
    · have h1 : ¬ ((hi k : Fin (n + n + n)) : ℕ) < n := by simp [hi]
      refine (dif_neg h1).trans (congrArg p.2 (Fin.ext ?_))
      simp [hi]

noncomputable def phi (B : Aut n) : Bits (Fin (n + n + n)) ≃ₗ[ZMod 2] Bits (Fin (n + n + n)) :=
  split n ≪≫ₗ ((LinearEquiv.refl _ _).prodCongr B) ≪≫ₗ (split n).symm

lemma split_phi (B : Aut n) (z) : split n (phi B z) = ((split n z).1, B (split n z).2) := by
  simp [phi]

lemma split_phi_symm (B : Aut n) (z) :
    split n ((phi B).symm z) = ((split n z).1, B.symm (split n z).2) := by
  simp [phi]

noncomputable def Mg (B : Aut n) : GL (Fin (n + n + n)) (ZMod 2) where
  val := LinearMap.toMatrix' (phi B).toLinearMap
  inv := LinearMap.toMatrix' (phi B).symm.toLinearMap
  val_inv := by
    rw [← LinearMap.toMatrix'_comp]
    have : (phi B).toLinearMap ∘ₗ (phi B).symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => (phi B).apply_symm_apply x
    rw [this, LinearMap.toMatrix'_id]
  inv_val := by
    rw [← LinearMap.toMatrix'_comp]
    have : (phi B).symm.toLinearMap ∘ₗ (phi B).toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => (phi B).symm_apply_apply x
    rw [this, LinearMap.toMatrix'_id]

lemma Um_Mg (U : GL (Fin (n + n + n)) (ZMod 2)) (B : Aut n) (z) :
    Um (U * Mg B) *ᵥ z = Um U *ᵥ phi B z := by
  have : Um (U * Mg B) = Um U * LinearMap.toMatrix' (phi B).toLinearMap := rfl
  rw [this, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  rfl

lemma Ui_Mg (U : GL (Fin (n + n + n)) (ZMod 2)) (B : Aut n) (z) :
    Ui (U * Mg B) *ᵥ z = (phi B).symm (Ui U *ᵥ z) := by
  have : Ui (U * Mg B) = LinearMap.toMatrix' (phi B).symm.toLinearMap * Ui U := by
    unfold Ui
    rw [_root_.mul_inv_rev]
    rfl
  rw [this, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  rfl

lemma anchorS_Mg (U : GL (Fin (n + n + n)) (ZMod 2)) (B : Aut n) :
    anchorS n (U * Mg B) = anchorS n U := by
  ext z
  unfold anchorS
  rw [mem_colSpan_iff, mem_colSpan_iff, Ui_Mg]
  set w := Ui U *ᵥ z with hw
  have key : ∀ (v : Bits (Fin (n + n + n))),
      (∀ i : Fin (n + n + n), n ≤ (i : ℕ) → v i = 0) ↔ (split n v).2 = 0 := by
    intro v
    constructor
    · intro h
      funext k
      exact h _ (Nat.le_add_right _ _)
    · intro h i hin
      have := congrFun h ⟨(i : ℕ) - n, by omega⟩
      have e : hi (⟨(i : ℕ) - n, by omega⟩ : Fin (n + n)) = i := Fin.ext (by
        simp only [hi]
        omega)
      rw [← e]
      exact this
  rw [key, key, split_phi_symm]
  simp

lemma anchorU_Mg (U : GL (Fin (n + n + n)) (ZMod 2)) (B : Aut n) (u' : Bits (Fin n)) :
    anchorU n n n (U * Mg B) u' = anchorU n n n U u' := by
  have e : ∀ V : GL (Fin (n + n + n)) (ZMod 2),
      anchorU n n n V u' = (Ui V)ᵀ *ᵥ blk (ne := n) (ns := n) u' 0 0 := fun V => rfl
  rw [e, e]
  have : Ui (U * Mg B) = LinearMap.toMatrix' (phi B).symm.toLinearMap * Ui U := by
    unfold Ui
    rw [_root_.mul_inv_rev]
    rfl
  rw [this, transpose_mul, ← mulVec_mulVec]
  congr 1
  set b : Bits (Fin (n + n + n)) := blk (ne := n) (ns := n) u' 0 0 with hb
  have hb0 : ∀ i : Fin (n + n + n), n ≤ (i : ℕ) → b i = 0 := by
    intro i hin
    rw [hb]
    unfold blk
    rw [dif_neg (by omega)]
    split_ifs <;> rfl
  funext j
  rw [mulVec_transpose]
  show ∑ i, b i * LinearMap.toMatrix' (phi B).symm.toLinearMap i j = b j
  have hM : ∀ i : Fin (n + n + n), (i : ℕ) < n →
      LinearMap.toMatrix' (phi B).symm.toLinearMap i j = if i = j then 1 else 0 := by
    intro i hin
    rw [LinearMap.toMatrix'_apply]
    exact (congrFun (congrArg Prod.fst (split_phi_symm B (Pi.single j 1))) ⟨i, hin⟩).trans
      (Pi.single_apply j 1 i)
  rw [Finset.sum_congr rfl (g := fun i => b i * if i = j then 1 else 0)]
  · simp
  · intro i _
    by_cases hin : (i : ℕ) < n
    · rw [hM i hin]
    · rw [hb0 i (by omega), zero_mul, zero_mul]

/-- The substitution `(U, y) ↦ (U·diag(1,B), B⁻¹y)` on the parameters. -/
noncomputable def move (B : Aut n) (P : Par n m) : Par n m :=
  ⟨P.U * Mg B, P.u, B.symm P.y, P.b⟩

lemma low_move (B : Aut n) (P : Par n m) (z) : low (move B P) z = B.symm (low P z) := by
  have : ∀ Q : Par n m, low Q z = (split n (Ui Q.U *ᵥ z)).2 := fun _ => rfl
  rw [this, this]
  show (split n (Ui (P.U * Mg B) *ᵥ z)).2 = _
  rw [Ui_Mg, split_phi_symm]

lemma mem_img (B : Aut n) (q : Q2 n) : q ∈ img B ↔ B.symm q ∈ T0 n :=
  Submodule.mem_map_equiv (T0 n)

lemma low_move_mem (B : Aut n) (P : Par n m) (z) :
    (low (move B P) z - (move B P).y ∈ T0 n) ↔ low P z - P.y ∈ img B := by
  rw [low_move, mem_img, map_sub]
  rfl

lemma low_move_zero (B : Aut n) (P : Par n m) (z) :
    (low (move B P) z - (move B P).y = 0) ↔ low P z - P.y = 0 := by
  rw [low_move]
  show B.symm (low P z) - B.symm P.y = 0 ↔ _
  rw [← map_sub, LinearEquiv.map_eq_zero_iff]

lemma orcT_move (B : Aut n) (P : Par n m) :
    orcT (move B P) (T0 n) = orcT P (img B) := by
  classical
  funext o
  cases o with
  | memT =>
    funext z _
    show (if low (move B P) z - (move B P).y ∈ T0 n then (1 : ZMod 2) else 0) =
      if low P z - P.y ∈ img B then 1 else 0
    exact if_congr (low_move_mem B P z) rfl rfl
  | memS =>
    funext z _
    show (if z - P.u ∈ perp (anchorS n (P.U * Mg B)) then (1 : ZMod 2) else 0) =
      if z - P.u ∈ perp (anchorS n P.U) then 1 else 0
    rw [anchorS_Mg]
  | stage0 =>
    funext z
    show encOpt (if low (move B P) z - (move B P).y ∈ T0 n then some P.b else none) =
      encOpt (if low P z - P.y ∈ img B then some P.b else none)
    exact congrArg encOpt (if_congr (low_move_mem B P z) rfl rfl)
  | stage1 => rfl

lemma wvec_move (B : Aut n) (P : Par n m) : wvec (move B P) = wvec P := by
  have e : ∀ y : Q2 n, (fun i : Fin (n + n + n) =>
      if h : n ≤ (i : ℕ) then y ⟨(i : ℕ) - n, by omega⟩ else 0) = (split n).symm (0, y) := by
    intro y
    funext i
    show _ = if h : (i : ℕ) < n then (0 : Bits (Fin n)) ⟨i, h⟩ else y ⟨(i : ℕ) - n, by omega⟩
    by_cases h : (i : ℕ) < n
    · rw [dif_pos h, dif_neg (by omega)]
      rfl
    · rw [dif_neg h, dif_pos (by omega)]
  unfold wvec
  show Um (P.U * Mg B) *ᵥ _ = _
  rw [e, e, Um_Mg]
  congr 1
  show phi B ((split n).symm (0, B.symm P.y)) = (split n).symm (0, P.y)
  apply (split n).injective
  rw [split_phi]
  simp

lemma coset_move {A : MSAdv n n m m} (vin : Fin (n + n + n) → A.W) (B : Aut n) (P : Par n m) :
    coset (move B P) vin = coset P vin := by
  classical
  unfold coset
  rw [wvec_move]
  funext f
  refine congrArg (· * _) (if_congr ?_ rfl rfl)
  show _ ∈ anchorS n (P.U * Mg B) ↔ _
  rw [anchorS_Mg]

/-! ### the quantity -/

variable {A : MSAdv n n m m} (vin : Fin (n + n + n) → A.W) (inp : Fin (n + n + n) → A.W)
  (L : GCirc A.W (n + n + n) m m)

noncomputable def psi (P : Par n m) (T : Submodule (ZMod 2) (Q2 n)) : Bits A.W → ℂ :=
  circMat (orcT P T) L *ᵥ coset P vin

def Ev (P : Par n m) (T : Submodule (ZMod 2) (Q2 n)) (w : Bits A.W) : Prop :=
  low P (w ∘ inp) - P.y ∈ T ∧ low P (w ∘ inp) - P.y ≠ 0

open Classical in
noncomputable def F (P : Par n m) (T : Submodule (ZMod 2) (Q2 n)) : ℝ :=
  ∑ w : Bits A.W, if Ev inp P T w then Complex.normSq (psi vin L P T w) else 0

lemma F_move (B : Aut n) (P : Par n m) :
    F vin inp L (move B P) (T0 n) = F vin inp L P (img B) := by
  classical
  unfold F
  refine Finset.sum_congr rfl fun w _ => ?_
  have h1 : psi vin L (move B P) (T0 n) = psi vin L P (img B) := by
    unfold psi
    rw [orcT_move, coset_move]
  have h2 : Ev inp (move B P) (T0 n) w ↔ Ev inp P (img B) w := by
    unfold Ev
    exact and_congr (low_move_mem B P _) (not_congr (low_move_zero B P _))
  rw [h1]
  exact if_congr h2 rfl rfl

/-! ### the algorithm as a `QueryAlg` -/

variable (A) in
abbrev kk : ℕ := Fintype.card (A.W ⊕ Aux n m)

variable (A) in
noncomputable def rho : Wr (n := n) (m := m) A ≃ Fin (n + n) ⊕ Fin (kk A) :=
  Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin (A.W ⊕ Aux n m))

noncomputable def qa (P : Par n m) : QueryAlg (n + n) (kk A) m :=
  ⟨(alg P vin L).map (Gate.map (rho A))⟩

lemma clean_sum (H : Bits A.W → ℂ) :
    (∑ f : Bits (Wr (n := n) (m := m) A), open Classical in
      if clean f then H (f ∘ rW) else 0) = ∑ w, H w := by
  classical
  symm
  refine Fintype.sum_of_injective
    (fun w : Bits A.W => (Sum.elim 0 (Sum.elim w 0) : Bits (Wr (n := n) (m := m) A)))
    (fun a b h => funext fun x => congrFun h (rW x)) _ _ (fun f hf => ?_) (fun w => ?_)
  · rw [if_neg]
    intro hc
    apply hf
    refine ⟨f ∘ rW, funext fun x => ?_⟩
    rcases x with k | w | a
    · exact (hc.1 k).symm
    · rfl
    · exact (hc.2 a).symm
  · rw [if_pos]
    · rfl
    · exact ⟨fun _ => rfl, fun _ => rfl⟩

lemma inner_G (a b : Bits A.W → ℂ) :
    inner' (G (n := n) (m := m) a) (G b) = inner' a b := by
  classical
  unfold inner'
  rw [← clean_sum (n := n) (m := m) (fun w => star (a w) * b w)]
  refine Finset.sum_congr rfl fun f _ => ?_
  unfold G
  split_ifs <;> simp

variable (A) in
open Classical in
noncomputable def delta0 : Bits (Wr (n := n) (m := m) A) → ℂ := fun f => if f = 0 then 1 else 0

lemma sub_bot (z : Bits (Fin (n + n))) :
    subspaceState (⊥ : Submodule (ZMod 2) (Bits (Fin (n + n)))) z =
      open Classical in if z = 0 then 1 else 0 := by
  classical
  unfold subspaceState
  have : Nat.card (⊥ : Submodule (ZMod 2) (Bits (Fin (n + n)))) = 1 := by
    haveI : Unique (⊥ : Submodule (ZMod 2) (Bits (Fin (n + n)))) := Submodule.uniqueBot
    exact Nat.card_unique
  rw [this]
  refine if_congr (Submodule.mem_bot _) ?_ rfl
  simp

lemma run_eq (P : Par n m) (T : Submodule (ZMod 2) (Q2 n))
    (O : Bits (Fin (n + n)) → Option (Bits (Fin m)))
    (hO : (fun (_ : Unit) q => encOpt (O q)) = theO P T) (g) :
    (qa vin L P).run O (subspaceState ⊥) g =
      (circMat (theO P T) (alg P vin L) *ᵥ delta0 A) (g ∘ rho A) := by
  classical
  unfold QueryAlg.run qa
  have hin : (fun f : Bits (Fin (n + n) ⊕ Fin (kk A)) =>
      subspaceState (⊥ : Submodule (ZMod 2) (Bits (Fin (n + n)))) (fun j => f (Sum.inl j)) *
        (if ∀ j, f (Sum.inr j) = 0 then 1 else 0)) = fun f => if f = 0 then 1 else 0 := by
    funext f
    rw [sub_bot]
    have : f = 0 ↔ (fun j => f (Sum.inl j)) = 0 ∧ ∀ j, f (Sum.inr j) = 0 := by
      constructor
      · rintro rfl
        exact ⟨rfl, fun _ => rfl⟩
      · rintro ⟨h1, h2⟩
        funext x
        rcases x with x | x
        · exact congrFun h1 x
        · exact h2 x
    by_cases h1 : (fun j => f (Sum.inl j)) = 0
    · by_cases h2 : ∀ j, f (Sum.inr j) = 0
      · rw [if_pos h1, if_pos h2, if_pos (this.2 ⟨h1, h2⟩), mul_one]
      · rw [if_neg h2, mul_zero, if_neg (fun h => h2 (this.1 h).2)]
    · rw [if_neg h1, zero_mul, if_neg (fun h => h1 (this.1 h).1)]
  rw [hin]
  show (circMat (fun _ q => encOpt (O q)) ((alg P vin L).map (Gate.map (rho A))) *ᵥ _) g = _
  rw [hO, circMat_map (rho A).injective, lift_mulVec (rho A).injective]
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  have : ext' (rho A) y g = y ∘ (rho A).symm := by
    funext x
    have := ext'_at (rho A).injective y g ((rho A).symm x)
    rw [Equiv.apply_symm_apply] at this
    exact this
  unfold delta0
  rw [this]
  refine if_congr ?_ rfl rfl
  constructor
  · intro h
    funext x
    have := congrFun h (rho A x)
    simpa using this
  · intro h
    rw [h]
    rfl

lemma run_G (P : Par n m) (T : Submodule (ZMod 2) (Q2 n)) (hv : Function.Injective vin)
    (hL : ∀ g ∈ L, g.WellFormed ∧ ¬ g.Queries .stage1)
    (O : Bits (Fin (n + n)) → Option (Bits (Fin m)))
    (hO : (fun (_ : Unit) q => encOpt (O q)) = theO P T) (g) :
    (qa vin L P).run O (subspaceState ⊥) g = G (psi vin L P T) (g ∘ rho A) := by
  rw [run_eq vin L P T O hO]
  exact congrFun (circ_alg P T vin hv L hL) _

lemma inner_run (P : Par n m) (T T' : Submodule (ZMod 2) (Q2 n)) (hv : Function.Injective vin)
    (hL : ∀ g ∈ L, g.WellFormed ∧ ¬ g.Queries .stage1)
    (O O' : Bits (Fin (n + n)) → Option (Bits (Fin m)))
    (hO : (fun (_ : Unit) q => encOpt (O q)) = theO P T)
    (hO' : (fun (_ : Unit) q => encOpt (O' q)) = theO P T') :
    inner' ((qa vin L P).run O (subspaceState ⊥)) ((qa vin L P).run O' (subspaceState ⊥)) =
      inner' (psi vin L P T) (psi vin L P T') := by
  rw [← inner_G (n := n) (m := m)]
  unfold inner'
  refine Fintype.sum_equiv (Equiv.arrowCongr (rho A).symm (Equiv.refl (ZMod 2))) _ _ fun g => ?_
  rw [run_G vin L P T hv hL O hO, run_G vin L P T' hv hL O' hO']
  rfl

lemma psi_unit (P : Par n m) (T : Submodule (ZMod 2) (Q2 n)) (hv : Function.Injective vin)
    (hL : ∀ g ∈ L, g.WellFormed ∧ ¬ g.Queries .stage1) :
    inner' (psi vin L P T) (psi vin L P T) = 1 := by
  classical
  rw [← inner_G (n := n) (m := m), psi, ← circ_alg P T vin hv L hL]
  have hU : circMat (theO P T) (alg P vin L) ∈
      Matrix.unitaryGroup (Bits (Wr (n := n) (m := m) A)) ℂ := by
    have : ∀ gs : List (QG (n := n) (m := m) A), (∀ g ∈ gs, g.WellFormed) →
        circMat (theO P T) gs ∈ Matrix.unitaryGroup (Bits (Wr (n := n) (m := m) A)) ℂ := by
      intro gs
      induction gs with
      | nil =>
        intro _
        rw [circMat_nil]
        exact one_mem _
      | cons g gs ih =>
        intro h
        rw [circMat_cons]
        exact mul_mem (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
          (QubitTracking.Dev.Q713F.gate_mat_unitary _ g (h g (by simp)))
    exact this _ (wf_alg P vin L fun g hg => (hL g hg).1)
  have hM := Matrix.mem_unitaryGroup_iff'.1 hU
  have e : ∀ v : Bits (Wr (n := n) (m := m) A) → ℂ, inner' v v = star v ⬝ᵥ v := fun v => rfl
  show inner' (circMat (theO P T) (alg P vin L) *ᵥ delta0 A)
    (circMat (theO P T) (alg P vin L) *ᵥ delta0 A) = 1
  rw [e, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← star_eq_conjTranspose, hM, Matrix.vecMul_one]
  unfold delta0 dotProduct
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    exact mul_eq_zero_of_right _ (if_neg hb)
  · simp

/-! ### the bound for one parameter -/

/-- The overlap `⟨φ_S|φ_T⟩` of Lemma 5.1. -/
noncomputable def ov (P : Par n m) : ℂ :=
  (Fintype.card (Aut n) : ℂ)⁻¹ * ∑ B : Aut n, inner' (psi vin L P ⊥) (psi vin L P (img B))

noncomputable def gap (P : Par n m) : ℝ := 1 - Complex.normSq (ov vin L P)

lemma normSq_le_two (a b : ℂ) :
    Complex.normSq a ≤ 2 * Complex.normSq b + 2 * Complex.normSq (a - b) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  nlinarith [sq_nonneg (a.re - 2 * b.re), sq_nonneg (a.im - 2 * b.im)]

lemma normSq_diff {β : Type*} [Fintype β] (a b : β → ℂ) (e : ℂ) (he : Complex.normSq e = 1)
    (ha : inner' a a = 1) (hb : inner' b b = 1) :
    ∑ x, Complex.normSq (a x - e * b x) = 2 - 2 * (star e * inner' b a).re := by
  have h1 : ∀ v : β → ℂ, inner' v v = 1 → ∑ x, Complex.normSq (v x) = 1 := by
    intro v hv
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one, ← hv]
    unfold inner'
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]
    rfl
  have h2 : ∀ x, Complex.normSq (a x - e * b x) =
      Complex.normSq (a x) + Complex.normSq (b x) - 2 * (star e * (star (b x) * a x)).re := by
    intro x
    rw [Complex.normSq_sub, Complex.normSq_mul, he, one_mul, map_mul]
    show _ - 2 * (a x * ((starRingEnd ℂ) e * (starRingEnd ℂ) (b x))).re =
      _ - 2 * ((starRingEnd ℂ) e * ((starRingEnd ℂ) (b x) * a x)).re
    congr 3
    ring
  simp only [h2]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h1 a ha, h1 b hb, ← Finset.mul_sum,
    ← Complex.re_sum, ← Finset.mul_sum]
  unfold inner'
  ring

open Classical in
lemma bound (P : Par n m) (hv : Function.Injective vin)
    (hL : ∀ g ∈ L, g.WellFormed ∧ ¬ g.Queries .stage1) :
    ∑ B : Aut n, F vin inp L P (img B) ≤
      Fintype.card (Aut n) * (2 * ((2 : ℝ) ^ n)⁻¹ + 4 * gap vin L P) := by
  set N : ℝ := (Fintype.card (Aut n) : ℝ) with hN
  have hN0 : 0 < N := by
    rw [hN]
    exact_mod_cast Fintype.card_pos
  set c := ov vin L P with hc
  obtain ⟨e, he1, he2⟩ : ∃ e : ℂ, Complex.normSq e = 1 ∧ star e * c = (‖c‖ : ℂ) := by
    by_cases h : c = 0
    · exact ⟨1, by simp, by simp [h]⟩
    · have hn : (‖c‖ : ℂ) ≠ 0 := by
        simpa using h
      refine ⟨c / ‖c‖, ?_, ?_⟩
      · rw [Complex.normSq_div, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
          ← pow_two, div_self]
        exact pow_ne_zero _ (norm_ne_zero_iff.2 h)
      · rw [star_div₀]
        have : star ((‖c‖ : ℂ)) = (‖c‖ : ℂ) := Complex.conj_ofReal _
        rw [this, div_mul_eq_mul_div, div_eq_iff hn]
        have := Complex.conj_mul' c
        rw [show star c = (starRingEnd ℂ) c from rfl, this]
        ring
  set p0 := psi vin L P ⊥ with hp0
  have hu0 : inner' p0 p0 = 1 := psi_unit vin L P ⊥ hv hL
  -- the distance to the hidden-point run
  have hD : ∑ B : Aut n, ∑ w, Complex.normSq (psi vin L P (img B) w - e * p0 w) =
      N * (2 - 2 * ‖c‖) := by
    have : ∀ B : Aut n, ∑ w, Complex.normSq (psi vin L P (img B) w - e * p0 w) =
        2 - 2 * (star e * inner' p0 (psi vin L P (img B))).re := fun B =>
      normSq_diff _ _ e he1 (psi_unit vin L P _ hv hL) hu0
    rw [Finset.sum_congr rfl fun B _ => this B, Finset.sum_sub_distrib, Finset.sum_const,
      ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum]
    have h1 : ∑ B : Aut n, inner' p0 (psi vin L P (img B)) = (N : ℂ) * c := by
      rw [hc]
      unfold ov
      rw [← hp0, hN]
      have : (Fintype.card (Aut n) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      push_cast
      rw [← mul_assoc, mul_inv_cancel₀ this, one_mul]
    rw [h1, ← mul_assoc, mul_comm (star e), mul_assoc, he2, ← Complex.ofReal_mul,
      Complex.ofReal_re, nsmul_eq_mul, Finset.card_univ, ← hN]
    ring
  have hc1 : ‖c‖ ≤ 1 := by
    have h0 : (0 : ℝ) ≤ N * (2 - 2 * ‖c‖) := by
      rw [← hD]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have := nonneg_of_mul_nonneg_right h0 hN0
    linarith
  have hgap : gap vin L P = 1 - ‖c‖ ^ 2 := by
    unfold gap
    rw [← hc, Complex.normSq_eq_norm_sq]
  -- the hidden-point run is independent of the subspace
  have hI : ∑ B : Aut n, ∑ w : Bits A.W,
      (if Ev inp P (img B) w then Complex.normSq (p0 w) else 0) ≤ N * ((2 : ℝ) ^ n)⁻¹ := by
    rw [Finset.sum_comm]
    have hw : ∀ w : Bits A.W, ∑ B : Aut n,
        (if Ev inp P (img B) w then Complex.normSq (p0 w) else 0) ≤
        Complex.normSq (p0 w) * (N * ((2 : ℝ) ^ n)⁻¹) := by
      intro w
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Complex.normSq_nonneg _)
      by_cases hq : low P (w ∘ inp) - P.y = 0
      · have : (Finset.univ.filter fun B : Aut n => Ev inp P (img B) w) = ∅ :=
          Finset.filter_eq_empty_iff.2 fun B _ h => h.2 hq
        rw [this, Finset.card_empty, Nat.cast_zero]
        positivity
      · refine le_trans ?_ (count_mem _ hq)
        refine Nat.cast_le.2 (Finset.card_le_card fun B hB => ?_)
        rw [Finset.mem_filter] at hB ⊢
        exact ⟨hB.1, hB.2.1⟩
    refine (Finset.sum_le_sum fun w _ => hw w).trans_eq ?_
    rw [← Finset.sum_mul]
    have : ∑ w, Complex.normSq (p0 w) = 1 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_sum, Complex.ofReal_one, ← hu0]
      unfold inner'
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.normSq_eq_conj_mul_self]
      rfl
    rw [this, one_mul]
  have hpt : ∀ B : Aut n, F vin inp L P (img B) ≤
      2 * (∑ w : Bits A.W, if Ev inp P (img B) w then Complex.normSq (p0 w) else 0) +
        2 * ∑ w, Complex.normSq (psi vin L P (img B) w - e * p0 w) := by
    intro B
    unfold F
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs
    · refine (normSq_le_two _ (e * p0 w)).trans_eq ?_
      rw [Complex.normSq_mul, he1, one_mul]
    · have := Complex.normSq_nonneg (psi vin L P (img B) w - e * p0 w)
      linarith
  refine (Finset.sum_le_sum fun B _ => hpt B).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hD, hgap]
  have h2 : 2 - 2 * ‖c‖ ≤ 2 * (1 - ‖c‖ ^ 2) := by
    have := norm_nonneg c
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 hN0.le
  nlinarith

lemma gap_le_one (P : Par n m) : gap vin L P ≤ 1 := by
  unfold gap
  have := Complex.normSq_nonneg (ov vin L P)
  linarith

lemma gap_nonneg (P : Par n m) (hv : Function.Injective vin)
    (hL : ∀ g ∈ L, g.WellFormed ∧ ¬ g.Queries .stage1) : 0 ≤ gap vin L P := by
  -- from the bound: an empty event makes the left side vanish
  have hN0 : (0 : ℝ) < Fintype.card (Aut n) := by exact_mod_cast Fintype.card_pos
  have hov : ‖ov vin L P‖ ≤ 1 := by
    have h1 : ∀ B : Aut n, ‖inner' (psi vin L P ⊥) (psi vin L P (img B))‖ ≤ 1 := by
      intro B
      set a := psi vin L P ⊥ with ha
      set b := psi vin L P (img B) with hb
      have key : ∀ v : Bits A.W → ℂ, inner' v v = 1 →
          ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Bits A.W))‖ = 1 := by
        intro v hv'
        have : inner ℂ (WithLp.toLp 2 v : EuclideanSpace ℂ (Bits A.W)) (WithLp.toLp 2 v) = 1 := by
          rw [PiLp.inner_apply]
          rw [← hv']
          unfold inner'
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [RCLike.inner_apply, mul_comm]
          rfl
        rw [inner_self_eq_norm_sq_to_K] at this
        have h2 : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Bits A.W))‖ ^ 2 = 1 := by
          exact Complex.ofReal_injective (by
            rw [Complex.ofReal_pow, Complex.ofReal_one]
            exact this)
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
      have h3 := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 a : EuclideanSpace ℂ (Bits A.W))
        (WithLp.toLp 2 b)
      rw [key a (psi_unit vin L P _ hv hL), key b (psi_unit vin L P _ hv hL), one_mul] at h3
      have h4 : inner ℂ (WithLp.toLp 2 a : EuclideanSpace ℂ (Bits A.W)) (WithLp.toLp 2 b) =
          inner' a b := by
        rw [PiLp.inner_apply]
        unfold inner'
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [RCLike.inner_apply, mul_comm]
        rfl
      rwa [h4] at h3
    unfold ov
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have h2 : ‖∑ B : Aut n, inner' (psi vin L P ⊥) (psi vin L P (img B))‖ ≤
        Fintype.card (Aut n) := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun B _ => h1 B).trans_eq ?_
      simp
    rw [inv_mul_le_iff₀ hN0, mul_one]
    exact h2
  unfold gap
  rw [Complex.normSq_eq_norm_sq]
  have := norm_nonneg (ov vin L P)
  nlinarith

/-! ### matching the real game -/

open Classical in
noncomputable def pw (ω : GSample n n m m) (x : Bits (Fin n)) : Par n m :=
  ⟨ω.1, anchorU n n n ω.1 ω.2.1, Fin.append x ω.2.2.1, ω.2.2.2.2.2.1⟩

lemma low_sub_apply (ω : GSample n n m m) (x : Bits (Fin n)) (z : Bits (Fin (n + n + n)))
    (k : Fin (n + n)) :
    (low (pw ω x) z - (pw ω x).y) k =
      (Ui ω.1 *ᵥ z) (hi k) - Fin.append x ω.2.2.1 k := rfl

lemma wvec_pw (ω : GSample n n m m) (x : Bits (Fin n)) :
    wvec (pw ω x) = Um ω.1 *ᵥ blk (nh := n) (ns := n) 0 x 0 + anchorV n n n ω.1 ω.2.2.1 := by
  have e : anchorV n n n ω.1 ω.2.2.1 =
      Um ω.1 *ᵥ blk (nh := n) (ne := n) 0 0 ω.2.2.1 := rfl
  rw [e, ← Matrix.mulVec_add]
  unfold wvec
  congr 1
  funext i
  rw [Pi.add_apply]
  unfold blk
  by_cases h1 : (i : ℕ) < n
  · rw [dif_neg (by omega), dif_pos h1, dif_pos h1]
    simp
  · rw [dif_pos (by omega), dif_neg h1, dif_neg h1]
    by_cases h2 : (i : ℕ) < n + n
    · rw [dif_pos h2, dif_pos h2]
      simp only [Pi.zero_apply, add_zero]
      have : (⟨(i : ℕ) - n, by omega⟩ : Fin (n + n)) =
          Fin.castAdd n ⟨(i : ℕ) - n, by omega⟩ := rfl
      show Fin.append x ω.2.2.1 _ = _
      rw [this, Fin.append_left]
    · have h3 : (i : ℕ) - n - n < n := by omega
      rw [dif_neg h2, dif_neg h2, dif_pos h3, dif_pos h3]
      have : (⟨(i : ℕ) - n, by omega⟩ : Fin (n + n)) =
          Fin.natAdd n ⟨(i : ℕ) - n - n, h3⟩ := Fin.ext (by
        simp only [Fin.val_natAdd]
        omega)
      show Fin.append x ω.2.2.1 _ = _
      rw [this, Fin.append_right]
      simp

lemma memT_iff (ω : GSample n n m m) (x : Bits (Fin n)) (z : Bits (Fin (n + n + n))) :
    low (pw ω x) z - (pw ω x).y ∈ T0 n ↔
      z - anchorV n n n ω.1 ω.2.2.1 ∈ anchorT n n ω.1 := by
  have hv : Ui ω.1 *ᵥ anchorV n n n ω.1 ω.2.2.1 = blk (nh := n) (ne := n) 0 0 ω.2.2.1 :=
    Ui_mulVec_Um ω.1 _
  have hb : ∀ i : Fin (n + n + n), ∀ h : n + n ≤ (i : ℕ),
      (blk (nh := n) (ne := n) 0 0 ω.2.2.1 : Bits (Fin (n + n + n))) i =
        ω.2.2.1 ⟨(i : ℕ) - n - n, by omega⟩ := by
    intro i h
    unfold blk
    rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  have ha : ∀ k : Fin (n + n), ∀ h : n ≤ (k : ℕ),
      Fin.append x ω.2.2.1 k = ω.2.2.1 ⟨(k : ℕ) - n, by omega⟩ := by
    intro k h
    have : k = Fin.natAdd n ⟨(k : ℕ) - n, by omega⟩ := Fin.ext (by
      simp only [Fin.val_natAdd]
      omega)
    conv_lhs => rw [this]
    rw [Fin.append_right]
  unfold anchorT
  rw [mem_colSpan_iff, Matrix.mulVec_sub, hv]
  constructor
  · intro H i hin
    have hk : n ≤ ((⟨(i : ℕ) - n, by omega⟩ : Fin (n + n)) : ℕ) := by
      show n ≤ (i : ℕ) - n
      omega
    have := H ⟨(i : ℕ) - n, by omega⟩ hk
    rw [low_sub_apply, ha _ hk] at this
    have e : hi (⟨(i : ℕ) - n, by omega⟩ : Fin (n + n)) = i := Fin.ext (by
      simp only [hi]
      omega)
    rw [e] at this
    rw [Pi.sub_apply, hb i hin]
    exact this
  · intro H k hk
    have h2 : n + n ≤ ((hi k : Fin (n + n + n)) : ℕ) := by
      simp only [hi]
      omega
    have := H (hi k) h2
    rw [Pi.sub_apply, hb _ h2] at this
    rw [low_sub_apply, ha k hk]
    have e : (⟨((hi k : Fin (n + n + n)) : ℕ) - n - n, by omega⟩ : Fin n) =
        ⟨(k : ℕ) - n, by omega⟩ := Fin.ext (by
      simp only [hi]
      omega)
    rwa [e] at this

lemma memS_wvec (ω : GSample n n m m) (x : Bits (Fin n)) (z : Bits (Fin (n + n + n))) :
    z - wvec (pw ω x) ∈ anchorS n ω.1 ↔ low (pw ω x) z - (pw ω x).y = 0 := by
  have hw : ∀ k : Fin (n + n), (Ui ω.1 *ᵥ wvec (pw ω x)) (hi k) = Fin.append x ω.2.2.1 k := by
    intro k
    unfold wvec
    show (Ui ω.1 *ᵥ (Um ω.1 *ᵥ _)) (hi k) = _
    rw [Ui_mulVec_Um]
    have h : n ≤ ((hi k : Fin (n + n + n)) : ℕ) := by
      simp [hi]
    rw [dif_pos h]
    show Fin.append x ω.2.2.1 _ = _
    refine congrArg _ (Fin.ext ?_)
    simp [hi]
  unfold anchorS
  rw [mem_colSpan_iff, Matrix.mulVec_sub]
  constructor
  · intro H
    funext k
    have := H (hi k) (by simp [hi])
    rw [Pi.sub_apply, hw] at this
    exact this
  · intro H i hin
    have := congrFun H ⟨(i : ℕ) - n, by omega⟩
    rw [low_sub_apply] at this
    have e : hi (⟨(i : ℕ) - n, by omega⟩ : Fin (n + n)) = i := Fin.ext (by
      simp only [hi]
      omega)
    rw [Pi.sub_apply, ← e, hw]
    exact this

lemma orc_agree (ω : GSample n n m m) (x : Bits (Fin n)) (o : GOrc) (ho : o ≠ .stage1) :
    gOrc .search ω o = orcT (pw ω x) (T0 n) o := by
  classical
  cases o with
  | memT =>
    funext z _
    exact if_congr (memT_iff ω x z).symm rfl rfl
  | memS => rfl
  | stage0 =>
    funext z
    show encOpt (if cosetMem ω.1 ω.2.1 ω.2.2.1 0 z then some ω.2.2.2.2.2.1 else none) =
      encOpt (if low (pw ω x) z - (pw ω x).y ∈ T0 n then some ω.2.2.2.2.2.1 else none)
    refine congrArg encOpt (if_congr ?_ rfl rfl)
    unfold cosetMem
    rw [if_pos rfl]
    exact (memT_iff ω x z).symm
  | stage1 => exact absurd rfl ho

lemma circ_agree {ι : Type} [Fintype ι] [DecidableEq ι]
    (orc orc' : OracleAssign GOrc (gInLen (n + n + n)) (gOutLen m m))
    (h : ∀ o, o ≠ GOrc.stage1 → orc o = orc' o)
    (gs : List (Gate ι GOrc (gInLen (n + n + n)) (gOutLen m m)))
    (hq : ∀ g ∈ gs, ¬ g.Queries .stage1) : circMat orc gs = circMat orc' gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [circMat_cons, circMat_cons, ih fun x hx => hq x (List.mem_cons_of_mem _ hx)]
    congr 1
    have hg := hq g (by simp)
    cases g with
    | one => rfl
    | two => rfl
    | query o inp out =>
      have ho : o ≠ GOrc.stage1 := fun e => hg e
      show queryMat (orc o) inp out = queryMat (orc' o) inp out
      rw [h o ho]

/-- A circuit not touching the wire `a` commutes with the projection on `a = 0`. -/
lemma res_comm {ι : Type} [Fintype ι] [DecidableEq ι]
    (orc : OracleAssign GOrc (gInLen (n + n + n)) (gOutLen m m)) (a : ι)
    (gs : List (Gate ι GOrc (gInLen (n + n + n)) (gOutLen m m)))
    (ha : ∀ g ∈ gs, ¬ g.Touches a) (ψ : Bits ι → ℂ) :
    circMat orc gs *ᵥ (fun f => if f a = 0 then ψ f else 0) =
      fun f => if f a = 0 then (circMat orc gs *ᵥ ψ) f else 0 := by
  induction gs generalizing ψ with
  | nil => simp [circMat_nil]
  | cons g gs ih =>
    have hg : g.mat orc *ᵥ (fun f => if f a = 0 then ψ f else 0) =
        fun f => if f a = 0 then (g.mat orc *ᵥ ψ) f else 0 := by
      funext f
      have loc : ∀ f', g.mat orc f f' ≠ 0 → f a = f' a := fun f' h =>
        QubitTracking.Dev.Q713F.gate_mat_local orc g f f' h a (ha g (by simp))
      simp only [mulVec, dotProduct]
      split_ifs with h
      · refine Finset.sum_congr rfl fun f' _ => ?_
        by_cases h0 : g.mat orc f f' = 0
        · rw [h0, zero_mul, zero_mul]
        · rw [if_pos ((loc f' h0).symm.trans h)]
      · refine Finset.sum_eq_zero fun f' _ => ?_
        by_cases h0 : g.mat orc f f' = 0
        · rw [h0, zero_mul]
        · rw [if_neg (fun e => h ((loc f' h0).trans e)), mul_zero]
    rw [circMat_cons, ← mulVec_mulVec, ← mulVec_mulVec, hg,
      ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))]

lemma gmat_slice (A : MSAdv n n m m) (orc) (gs : GCirc A.W (n + n + n) m m)
    (ψ : Bits (Fin n ⊕ A.W) → ℂ) (x : Bits (Fin n)) (w : Bits A.W) :
    (A.gmat orc gs *ᵥ ψ) (Sum.elim x w) =
      (circMat orc gs *ᵥ fun w' => ψ (Sum.elim x w')) w := by
  unfold MSAdv.gmat
  rw [circMat_map Sum.inr_injective, lift_mulVec Sum.inr_injective]
  simp only [mulVec, dotProduct]
  have e1 : (Sum.elim x w : Bits (Fin n ⊕ A.W)) ∘ Sum.inr = w := rfl
  refine Finset.sum_congr rfl fun y _ => ?_
  have e2 : ext' (Sum.inr : A.W → Fin n ⊕ A.W) y (Sum.elim x w) = Sum.elim x y := by
    funext z
    rcases z with z | z
    · exact ext'_off _ _ _ _ (fun _ h => by cases h)
    · exact ext'_at Sum.inr_injective _ _ z
  rw [e1, e2]

lemma init_slice (A : MSAdv n n m m) (ω : GSample n n m m) (x : Bits (Fin n)) :
    (fun w => A.init ω (Sum.elim x w)) =
      ((Real.sqrt 2 : ℂ) ^ n)⁻¹ • coset (pw ω x) A.vin := by
  classical
  funext w
  rw [Pi.smul_apply, smul_eq_mul]
  unfold MSAdv.init coset
  have hs : (fun j => w (A.vin j)) - Um ω.1 *ᵥ blk (nh := n) (ns := n) 0 x 0 -
      anchorV n n n ω.1 ω.2.2.1 = w ∘ A.vin - wvec (pw ω x) := by
    rw [wvec_pw, sub_add_eq_sub_sub]
    rfl
  have hv : anchorVec n n n ω.1 ω.2.1 ω.2.2.1 (x, fun j => w (A.vin j)) =
      if w ∘ A.vin - wvec (pw ω x) ∈ anchorS n ω.1 then
        ((Real.sqrt 2 : ℂ) ^ (n + n))⁻¹ *
          sgn ((w ∘ A.vin - wvec (pw ω x)) ⬝ᵥ anchorU n n n ω.1 ω.2.1) else 0 := by
    rw [← hs]
    rfl
  have e : anchorVec n n n ω.1 ω.2.1 ω.2.2.1
      (fun j => Sum.elim x w (Sum.inl j), fun j => Sum.elim x w (Sum.inr (A.vin j))) =
      anchorVec n n n ω.1 ω.2.1 ω.2.2.1 (x, fun j => w (A.vin j)) := rfl
  rw [e, hv, ← mul_assoc]
  congr 1
  show (if w ∘ A.vin - wvec (pw ω x) ∈ anchorS n ω.1 then
      ((Real.sqrt 2 : ℂ) ^ (n + n))⁻¹ *
        sgn ((w ∘ A.vin - wvec (pw ω x)) ⬝ᵥ anchorU n n n ω.1 ω.2.1) else 0) =
    ((Real.sqrt 2 : ℂ) ^ n)⁻¹ *
      (if w ∘ A.vin - wvec (pw ω x) ∈ anchorS n ω.1 then
        ((Real.sqrt 2 : ℂ) ^ n)⁻¹ *
          sgn ((w ∘ A.vin - wvec (pw ω x)) ⬝ᵥ anchorU n n n ω.1 ω.2.1) else 0)
  split_ifs
  · rw [pow_add, mul_inv, mul_assoc]
  · rw [mul_zero]

open Classical in
/-- The quantity of the leaf, bounded by the hidden-subspace quantity. -/
lemma real_le (A : MSAdv n n m m) (hv : A.Valid .search) (i : ℕ)
    (inp : Fin (n + n + n) → A.W) (ω : GSample n n m m) :
    (∑ f : Bits (Fin n ⊕ A.W),
      if cosetMem ω.1 ω.2.1 ω.2.2.1 0 (fun j => f (Sum.inr (inp j))) ∧
          (fun j => f (Sum.inr (inp j))) -
              (ω.1 : Matrix (Fin (n + n + n)) (Fin (n + n + n)) (ZMod 2)) *ᵥ
                blk (nh := n) (ns := n) 0 (fun j => f (Sum.inl j)) 0 -
              anchorV n n n ω.1 ω.2.2.1 ∉ anchorS n ω.1
      then Complex.normSq
        ((A.gmat (gOrc .search ω) ((A.g1M 0).take i) *ᵥ A.afterM0 .search ω) f)
      else 0) ≤
    ((2 : ℝ) ^ n)⁻¹ * ∑ x : Bits (Fin n),
      F A.vin inp (A.g0M ++ (A.g1M 0).take i) (pw ω x) (T0 n) := by
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow (Fin n) A.W (ZMod 2)).symm,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  unfold F
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  set f : Bits (Fin n ⊕ A.W) :=
    (Equiv.sumArrowEquivProdArrow (Fin n) A.W (ZMod 2)).symm (x, w) with hf
  have hfe : f = Sum.elim x w := rfl
  have hz : (fun j => f (Sum.inr (inp j))) = w ∘ inp := rfl
  have hx : (fun j => f (Sum.inl j)) = x := rfl
  have hev : (cosetMem ω.1 ω.2.1 ω.2.2.1 0 (w ∘ inp) ∧
      (w ∘ inp) - (ω.1 : Matrix (Fin (n + n + n)) (Fin (n + n + n)) (ZMod 2)) *ᵥ
          blk (nh := n) (ns := n) 0 x 0 - anchorV n n n ω.1 ω.2.2.1 ∉ anchorS n ω.1) ↔
      Ev inp (pw ω x) (T0 n) w := by
    unfold Ev cosetMem
    rw [if_pos rfl]
    refine and_congr (memT_iff ω x _).symm (not_congr ?_)
    rw [sub_sub]
    have : (ω.1 : Matrix (Fin (n + n + n)) (Fin (n + n + n)) (ZMod 2)) *ᵥ
        blk (nh := n) (ns := n) 0 x 0 + anchorV n n n ω.1 ω.2.2.1 = wvec (pw ω x) :=
      (wvec_pw ω x).symm
    rw [this]
    exact memS_wvec ω x _
  rw [hz, hx, if_congr hev rfl rfl]
  split_ifs with h
  swap
  · rw [mul_zero]
  have hc0 := hv.c0M
  have hc1 := hv.c1M 0
  have htake : ∀ g ∈ (A.g1M 0).take i, g ∈ A.g1M 0 := fun g hg => List.mem_of_mem_take hg
  have hq0 : ∀ g ∈ A.g0M, ¬ g.Queries .stage1 := by
    intro g hg h
    rcases hc0.2 g hg _ h with e | e <;> cases e
  have hq1 : ∀ g ∈ (A.g1M 0).take i, ¬ g.Queries .stage1 := fun g hg h =>
    hc1.2 g (htake g hg) _ h rfl
  have hab : ∀ g ∈ (A.g1M 0).take i, ¬ g.Touches A.abortW := by
    intro g hg h
    have := (hc1.1 g (htake g hg)).2 _ h
    exact hv.abort_out (Finset.mem_union_left _ (Finset.mem_union_right _ this))
  have hstate : (A.gmat (gOrc .search ω) ((A.g1M 0).take i) *ᵥ A.afterM0 .search ω) f =
      if w A.abortW = 0 then
        ((Real.sqrt 2 : ℂ) ^ n)⁻¹ *
          psi A.vin (A.g0M ++ (A.g1M 0).take i) (pw ω x) (T0 n) w else 0 := by
    rw [hfe, gmat_slice]
    have e1 : (fun w' => A.afterM0 .search ω (Sum.elim x w')) =
        fun w' => if w' A.abortW = 0 then
          (circMat (gOrc .search ω) A.g0M *ᵥ fun w'' => A.init ω (Sum.elim x w'')) w' else 0 := by
      funext w'
      show (if w' A.abortW = 0 then (A.gmat (gOrc .search ω) A.g0M *ᵥ A.init ω) (Sum.elim x w')
        else 0) = _
      rw [gmat_slice]
    rw [e1, res_comm _ _ _ hab]
    refine if_congr Iff.rfl ?_ rfl
    rw [mulVec_mulVec, ← circMat_append, init_slice, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    unfold psi
    rw [circ_agree (gOrc .search ω) (orcT (pw ω x) (T0 n)) (orc_agree ω x)]
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact hq0 g hg
    · exact hq1 g hg
  rw [hstate]
  have h2 : Complex.normSq (((Real.sqrt 2 : ℂ) ^ n)⁻¹) = ((2 : ℝ) ^ n)⁻¹ := by
    rw [map_inv₀, map_pow, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  split_ifs
  · rw [Complex.normSq_mul, h2]
  · rw [map_zero]
    exact mul_nonneg (by positivity) (Complex.normSq_nonneg _)

/-- The substitution on the samples. -/
noncomputable def moveS (B : Aut n) :
    GSample n n m m × Bits (Fin n) ≃ GSample n n m m × Bits (Fin n) := by
  set pr : (Bits (Fin n) × Bits (Fin n)) ≃ Q2 n := Fin.appendEquiv n n with hpr
  set σ : (Bits (Fin n) × Bits (Fin n)) ≃ (Bits (Fin n) × Bits (Fin n)) :=
    (pr.trans B.symm.toEquiv).trans pr.symm with hσ
  exact
    { toFun := fun p => (⟨p.1.1 * Mg B, p.1.2.1, (σ (p.2, p.1.2.2.1)).2, p.1.2.2.2⟩,
        (σ (p.2, p.1.2.2.1)).1)
      invFun := fun p => (⟨p.1.1 * (Mg B)⁻¹, p.1.2.1, (σ.symm (p.2, p.1.2.2.1)).2, p.1.2.2.2⟩,
        (σ.symm (p.2, p.1.2.2.1)).1)
      left_inv := fun p => by
        obtain ⟨⟨U, u, v, r⟩, x⟩ := p
        simp
      right_inv := fun p => by
        obtain ⟨⟨U, u, v, r⟩, x⟩ := p
        simp }

lemma pw_moveS (B : Aut n) (p : GSample n n m m × Bits (Fin n)) :
    pw (moveS B p).1 (moveS B p).2 = move B (pw p.1 p.2) := by
  obtain ⟨⟨U, u, v, r⟩, x⟩ := p
  have h1 : anchorU n n n (U * Mg B) u = anchorU n n n U u := anchorU_Mg U B u
  have h2 : Fin.append ((Fin.appendEquiv n n).symm (B.symm (Fin.append x v))).1
      ((Fin.appendEquiv n n).symm (B.symm (Fin.append x v))).2 = B.symm (Fin.append x v) :=
    (Fin.appendEquiv n n).apply_symm_apply _
  show (⟨U * Mg B, anchorU n n n (U * Mg B) u, Fin.append _ _, r.2.2.1⟩ : Par n m) =
    ⟨U * Mg B, anchorU n n n U u, B.symm (Fin.append x v), r.2.2.1⟩
  rw [h1]
  congr 1

lemma sym_bound (vin' : Fin (n + n + n) → A.W) (L' : GCirc A.W (n + n + n) m m)
    (hv : Function.Injective vin')
    (hL : ∀ g ∈ L', g.WellFormed ∧ ¬ g.Queries .stage1) (D : ℝ)
    (hD : ∀ P : Par n m, gap vin' L' P ≤ D) :
    ∑ p : GSample n n m m × Bits (Fin n), F vin' inp L' (pw p.1 p.2) (T0 n) ≤
      Fintype.card (GSample n n m m × Bits (Fin n)) * (2 * ((2 : ℝ) ^ n)⁻¹ + 4 * D) := by
  set Z := ∑ p : GSample n n m m × Bits (Fin n), F vin' inp L' (pw p.1 p.2) (T0 n) with hZ
  set N : ℝ := (Fintype.card (Aut n) : ℝ) with hN
  have hN0 : 0 < N := by
    rw [hN]
    exact_mod_cast Fintype.card_pos
  have hB : ∀ B : Aut n,
      ∑ p : GSample n n m m × Bits (Fin n), F vin' inp L' (pw p.1 p.2) (img B) = Z := by
    intro B
    rw [hZ, ← Equiv.sum_comp (moveS B)
      (fun p => F vin' inp L' (pw p.1 p.2) (T0 n))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pw_moveS, F_move]
  have h1 : N * Z = ∑ p : GSample n n m m × Bits (Fin n), ∑ B : Aut n,
      F vin' inp L' (pw p.1 p.2) (img B) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun B _ => hB B, Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ]
  have h2 : N * Z ≤ N * (Fintype.card (GSample n n m m × Bits (Fin n)) *
      (2 * ((2 : ℝ) ^ n)⁻¹ + 4 * D)) := by
    rw [h1]
    refine (Finset.sum_le_sum fun p _ =>
      (bound vin' inp L' (pw p.1 p.2) hv hL).trans (mul_le_mul_of_nonneg_left
        (show _ ≤ 2 * ((2 : ℝ) ^ n)⁻¹ + 4 * D by
          have := hD (pw p.1 p.2)
          linarith) hN0.le)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← hN]
    ring
  exact le_of_mul_le_mul_left h2 hN0

open Classical in
lemma avg_bound (A : MSAdv n n m m) (hv : A.Valid .search) (i : ℕ)
    (inp : Fin (n + n + n) → A.W) (D : ℝ)
    (hL : ∀ g ∈ A.g0M ++ (A.g1M 0).take i, g.WellFormed ∧ ¬ g.Queries .stage1)
    (hD : ∀ P : Par n m, gap A.vin (A.g0M ++ (A.g1M 0).take i) P ≤ D) :
    (avg fun ω : GSample n n m m =>
      ∑ f : Bits (Fin n ⊕ A.W),
        if cosetMem ω.1 ω.2.1 ω.2.2.1 0 (fun j => f (Sum.inr (inp j))) ∧
            (fun j => f (Sum.inr (inp j))) -
                (ω.1 : Matrix (Fin (n + n + n)) (Fin (n + n + n)) (ZMod 2)) *ᵥ
                  blk (nh := n) (ns := n) 0 (fun j => f (Sum.inl j)) 0 -
                anchorV n n n ω.1 ω.2.2.1 ∉ anchorS n ω.1
        then Complex.normSq
          ((A.gmat (gOrc .search ω) ((A.g1M 0).take i) *ᵥ A.afterM0 .search ω) f)
        else 0) ≤ 2 * ((2 : ℝ) ^ n)⁻¹ + 4 * D := by
  haveI : Nonempty (GSample n n m m) := ⟨(1, 0, 0, 0, 0, 0, 0)⟩
  have hpos : (0 : ℝ) < Fintype.card (GSample n n m m) := by exact_mod_cast Fintype.card_pos
  unfold avg
  rw [inv_mul_le_iff₀ hpos]
  refine (Finset.sum_le_sum fun ω _ => real_le A hv i inp ω).trans ?_
  rw [← Finset.mul_sum, ← Fintype.sum_prod_type
    (f := fun p : GSample n n m m × Bits (Fin n) =>
      F A.vin inp (A.g0M ++ (A.g1M 0).take i) (pw p.1 p.2) (T0 n)),
    inv_mul_le_iff₀ (by positivity)]
  refine (sym_bound inp A.vin _ hv.vin_inj hL D hD).trans_eq ?_
  rw [Fintype.card_prod]
  have : Fintype.card (Bits (Fin n)) = 2 ^ n := by simp [ZMod.card]
  rw [this]
  push_cast
  ring

/-! ### negligible functions and polynomial bounds -/

lemma negl_add' {f g : ℕ → ℝ} (hf : Negligible f) (hg : Negligible g) :
    Negligible (fun l => f l + g l) := by
  refine ⟨fun l => add_nonneg (hf.1 l) (hg.1 l), fun c hc => ?_⟩
  obtain ⟨a, ha⟩ := hf.2 (c + 1) (by linarith)
  obtain ⟨b, hb⟩ := hg.2 (c + 1) (by linarith)
  refine ⟨max (max a b) 2, fun l hl => ?_⟩
  have h2 : 2 ≤ l := le_trans (le_max_right _ _) hl
  have h2' : (2 : ℝ) ≤ l := by exact_mod_cast h2
  have hl0 : (0 : ℝ) < l := by linarith
  have e : (l : ℝ) ^ (-(c + 1)) = (l : ℝ) ^ (-c) * (l : ℝ)⁻¹ := by
    rw [neg_add, Real.rpow_add hl0, Real.rpow_neg_one]
  have h3 := ha l (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hl)
  have h4 := hb l (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hl)
  have h5 : (l : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2'
  have h6 : 0 ≤ (l : ℝ) ^ (-c) := Real.rpow_nonneg hl0.le _
  have h7 := mul_le_mul_of_nonneg_left h5 h6
  show f l + g l ≤ (l : ℝ) ^ (-c)
  rw [e] at h3 h4
  linarith

lemma negl_poly' {q : ℕ → ℕ} {f : ℕ → ℝ} (hq : PolyBounded q) (hf : Negligible f) :
    Negligible (fun l => (q l : ℝ) * f l) := by
  obtain ⟨k, hk⟩ := hq
  refine ⟨fun l => mul_nonneg (by positivity) (hf.1 l), fun c hc => ?_⟩
  obtain ⟨a, ha⟩ := hf.2 (c + (k + 1 : ℕ)) (by positivity)
  refine ⟨max (max a (2 ^ k)) 2, fun l hl => ?_⟩
  have h2 : 2 ≤ l := le_trans (le_max_right _ _) hl
  have h2' : (2 : ℝ) ≤ l := by exact_mod_cast h2
  have hl0 : (0 : ℝ) < l := by linarith
  have h3 := ha l (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hl)
  have h4 : 2 ^ k ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hl
  have h5 : q l ≤ l ^ (k + 1) := by
    calc q l ≤ (l + 2) ^ k := hk l
      _ ≤ (2 * l) ^ k := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ k * l ^ k := mul_pow _ _ _
      _ ≤ l * l ^ k := Nat.mul_le_mul_right _ h4
      _ = l ^ (k + 1) := (pow_succ' _ _).symm
  have h6 : (q l : ℝ) ≤ (l : ℝ) ^ (k + 1) := by exact_mod_cast h5
  show (q l : ℝ) * f l ≤ (l : ℝ) ^ (-c)
  refine (mul_le_mul h6 h3 (hf.1 l) (by positivity)).trans_eq ?_
  rw [← Real.rpow_natCast (l : ℝ) (k + 1), ← Real.rpow_add hl0]
  congr 1
  ring

lemma negl_half' : Negligible (fun l => ((2 : ℝ) ^ l)⁻¹) := by
  refine ⟨fun l => by positivity, fun c _ => ?_⟩
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero c (Real.log 2) (Real.log_pos (by norm_num))
  have h' := h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have := h'.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  rw [Filter.eventually_atTop] at this
  obtain ⟨a, ha⟩ := this
  refine ⟨max a 1, fun l hl => ?_⟩
  have h1 : (1 : ℝ) ≤ l := by exact_mod_cast le_trans (le_max_right _ _) hl
  have hl0 : (0 : ℝ) < l := by linarith
  have h2 := ha l (le_trans (le_max_left _ _) hl)
  simp only [Function.comp] at h2
  have e : Real.exp (-Real.log 2 * l) = ((2 : ℝ) ^ l)⁻¹ := by
    rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [e] at h2
  show ((2 : ℝ) ^ l)⁻¹ ≤ (l : ℝ) ^ (-c)
  rw [Real.rpow_neg hl0.le]
  have h3 : 0 < (l : ℝ) ^ c := Real.rpow_pos_of_pos hl0 _
  rw [← one_div ((l : ℝ) ^ c), le_div_iff₀ h3, mul_comm]
  exact h2.le

lemma pb_const (k : ℕ) : PolyBounded (fun _ => k) :=
  ⟨k, fun l => (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by omega) _)⟩

lemma pb_add {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun l => f l + g l) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b + 1, fun l => ?_⟩
  have h1 : f l ≤ (l + 2) ^ (a + b) :=
    (ha l).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : g l ≤ (l + 2) ^ (a + b) :=
    (hb l).trans (Nat.pow_le_pow_right (by omega) (by omega))
  rw [pow_succ]
  refine le_trans (Nat.add_le_add h1 h2) ?_
  rw [← mul_two]
  exact Nat.mul_le_mul_left _ (by omega)

lemma pb_mul {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun l => f l * g l) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun l => by rw [pow_add]; exact Nat.mul_le_mul (ha l) (hb l)⟩

lemma pb_shift {f : ℕ → ℕ} (hf : PolyBounded f) : PolyBounded (fun l => f (l + 1)) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨2 * a, fun l => (ha (l + 1)).trans ?_⟩
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  nlinarith

lemma pb_pred {f : ℕ → ℕ} (hf : PolyBounded f) : PolyBounded (fun l => f (l - 1)) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, fun l => (ha (l - 1)).trans (Nat.pow_le_pow_left (by omega) _)⟩

/-! ### assembly -/

instance : Finite (Par n m) :=
  Finite.of_injective (fun P : Par n m => (P.U, P.u, P.y, P.b)) fun P Q h => by
    cases P
    cases Q
    simp only [Prod.mk.injEq] at h
    obtain ⟨a, b, c, d⟩ := h
    subst a b c d
    rfl

instance : Nonempty (Par n m) := ⟨⟨1, 0, 0, 0⟩⟩

end QubitTracking.Dev.Q713L

namespace QubitTracking

open Dev.Q713L PPADSIS.SubexpSIS

open Classical in
theorem chk_lemma_7_1_offcoset (n m : ℕ → ℕ) (hn : PPADSIS.SubexpSIS.PolyBounded n)
    (hm : PPADSIS.SubexpSIS.PolyBounded m) (hnl : ∀ l, l ≤ n l ∧ l ≤ m l)
    (A : (l : ℕ) → MSAdv (n l) (n l) (m l) (m l)) (hA : MSEfficient A .search) :
    ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
      ∀ (l i : ℕ) (inp : Fin (n l + n l + n l) → (A l).W) (out : Fin (m l + 1) → (A l).W),
        ((A l).g1M 0)[i]? = some (Gate.query GOrc.stage0 inp out) →
        (avg fun ω : GSample (n l) (n l) (m l) (m l) =>
          ∑ f : Bits (Fin (n l) ⊕ (A l).W),
            if cosetMem ω.1 ω.2.1 ω.2.2.1 0 (fun j => f (Sum.inr (inp j))) ∧
                (fun j => f (Sum.inr (inp j))) -
                    (ω.1 : Matrix (Fin (n l + n l + n l)) (Fin (n l + n l + n l)) (ZMod 2)) *ᵥ
                      blk (nh := n l) (ns := n l) 0 (fun j => f (Sum.inl j)) 0 -
                    anchorV (n l) (n l) (n l) ω.1 ω.2.2.1 ∉ anchorS (n l) ω.1
            then Complex.normSq
              (((A l).gmat (gOrc .search ω) (((A l).g1M 0).take i) *ᵥ (A l).afterM0 .search ω) f)
            else 0) ≤ ν l := by
  obtain ⟨p, hp, hAp⟩ := hA
  set L : (l : ℕ) → ℕ → GCirc (A l).W (n l + n l + n l) (m l) (m l) :=
    fun l i => (A l).g0M ++ ((A l).g1M 0).take i with hLdef
  have hL : ∀ l i, ∀ g ∈ L l i, g.WellFormed ∧ ¬ g.Queries .stage1 := by
    intro l i g hg
    have hv := (hAp l).1
    rcases List.mem_append.1 hg with hg | hg
    · refine ⟨(hv.c0M.1 g hg).1, fun h => ?_⟩
      rcases hv.c0M.2 g hg _ h with e | e <;> cases e
    · have hg' := List.mem_of_mem_take hg
      exact ⟨((hv.c1M 0).1 g hg').1, fun h => (hv.c1M 0).2 g hg' _ h rfl⟩
  have hlen : ∀ l i, (L l i).length ≤ p l := by
    intro l i
    have h1 := (hAp l).2
    unfold MSAdv.size at h1
    simp only [hLdef, List.length_append, List.length_take]
    omega
  -- the worst prefix and parameters for each security parameter
  have hmax : ∀ l, ∃ θ : Fin (((A l).g1M 0).length + 1) × Par (n l) (m l),
      ∀ θ' : Fin (((A l).g1M 0).length + 1) × Par (n l) (m l),
        gap (A l).vin (L l θ'.1) θ'.2 ≤ gap (A l).vin (L l θ.1) θ.2 := by
    intro l
    exact Finite.exists_max fun θ : Fin (((A l).g1M 0).length + 1) × Par (n l) (m l) =>
      gap (A l).vin (L l θ.1) θ.2
  choose θ hθ using hmax
  set D : ℕ → ℝ := fun l => gap (A l).vin (L l (θ l).1) (θ l).2 with hDdef
  have hD : ∀ l i (P : Par (n l) (m l)), gap (A l).vin (L l i) P ≤ D l := by
    intro l i P
    have key : L l i = L l (min i ((A l).g1M 0).length) := by
      simp only [hLdef]
      congr 1
      rcases le_total i ((A l).g1M 0).length with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, List.take_of_length_le h, List.take_of_length_le le_rfl]
    rw [key]
    exact hθ l (⟨min i ((A l).g1M 0).length, by omega⟩, P)
  -- subspace hiding, at the shifted index
  set U : (l : ℕ) → QueryAlg (n (l + 1) + n (l + 1)) (kk (n := n (l + 1)) (m := m (l + 1))
      (A (l + 1))) (m (l + 1)) :=
    fun l => qa (A (l + 1)).vin (L (l + 1) (θ (l + 1)).1) (θ (l + 1)).2 with hU
  have hQA : QAEfficient (d := fun l => n (l + 1) + n (l + 1))
      (k := fun l => kk (n := n (l + 1)) (m := m (l + 1)) (A (l + 1)))
      (r := fun l => m (l + 1)) U := by
    refine ⟨fun l => 40 * sz (n (l + 1)) (m (l + 1)) +
      p (l + 1) * (15 * sz (n (l + 1)) (m (l + 1))), ?_, fun l => ⟨?_, ?_⟩⟩
    · have hn' := pb_shift hn
      have hm' := pb_shift hm
      have h3 := pb_add (pb_add hn' hn') hn'
      have hsz : PolyBounded (fun l => sz (n (l + 1)) (m (l + 1))) := by
        unfold sz
        exact pb_add (pb_add (pb_add (pb_add (pb_add (pb_mul h3 h3) (pb_mul (pb_const 2) h3))
          (pb_add hn' hn')) (pb_add hn' (pb_const 1))) hm') (pb_const 3)
      exact pb_add (pb_mul (pb_const 40) hsz)
        (pb_mul (pb_shift hp) (pb_mul (pb_const 15) hsz))
    · intro g hg
      obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
      have hw := wf_alg (θ (l + 1)).2 (A (l + 1)).vin (L (l + 1) (θ (l + 1)).1)
        (fun g hg => (hL _ _ g hg).1) g' hg'
      cases g' with
      | one => trivial
      | two c d u => exact fun e => hw ((rho (A (l + 1))).injective e)
      | query k inp out =>
        show Function.Injective (Sum.elim (rho (A (l + 1)) ∘ inp) (rho (A (l + 1)) ∘ out))
        rw [← Sum.comp_elim]
        exact (rho (A (l + 1))).injective.comp hw
    · show ((alg _ _ _).map _).length ≤ _
      rw [List.length_map]
      refine (len_alg _ _ _).trans ?_
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hlen _ _)) _
  classical
  obtain ⟨q, hq, hTD⟩ := lemma_5_1 (fun _ => 0) (fun l => n (l + 1))
    (fun l => n (l + 1) + n (l + 1)) (fun l => n (l + 1) + n (l + 1)) (pb_const 0) (pb_shift hn)
    (pb_add (pb_shift hn) (pb_shift hn)) (pb_add (pb_shift hn) (pb_shift hn))
    (fun l => by
      have := (hnl (l + 1)).1
      omega)
    (fun _ => ⊤) (fun l => by rw [finrank_top, Module.finrank_fin_fun])
    _ _ U hQA
    (fun l _ z => if z = 0 then some (θ (l + 1)).2.b else none)
    (fun l S T z => if z ∈ T ∧ (z ∈ S → z = 0) then some (θ (l + 1)).2.b else none)
    (fun l S z hz => if_neg fun (h : z = 0) => hz (h ▸ S.zero_mem))
    (fun l S T z => by
      refine ⟨fun h => ?_, fun h => if_neg fun h' => h h'.1⟩
      refine if_congr ?_ rfl rfl
      constructor
      · exact fun h' => h'.2 h
      · rintro rfl
        exact ⟨T.zero_mem, fun _ => rfl⟩)
  have hDq : ∀ k, D (k + 1) ≤ (q k : ℝ) ^ 2 * ((2 : ℝ) ^ n (k + 1))⁻¹ := by
    intro k
    have h := hTD k
    set N := n (k + 1) with hN
    set P := (θ (k + 1)).2 with hP
    set Lk := L (k + 1) (θ (k + 1)).1 with hLk
    set vin := (A (k + 1)).vin with hvin
    have hv : Function.Injective vin := (hAp (k + 1)).1.vin_inj
    have hLw : ∀ g ∈ Lk, g.WellFormed ∧ ¬ g.Queries .stage1 := hL _ _
    have hset : subspacePairs (⊤ : Submodule (ZMod 2) (Bits (Fin (N + N)))) 0 N =
        ↑((Phi N).image fun T => ((⊥ : Submodule (ZMod 2) (Bits (Fin (N + N)))), T)) := by
      ext ⟨S, T⟩
      simp only [subspacePairs, Set.mem_setOf_eq, Finset.coe_image, Set.mem_image,
        Finset.mem_coe, Prod.mk.injEq, le_top, true_and]
      constructor
      · rintro ⟨_, hS, hT⟩
        exact ⟨T, (mem_Phi T).2 hT, (Submodule.finrank_eq_zero.1 hS).symm, rfl⟩
      · rintro ⟨T', hT', rfl, rfl⟩
        exact ⟨bot_le, finrank_bot _ _, (mem_Phi T').1 hT'⟩
    have hinj : Set.InjOn (fun T : Submodule (ZMod 2) (Bits (Fin (N + N))) =>
        ((⊥ : Submodule (ZMod 2) (Bits (Fin (N + N)))), T)) ↑(Phi N) :=
      fun a _ b _ h => (Prod.mk.injEq _ _ _ _ ▸ h : _ ∧ _).2
    have hcard : Nat.card (subspacePairs (⊤ : Submodule (ZMod 2) (Bits (Fin (N + N)))) 0 N) =
        (Phi N).card := by
      rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]
    have hinner : ∀ T : Submodule (ZMod 2) (Bits (Fin (N + N))),
        inner' ((qa vin Lk P).run (fun z => if z = 0 then some P.b else none) (subspaceState ⊥))
          ((qa vin Lk P).run (fun z => if z ∈ T ∧ (z ∈ (⊥ : Submodule (ZMod 2)
            (Bits (Fin (N + N)))) → z = 0) then some P.b else none) (subspaceState ⊥)) =
        inner' (psi vin Lk P ⊥) (psi vin Lk P T) := by
      intro T
      refine inner_run vin Lk P ⊥ T hv hLw _ _ ?_ ?_
      · funext _ z
        exact congrArg encOpt (if_congr (Submodule.mem_bot _).symm rfl rfl)
      · funext _ z
        refine congrArg encOpt (if_congr ?_ rfl rfl)
        exact ⟨fun h => h.1, fun h => ⟨h, fun h0 => (Submodule.mem_bot _).1 h0⟩⟩
    have htd : tdPairs (subspacePairs (⊤ : Submodule (ZMod 2) (Bits (Fin (N + N)))) 0 N)
        (fun S _ => (qa vin Lk P).run (fun z => if z = 0 then some P.b else none)
          (subspaceState S))
        (fun S T => (qa vin Lk P).run
          (fun z => if z ∈ T ∧ (z ∈ S → z = 0) then some P.b else none) (subspaceState S)) =
        Real.sqrt (gap vin Lk P) := by
      unfold tdPairs gap
      rw [hcard, hset, finsum_mem_coe_finset, Finset.sum_image hinj]
      rw [Finset.sum_congr rfl fun T _ => hinner T]
      unfold ov
      rw [avg_img (fun T => inner' (psi vin Lk P ⊥) (psi vin Lk P T))]
    have h' : Real.sqrt (gap vin Lk P) ≤
        (q k : ℝ) / (2 : ℝ) ^ ((((N + N : ℕ) : ℝ) - (N : ℝ)) / 2) := htd ▸ h
    have hg : 0 ≤ gap vin Lk P := gap_nonneg vin Lk P hv hLw
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h' 2
    rw [Real.sq_sqrt hg, div_pow] at h2
    have h3 : ((2 : ℝ) ^ ((((N + N : ℕ) : ℝ) - (N : ℝ)) / 2)) ^ 2 = 2 ^ N := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast 2 N]
      congr 1
      push_cast
      ring
    rw [h3, div_eq_mul_inv] at h2
    exact h2
  set ν : ℕ → ℝ := fun l => if l = 0 then 6 else
    2 * ((2 : ℝ) ^ l)⁻¹ + 4 * ((q (l - 1) : ℝ) ^ 2 * ((2 : ℝ) ^ l)⁻¹) with hν
  refine ⟨ν, ?_, fun l i inp out _ => ?_⟩
  · have hq' := pb_pred hq
    have base := negl_add' (negl_poly' (pb_const 2) negl_half')
      (negl_poly' (pb_mul (pb_const 4) (pb_mul hq' hq')) negl_half')
    refine ⟨fun l => ?_, fun c hc => ?_⟩
    · simp only [hν]
      split_ifs
      · norm_num
      · positivity
    · obtain ⟨a, ha⟩ := base.2 c hc
      refine ⟨max a 1, fun l hl => ?_⟩
      have h1 : l ≠ 0 := by
        have := le_trans (le_max_right a 1) hl
        omega
      refine le_trans (le_of_eq ?_) (ha l (le_trans (le_max_left _ _) hl))
      simp only [hν, if_neg h1]
      push_cast
      ring
  · refine (avg_bound (A l) (hAp l).1 i inp (D l) (hL l i) (hD l i)).trans ?_
    cases l with
    | zero =>
      have h1 : D 0 ≤ 1 := gap_le_one _ _ _
      have h2 : ((2 : ℝ) ^ n 0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      simp only [hν, if_true]
      linarith
    | succ k =>
      have h2 : ((2 : ℝ) ^ n (k + 1))⁻¹ ≤ ((2 : ℝ) ^ (k + 1))⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (hnl (k + 1)).1)
      have h3 : D (k + 1) ≤ (q k : ℝ) ^ 2 * ((2 : ℝ) ^ (k + 1))⁻¹ :=
        (hDq k).trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
      simp only [hν, if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
      linarith

end QubitTracking
end

theorem solution : type_of% @QubitTracking.chk_lemma_7_1_offcoset := @QubitTracking.chk_lemma_7_1_offcoset
