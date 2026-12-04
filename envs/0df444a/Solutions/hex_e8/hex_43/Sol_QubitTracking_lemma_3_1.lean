-- Prove2me | solution 1 for QubitTracking.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:15:00.64831+00:00
-- url     : https://prove2.me/submissions/5e93f71c-7766-4fb8-b000-c575711c3b05

import Definitions.hex_f1.hex_27.Def_QubitTracking_Gate
import Definitions.hex_6a.hex_f4.Def_QubitTracking_rhoReprog31

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713BCore

section Norm

variable {β : Type} [Fintype β]

noncomputable def nv (ψ : β → ℂ) : ℝ := ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ β)‖

lemma nv_nonneg (ψ : β → ℂ) : 0 ≤ nv ψ := norm_nonneg _

lemma nv_sq (ψ : β → ℂ) : nv ψ ^ 2 = normSq ψ := by
  rw [nv, EuclideanSpace.norm_sq_eq]
  simp [normSq, Complex.normSq_eq_norm_sq]

lemma nv_eq_sqrt (ψ : β → ℂ) : nv ψ = Real.sqrt (normSq ψ) := by
  rw [← nv_sq, Real.sqrt_sq (nv_nonneg ψ)]

lemma nv_add_le (a b : β → ℂ) : nv (a + b) ≤ nv a + nv b := by
  simp only [nv, WithLp.toLp_add]
  exact norm_add_le _ _

lemma nv_zero : nv (0 : β → ℂ) = 0 := by simp [nv]

lemma normSq_comp_equiv (e : β ≃ β) (ψ : β → ℂ) : normSq (fun f => ψ (e f)) = normSq ψ :=
  Equiv.sum_comp e (fun f => Complex.normSq (ψ f))

/-- Restriction of a vector to the basis states satisfying `S`. -/
def res (S : β → Prop) [DecidablePred S] (ψ : β → ℂ) : β → ℂ := fun f => if S f then ψ f else 0

lemma normSq_res (S : β → Prop) [DecidablePred S] (ψ : β → ℂ) :
    normSq (res S ψ) = ∑ f, if S f then Complex.normSq (ψ f) else 0 := by
  unfold normSq res
  refine Finset.sum_congr rfl (fun f _ => ?_)
  split_ifs <;> simp

/-- A matrix preserving the norm of every vector. -/
def Iso (M : Matrix β β ℂ) : Prop := ∀ ψ, normSq (M *ᵥ ψ) = normSq ψ

lemma Iso.nv {M : Matrix β β ℂ} (h : Iso M) (ψ : β → ℂ) :
    Q713BCore.nv (M *ᵥ ψ) = Q713BCore.nv ψ := by
  rw [nv_eq_sqrt, nv_eq_sqrt, h ψ]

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

lemma run_concat (M : γ → Matrix β β ℂ) (L : List γ) (g : γ) (ψ : β → ℂ) :
    run M (L ++ [g]) ψ = M g *ᵥ run M L ψ := by
  rw [run_append]; rfl

lemma foldl_mul_mulVec [DecidableEq β] (M : γ → Matrix β β ℂ) (L : List γ)
    (A : Matrix β β ℂ) (ψ : β → ℂ) :
    (L.foldl (fun acc g => M g * acc) A) *ᵥ ψ = run M L (A *ᵥ ψ) := by
  induction L generalizing A with
  | nil => rfl
  | cons g L ih =>
    rw [List.foldl_cons, ih, run_cons, mulVec_mulVec]

lemma normSq_run (M : γ → Matrix β β ℂ) (L : List γ) (h : ∀ g ∈ L, Iso (M g)) (ψ : β → ℂ) :
    normSq (run M L ψ) = normSq ψ := by
  induction L generalizing ψ with
  | nil => rfl
  | cons g L ih =>
    rw [run_cons, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      h g List.mem_cons_self]

/-- The hybrid argument. -/
lemma hybrid (A B : γ → Matrix β β ℂ) (L : List γ) (h : ∀ g ∈ L, Iso (A g)) (ψ : β → ℂ)
    (e : Fin L.length → ℝ)
    (he : ∀ i : Fin L.length, nv (A L[i] *ᵥ run B (L.take i) ψ - B L[i] *ᵥ run B (L.take i) ψ) ≤ e i) :
    nv (run A L ψ - run B L ψ) ≤ ∑ i, e i := by
  induction L using List.reverseRecOn with
  | nil => simp [run_nil, nv_zero]
  | append_singleton L g ih =>
    have hlen : (L ++ [g]).length = L.length + 1 := by simp
    rw [← Fin.sum_congr' e hlen.symm, Fin.sum_univ_castSucc]
    have hA : Iso (A g) := h g (by simp)
    have key : run A (L ++ [g]) ψ - run B (L ++ [g]) ψ =
        A g *ᵥ (run A L ψ - run B L ψ) + (A g *ᵥ run B L ψ - B g *ᵥ run B L ψ) := by
      rw [run_concat, run_concat, mulVec_sub]; abel
    rw [key]
    refine le_trans (nv_add_le _ _) (add_le_add ?_ ?_)
    · rw [hA.nv]
      refine ih (fun x hx => h x (List.mem_append_left _ hx)) _ (fun i => ?_)
      have := he (Fin.cast hlen.symm (Fin.castSucc i))
      simpa [List.getElem_append_left, List.take_append_of_le_length (le_of_lt i.2)] using this
    · have := he (Fin.cast hlen.symm (Fin.last _))
      simpa using this

end Run

section Local

variable {ι : Type}

/-- `M` acts only on the wires in `T`. -/
structure Loc (T : ι → Prop) (M : Matrix (Bits ι) (Bits ι) ℂ) : Prop where
  supp : ∀ f g, M f g ≠ 0 → ∀ i, ¬ T i → f i = g i
  inv : ∀ f g f' g', (∀ i, ¬ T i → f i = g i) → (∀ i, ¬ T i → f' i = g' i) →
    (∀ i, T i → f' i = f i) → (∀ i, T i → g' i = g i) → M f g = M f' g'

variable [Fintype ι] [DecidableEq ι]

lemma Loc.commute {T₁ T₂ : ι → Prop} {A B : Matrix (Bits ι) (Bits ι) ℂ}
    (hA : Loc T₁ A) (hB : Loc T₂ B) (hd : ∀ i, T₁ i → ¬ T₂ i) : A * B = B * A := by
  classical
  ext f h
  rw [mul_apply, mul_apply]
  by_cases hfh : ∀ i, ¬ T₁ i → ¬ T₂ i → f i = h i
  swap
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro g _
      by_contra hne
      refine hfh (fun i h1 h2 => ?_)
      rw [hB.supp _ _ (left_ne_zero_of_mul hne) i h2, hA.supp _ _ (right_ne_zero_of_mul hne) i h1]
    · intro g _
      by_contra hne
      refine hfh (fun i h1 h2 => ?_)
      rw [hA.supp _ _ (left_ne_zero_of_mul hne) i h1, hB.supp _ _ (right_ne_zero_of_mul hne) i h2]
  · set g₁ : Bits ι := fun i => if T₁ i then h i else f i with hg₁
    set g₂ : Bits ι := fun i => if T₂ i then h i else f i with hg₂
    rw [Finset.sum_eq_single g₁, Finset.sum_eq_single g₂]
    · have e1 : A f g₁ = A g₂ h := by
        refine hA.inv _ _ _ _ (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
        · simp [hg₁, hi]
        · by_cases h2 : T₂ i
          · simp [hg₂, h2]
          · simp [hg₂, h2, hfh i hi h2]
        · simp [hg₂, hd i hi]
        · simp [hg₁, hi]
      have e2 : B g₁ h = B f g₂ := by
        refine hB.inv _ _ _ _ (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
        · by_cases h1 : T₁ i
          · simp [hg₁, h1]
          · simp [hg₁, h1, hfh i h1 hi]
        · simp [hg₂, hi]
        · have : ¬ T₁ i := fun h1 => hd i h1 hi
          simp [hg₁, this]
        · simp [hg₂, hi]
      rw [e1, e2, mul_comm]
    · intro g _ hg
      by_contra hne
      apply hg
      funext i
      by_cases h2 : T₂ i
      · have h1 : ¬ T₁ i := fun h1 => hd i h1 h2
        simp only [hg₂, if_pos h2]
        exact hA.supp _ _ (right_ne_zero_of_mul hne) i h1
      · simp only [hg₂, if_neg h2]
        exact (hB.supp _ _ (left_ne_zero_of_mul hne) i h2).symm
    · simp
    · intro g _ hg
      by_contra hne
      apply hg
      funext i
      by_cases h1 : T₁ i
      · simp only [hg₁, if_pos h1]
        exact hB.supp _ _ (right_ne_zero_of_mul hne) i (hd i h1)
      · simp only [hg₁, if_neg h1]
        exact (hA.supp _ _ (left_ne_zero_of_mul hne) i h1).symm
    · simp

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

/-- A matrix acting away from the wires moved by the translation `v` commutes with it. -/
lemma Loc.shift {T : ι → Prop} {M : Matrix (Bits ι) (Bits ι) ℂ} (hM : Loc T M)
    (v : Bits ι) (hv : ∀ i, T i → v i = 0) (ψ : Bits ι → ℂ) :
    M *ᵥ (fun f => ψ (f + v)) = fun f => (M *ᵥ ψ) (f + v) := by
  funext f
  simp only [mulVec, dotProduct]
  have hvv : ∀ g : Bits ι, g + v + v = g := by
    intro g; funext i
    simp only [Pi.add_apply]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  let e : Bits ι ≃ Bits ι := ⟨fun g => g + v, fun g => g + v, hvv, hvv⟩
  refine Fintype.sum_equiv e _ _ (fun g => ?_)
  show M f g * ψ (g + v) = M (f + v) (g + v) * ψ (g + v)
  congr 1
  by_cases h : ∀ i, ¬ T i → f i = g i
  · refine hM.inv _ _ _ _ h (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
    · simp [h i hi]
    · simp [hv i hi]
    · simp [hv i hi]
  · have h1 : M f g = 0 := by
      by_contra h0; exact h (hM.supp f g h0)
    have h2 : M (f + v) (g + v) = 0 := by
      by_contra h0
      refine h (fun i hi => ?_)
      have := hM.supp _ _ h0 i hi
      simpa using this
    rw [h1, h2]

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

lemma onWires_mul {k : ℕ} (w : Fin k → ι) (hw : Function.Injective w)
    (U V : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) :
    onWires w U * onWires w V = onWires w (U * V) := by
  classical
  ext f h
  rw [mul_apply]
  let ext' : Bits (Fin k) → Bits ι := fun a => Function.extend w a f
  have hext1 : ∀ a, ext' a ∘ w = a := fun a => funext (fun j => hw.extend_apply _ _ j)
  have hext2 : ∀ a i, (∀ j, w j ≠ i) → ext' a i = f i := by
    intro a i hi
    exact Function.extend_apply' _ _ _ (fun ⟨j, hj⟩ => hi j hj)
  have hinj : Function.Injective ext' := fun a b hab => by
    rw [← hext1 a, ← hext1 b, hab]
  have key : ∑ g, onWires w U f g * onWires w V g h =
      ∑ a, onWires w U f (ext' a) * onWires w V (ext' a) h := by
    rw [← Finset.sum_image (f := fun g => onWires w U f g * onWires w V g h)
      (g := ext') (s := Finset.univ) (fun a _ b _ hab => hinj hab)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun g _ hg => ?_)
    have : onWires w U f g = 0 := by
      by_contra h0
      apply hg
      rw [Finset.mem_image]
      refine ⟨g ∘ w, Finset.mem_univ _, funext (fun i => ?_)⟩
      by_cases hi : ∃ j, w j = i
      · obtain ⟨j, rfl⟩ := hi
        exact hw.extend_apply _ _ j
      · rw [hext2 _ _ (fun j hj => hi ⟨j, hj⟩)]
        exact (onWires_loc w U).supp f g h0 i hi
    rw [this, zero_mul]
  rw [key]
  by_cases hfh : ∀ i, (∀ j, w j ≠ i) → f i = h i
  · have e : ∀ a, onWires w U f (ext' a) * onWires w V (ext' a) h =
        U (f ∘ w) a * V a (h ∘ w) := by
      intro a
      unfold onWires
      rw [if_pos (fun i hi => (hext2 a i hi).symm),
        if_pos (fun i hi => (hext2 a i hi).trans (hfh i hi)), hext1]
    simp_rw [e]
    unfold onWires
    rw [if_pos hfh, mul_apply]
  · have e : ∀ a, onWires w V (ext' a) h = 0 := by
      intro a
      unfold onWires
      rw [if_neg]
      exact fun hc => hfh (fun i hi => (hext2 a i hi).symm.trans (hc i hi))
    simp_rw [e, mul_zero, Finset.sum_const_zero]
    unfold onWires
    rw [if_neg hfh]

lemma onWires_one {k : ℕ} (w : Fin k → ι) : onWires w (1 : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) = 1 := by
  ext f g
  unfold onWires
  by_cases h : f = g
  · subst h; simp
  · rw [one_apply_ne h]
    split_ifs with hc
    · rw [one_apply_ne]
      intro he
      apply h
      funext i
      by_cases hi : ∃ j, w j = i
      · obtain ⟨j, rfl⟩ := hi
        exact congrFun he j
      · exact hc i (fun j hj => hi ⟨j, hj⟩)
    · rfl

lemma onWires_conjTranspose {k : ℕ} (w : Fin k → ι)
    (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) : (onWires w U)ᴴ = onWires w Uᴴ := by
  classical
  ext f g
  simp only [conjTranspose_apply, onWires]
  by_cases h : ∀ i, (∀ j, w j ≠ i) → f i = g i
  · rw [if_pos h, if_pos (fun i hi => (h i hi).symm)]
  · rw [if_neg h, if_neg (fun h' => h (fun i hi => (h' i hi).symm)), star_zero]

lemma onWires_iso {k : ℕ} (w : Fin k → ι) (hw : Function.Injective w)
    (U : Matrix.unitaryGroup (Bits (Fin k)) ℂ) :
    Iso (onWires w (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ)) := by
  have hU : (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ)ᴴ * (U : Matrix _ _ ℂ) = 1 :=
    Matrix.UnitaryGroup.star_mul_self U
  intro ψ
  have h : (onWires w (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ))ᴴ *
      onWires w (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) = 1 := by
    rw [onWires_conjTranspose, onWires_mul w hw, hU, onWires_one]
  have key : ∀ φ : Bits ι → ℂ, (normSq φ : ℂ) = star φ ⬝ᵥ φ := by
    intro φ
    simp [normSq, dotProduct, Complex.normSq_eq_conj_mul_self]
  have : (normSq (onWires w (U : Matrix _ _ ℂ) *ᵥ ψ) : ℂ) = (normSq ψ : ℂ) := by
    rw [key, key, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]
  exact_mod_cast this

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

lemma queryMat_iso {a c : ℕ} (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι)
    (out : Fin c → ι) (hw : Function.Injective (Sum.elim inp out)) : Iso (queryMat h inp out) := by
  intro ψ
  rw [queryMat_mulVec h inp out hw]
  exact normSq_comp_equiv ⟨tau h inp out, tau h inp out, tau_tau h inp out hw,
    tau_tau h inp out hw⟩ ψ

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

lemma gate_iso (orc : OracleAssign κ inLen outLen) (g : Gate ι κ inLen outLen)
    (hg : g.WellFormed) : Iso (g.mat orc) := by
  cases g with
  | one c U =>
    exact onWires_iso _ (fun a b _ => Subsingleton.elim a b) U
  | two c₁ c₂ U =>
    have hc : c₁ ≠ c₂ := hg
    refine onWires_iso _ (fun a b hab => ?_) U
    fin_cases a <;> fin_cases b <;> simp [pairWires] at hab ⊢
    · exact hc hab
    · exact hc hab.symm
  | query k inp out => exact queryMat_iso _ inp out hg

/-- Two oracles that agree outside `Z`: the query unitaries differ only on `inp ∈ Z`. -/
lemma query_diff {a c : ℕ} (h₁ h₂ : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι)
    (out : Fin c → ι) (hw : Function.Injective (Sum.elim inp out)) (Z : Bits (Fin a) → Prop)
    [DecidablePred Z] (hZ : ∀ q, ¬ Z q → h₁ q = h₂ q) (φ : Bits ι → ℂ) :
    nv (queryMat h₁ inp out *ᵥ φ - queryMat h₂ inp out *ᵥ φ) ≤
      2 * nv (res (fun f => Z (f ∘ inp)) φ) := by
  set D := res (fun f => Z (f ∘ inp)) φ with hD
  have hrest : queryMat h₁ inp out *ᵥ (φ - D) = queryMat h₂ inp out *ᵥ (φ - D) := by
    rw [queryMat_mulVec _ _ _ hw, queryMat_mulVec _ _ _ hw]
    funext f
    by_cases hz : Z (f ∘ inp)
    · have : ∀ h : Bits (Fin a) → Bits (Fin c), (φ - D) (tau h inp out f) = 0 := by
        intro h
        simp only [Pi.sub_apply, hD, res, tau_inp h inp out hw, if_pos hz, sub_self]
      rw [this, this]
    · have : tau h₁ inp out f = tau h₂ inp out f := by
        unfold tau
        rw [hZ _ hz]
      rw [this]
  have key : queryMat h₁ inp out *ᵥ φ - queryMat h₂ inp out *ᵥ φ =
      queryMat h₁ inp out *ᵥ D + (-1 : ℂ) • (queryMat h₂ inp out *ᵥ D) := by
    rw [mulVec_sub, mulVec_sub] at hrest
    rw [neg_one_smul]
    linear_combination (norm := module) hrest
  rw [key]
  refine le_trans (nv_add_le _ _) ?_
  have hs : ∀ v : Bits ι → ℂ, nv ((-1 : ℂ) • v) = nv v := by
    intro v
    simp [nv, WithLp.toLp_neg]
  rw [hs, (queryMat_iso h₁ inp out hw).nv, (queryMat_iso h₂ inp out hw).nv]
  linarith

end Gates

end QubitTracking.Dev.Q713BCore
end

section
set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace QubitTracking.Dev.Q713B31

open QubitTracking QubitTracking.Dev.Q713BCore

section Reorder

variable {β : Type} [Fintype β] [DecidableEq β] {γ : Type}

lemma run_comm_one (M : γ → Matrix β β ℂ) (A : Matrix β β ℂ) (L : List γ)
    (h : ∀ g ∈ L, M g * A = A * M g) (ψ : β → ℂ) : run M L (A *ᵥ ψ) = A *ᵥ run M L ψ := by
  induction L generalizing ψ with
  | nil => rfl
  | cons g L ih =>
    rw [run_cons, run_cons, mulVec_mulVec, h g List.mem_cons_self, ← mulVec_mulVec,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

lemma run_reorder (M : γ → Matrix β β ℂ) (C : γ → Bool) (L : List γ)
    (h : L.Pairwise (fun a b => C a = true → C b = false → M b * M a = M a * M b)) (ψ : β → ℂ) :
    run M L ψ = run M (L.filter C) (run M (L.filter (fun g => !C g)) ψ) := by
  induction L generalizing ψ with
  | nil => rfl
  | cons a L ih =>
    rw [List.pairwise_cons] at h
    rw [run_cons, ih h.2]
    by_cases ha : C a = true
    · rw [List.filter_cons_of_pos ha, List.filter_cons_of_neg (by simp [ha]), run_cons]
      congr 1
      refine run_comm_one M (M a) _ (fun g hg => ?_) ψ
      rw [List.mem_filter] at hg
      exact h.1 g hg.1 ha (by simpa using hg.2)
    · rw [List.filter_cons_of_neg ha, List.filter_cons_of_pos (by simpa using ha), run_cons]

end Reorder

section Effect

variable {β : Type} [Fintype β] [DecidableEq β]

open scoped Matrix.Norms.L2Operator MatrixOrder in
lemma effect_contract (P : Matrix β β ℂ) (hP : IsEffect P) (v : β → ℂ) : nv (P *ᵥ v) ≤ nv v := by
  have h0 : 0 ≤ P := Matrix.nonneg_iff_posSemidef.2 hP.1
  have h1 : P ≤ 1 := Matrix.le_iff.2 hP.2
  have hn : ‖P‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg P h0).2 h1
  have := Matrix.l2_opNorm_mulVec P (WithLp.toLp 2 v : EuclideanSpace ℂ β)
  refine le_trans this ?_
  calc ‖P‖ * nv v ≤ 1 * nv v := mul_le_mul_of_nonneg_right hn (nv_nonneg v)
    _ = nv v := one_mul _

lemma dot_le (a b : β → ℂ) : ‖star a ⬝ᵥ b‖ ≤ nv a * nv b := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 a : EuclideanSpace ℂ β) (WithLp.toLp 2 b)
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
  exact h

lemma trace_proj (P : Matrix β β ℂ) (a : β → ℂ) : (P * proj a).trace = star a ⬝ᵥ (P *ᵥ a) := by
  simp only [Matrix.trace, Matrix.diag_apply, mul_apply, proj, dotProduct, mulVec, Pi.star_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

lemma effect_diff (P : Matrix β β ℂ) (hP : IsEffect P) (a b : β → ℂ) (ha : nv a = 1)
    (hb : nv b = 1) :
    |(P * proj a).trace.re - (P * proj b).trace.re| ≤ 2 * nv (a - b) := by
  have e : (P * proj a).trace - (P * proj b).trace =
      star (a - b) ⬝ᵥ (P *ᵥ a) + star b ⬝ᵥ (P *ᵥ (a - b)) := by
    rw [trace_proj, trace_proj, mulVec_sub, star_sub, sub_dotProduct, dotProduct_sub]
    ring
  rw [← Complex.sub_re, e]
  refine le_trans (Complex.abs_re_le_norm _) (le_trans (norm_add_le _ _) ?_)
  have h1 : ‖star (a - b) ⬝ᵥ (P *ᵥ a)‖ ≤ nv (a - b) := by
    refine le_trans (dot_le _ _) ?_
    calc nv (a - b) * nv (P *ᵥ a) ≤ nv (a - b) * 1 :=
          mul_le_mul_of_nonneg_left (ha ▸ effect_contract P hP a) (nv_nonneg _)
      _ = _ := mul_one _
  have h2 : ‖star b ⬝ᵥ (P *ᵥ (a - b))‖ ≤ nv (a - b) := by
    refine le_trans (dot_le _ _) ?_
    rw [hb, one_mul]
    exact effect_contract P hP _
  linarith

end Effect

section Experiment

variable {l m : ℕ} {tl tr : ℝ} (P : Prover31 l m tl tr)

abbrev Reg := Bits (Fin 0 ⊕ P.Cell)

abbrev LG := LocatedGate P.Cell Unit (fun _ => l) (fun _ => m)

/-- The gate matrices when every query is answered by `H`. -/
noncomputable def MB (H : Bits (Fin l) → Bits (Fin m)) (g : LG P) : Matrix (Reg P) (Reg P) ℂ :=
  P.lgMat (Fin 0) (fun _ _ _ => H) g

open Classical in
/-- The gate matrices of the reprogrammed experiment. -/
noncomputable def MA (H : Bits (Fin l) → Bits (Fin m)) (z : Bits (Fin l)) (y : Bits (Fin m))
    (g : LG P) : Matrix (Reg P) (Reg P) ℂ :=
  P.lgMat (Fin 0) (fun p t _ q => if InReprogRegion tl tr p t ∧ q = z then y else H q) g

noncomputable def psiR (H : Bits (Fin l) → Bits (Fin m)) (xl xr : Bits (Fin l)) : Reg P → ℂ :=
  run (MB P H) P.gates (init31 P xl xr)

noncomputable def psiP (H : Bits (Fin l) → Bits (Fin m)) (xl xr : Bits (Fin l))
    (y : Bits (Fin m)) : Reg P → ℂ :=
  run (MA P H (xl + xr) y) P.gates (init31 P xl xr)

lemma finalState_eq (orc : ℝ → ℝ → OracleAssign Unit (fun _ => l) (fun _ => m)) (ψ : Reg P → ℂ) :
    P.finalState (Fin 0) orc ψ = run (P.lgMat (Fin 0) orc) P.gates ψ := by
  unfold Prover.finalState
  rw [foldl_mul_mulVec, one_mulVec]

lemma touches_map (g : Gate P.Cell Unit (fun _ => l) (fun _ => m)) (i : Fin 0 ⊕ P.Cell) :
    (g.map Sum.inr).Touches i ↔ ∃ c, i = Sum.inr c ∧ g.Touches c := by
  rcases i with i | c
  · exact i.elim0
  · cases g <;> simp [Gate.map, Gate.Touches]

lemma wf_map (g : Gate P.Cell Unit (fun _ => l) (fun _ => m)) (h : g.WellFormed) :
    (g.map (Sum.inr : P.Cell → Fin 0 ⊕ P.Cell)).WellFormed := by
  cases g with
  | one => trivial
  | two c₁ c₂ U => exact fun e => h (Sum.inr_injective e)
  | query k inp out =>
    have e : Sum.elim (Sum.inr ∘ inp) (Sum.inr ∘ out) =
        (Sum.inr : P.Cell → Fin 0 ⊕ P.Cell) ∘ Sum.elim inp out := by
      funext x; cases x <;> rfl
    show Function.Injective (Sum.elim (Sum.inr ∘ inp) (Sum.inr ∘ out))
    rw [e]
    exact Sum.inr_injective.comp h

lemma lg_iso (orc : ℝ → ℝ → OracleAssign Unit (fun _ => l) (fun _ => m)) (g : LG P)
    (h : g.gate.WellFormed) : Iso (P.lgMat (Fin 0) orc g) :=
  gate_iso _ _ (wf_map P _ h)

lemma lg_loc (orc : ℝ → ℝ → OracleAssign Unit (fun _ => l) (fun _ => m)) (g : LG P) :
    Loc (g.gate.map (Sum.inr : P.Cell → Fin 0 ⊕ P.Cell)).Touches (P.lgMat (Fin 0) orc g) :=
  gate_loc _ _

lemma lg_comm (orc : ℝ → ℝ → OracleAssign Unit (fun _ => l) (fun _ => m)) (g h : LG P)
    (hd : ∀ c, g.gate.Touches c → ¬ h.gate.Touches c) :
    P.lgMat (Fin 0) orc g * P.lgMat (Fin 0) orc h =
      P.lgMat (Fin 0) orc h * P.lgMat (Fin 0) orc g := by
  refine Loc.commute (lg_loc P orc g) (lg_loc P orc h) (fun i hi hi' => ?_)
  rw [touches_map] at hi hi'
  obtain ⟨c, rfl, hc⟩ := hi
  obtain ⟨c', e, hc'⟩ := hi'
  cases Sum.inr_injective e
  exact hd c hc hc'

variable (hv : P.Valid)

include hv in
lemma chalL_inj : Function.Injective (P.chalL 0) := by
  intro a b h
  have := @hv.desig_inj (Sum.inr (Sum.inl (0, a))) (Sum.inr (Sum.inl (0, b))) h
  simpa using this

include hv in
lemma chalR_inj : Function.Injective (P.chalR 0) := by
  intro a b h
  have := @hv.desig_inj (Sum.inr (Sum.inr (Sum.inl (0, a))))
    (Sum.inr (Sum.inr (Sum.inl (0, b)))) h
  simpa using this

include hv in
lemma chal_ne (a b : Fin l) : P.chalL 0 a ≠ P.chalR 0 b := by
  intro h
  have := @hv.desig_inj (Sum.inr (Sum.inl (0, a)))
    (Sum.inr (Sum.inr (Sum.inl (0, b)))) h
  simp at this

include hv in
lemma normSq_init (xl xr : Bits (Fin l)) : normSq (init31 P xl xr) = 1 := by
  classical
  set f0 : Reg P := Sum.elim (fun i => i.elim0)
    (Function.extend (P.chalL 0) xl (Function.extend (P.chalR 0) xr 0)) with hf0
  have e : init31 P xl xr = fun f => if f = f0 then 1 else 0 := by
    funext f
    unfold init31
    refine if_congr ?_ rfl rfl
    have hL : ∀ j, f0 (Sum.inr (P.chalL 0 j)) = xl j := by
      intro j; simp [hf0, (chalL_inj P hv).extend_apply]
    have hR : ∀ j, f0 (Sum.inr (P.chalR 0 j)) = xr j := by
      intro j
      simp only [hf0, Sum.elim_inr]
      rw [Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => chal_ne P hv a j ha),
        (chalR_inj P hv).extend_apply]
    have hO : ∀ c, (∀ j, P.chalL 0 j ≠ c) → (∀ j, P.chalR 0 j ≠ c) → f0 (Sum.inr c) = 0 := by
      intro c h1 h2
      simp only [hf0, Sum.elim_inr]
      rw [Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => h1 a ha),
        Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => h2 a ha)]
      rfl
    constructor
    · rintro ⟨h1, h2, h3⟩
      funext i
      rcases i with i | c
      · exact i.elim0
      by_cases hl : ∃ j, P.chalL 0 j = c
      · obtain ⟨j, rfl⟩ := hl
        rw [h1, hL]
      by_cases hr : ∃ j, P.chalR 0 j = c
      · obtain ⟨j, rfl⟩ := hr
        rw [h2, hR]
      rw [h3 c (fun j h => hl ⟨j, h⟩) (fun j h => hr ⟨j, h⟩),
        hO c (fun j h => hl ⟨j, h⟩) (fun j h => hr ⟨j, h⟩)]
    · rintro rfl
      exact ⟨hL, hR, hO⟩
  rw [e]
  unfold normSq
  rw [Finset.sum_eq_single f0]
  · simp
  · intro b _ hb; simp [hb]
  · simp

include hv in
lemma nv_init_run (orc : ℝ → ℝ → OracleAssign Unit (fun _ => l) (fun _ => m))
    (xl xr : Bits (Fin l)) :
    nv (run (P.lgMat (Fin 0) orc) P.gates (init31 P xl xr)) = 1 := by
  rw [nv_eq_sqrt, normSq_run _ _ (fun g hg => lg_iso P orc g (hv.wellFormed g hg)),
    normSq_init P hv, Real.sqrt_one]

/-- The translation turning the challenge `0` into `x` on the cells `ch`. -/
noncomputable def shiftV (ch : Fin l → P.Cell) (x : Bits (Fin l)) : Reg P :=
  Sum.elim (fun i => i.elim0) (Function.extend ch x 0)

lemma shiftV_off (ch : Fin l → P.Cell) (x : Bits (Fin l)) (c : P.Cell) (h : ∀ j, ch j ≠ c) :
    shiftV P ch x (Sum.inr c) = 0 := by
  simp only [shiftV, Sum.elim_inr]
  rw [Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => h a ha)]
  rfl

lemma add_eq_zero_two (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  revert a b; decide

include hv in
lemma init_shiftL (xl xr : Bits (Fin l)) :
    init31 P xl xr = fun f => init31 P 0 xr (f + shiftV P (P.chalL 0) xl) := by
  classical
  funext f
  unfold init31
  refine if_congr (and_congr ?_ (and_congr ?_ ?_)) rfl rfl
  · refine forall_congr' (fun j => ?_)
    have : shiftV P (P.chalL 0) xl (Sum.inr (P.chalL 0 j)) = xl j := by
      simp [shiftV, (chalL_inj P hv).extend_apply]
    rw [Pi.add_apply, this, Pi.zero_apply, add_eq_zero_two]
  · refine forall_congr' (fun j => ?_)
    rw [Pi.add_apply, shiftV_off P _ _ _ (fun a => chal_ne P hv a j), add_zero]
  · refine forall_congr' (fun c => ?_)
    refine imp_congr_right (fun h1 => ?_)
    rw [Pi.add_apply, shiftV_off P _ _ _ h1, add_zero]

include hv in
lemma init_shiftR (xl xr : Bits (Fin l)) :
    init31 P xl xr = fun f => init31 P xl 0 (f + shiftV P (P.chalR 0) xr) := by
  classical
  funext f
  unfold init31
  refine if_congr (and_congr ?_ (and_congr ?_ ?_)) rfl rfl
  · refine forall_congr' (fun j => ?_)
    rw [Pi.add_apply, shiftV_off P _ _ _ (fun a => (chal_ne P hv j a).symm), add_zero]
  · refine forall_congr' (fun j => ?_)
    have : shiftV P (P.chalR 0) xr (Sum.inr (P.chalR 0 j)) = xr j := by
      simp [shiftV, (chalR_inj P hv).extend_apply]
    rw [Pi.add_apply, this, Pi.zero_apply, add_eq_zero_two]
  · refine forall_congr' (fun c => ?_)
    refine imp_congr_right (fun _ => imp_congr_right (fun h2 => ?_))
    rw [Pi.add_apply, shiftV_off P _ _ _ h2, add_zero]

/-- The light-cone lemma. `C` is a future-closed set of gates containing all gates touching the
cells `ch`, and `g` is a gate outside `C`. -/
lemma light (H : Bits (Fin l) → Bits (Fin m)) (pre : List (LG P)) (g : LG P)
    (inp : Fin l → P.Cell) (hg : ∀ j, g.gate.Touches (inp j))
    (C : LG P → Bool) (ch : Fin l → P.Cell)
    (hwf : ∀ h ∈ pre, h.gate.WellFormed)
    (hclosed : (pre ++ [g]).Pairwise (fun a b => C a = true →
      (∃ c, a.gate.Touches c ∧ b.gate.Touches c) → C b = true))
    (hch : ∀ h ∈ pre ++ [g], ∀ j, h.gate.Touches (ch j) → C h = true)
    (hgC : C g = false)
    (ψ : Bits (Fin l) → Reg P → ℂ) (ψ₀ : Reg P → ℂ)
    (hψ : ∀ x, ψ x = fun f => ψ₀ (f + shiftV P ch x))
    (hψ₀ : normSq ψ₀ = 1) (w : Bits (Fin l)) :
    ∑ x : Bits (Fin l), normSq (res (fun f : Reg P => (fun j => f (Sum.inr (inp j))) = x + w)
      (run (MB P H) pre (ψ x))) ≤ 1 := by
  classical
  set orc : ℝ → ℝ → OracleAssign Unit (fun _ => l) (fun _ => m) := fun _ _ _ => H with horc
  have hMB : MB P H = P.lgMat (Fin 0) orc := rfl
  rw [List.pairwise_append] at hclosed
  obtain ⟨hpre, -, hlast⟩ := hclosed
  set N := pre.filter (fun g => !C g) with hN
  set u := run (MB P H) N ψ₀ with hu
  have hNmem : ∀ h ∈ N, h ∈ pre ∧ C h = false := by
    intro h hh
    rw [hN, List.mem_filter] at hh
    exact ⟨hh.1, by simpa using hh.2⟩
  have hv0 : ∀ x : Bits (Fin l), ∀ c : P.Cell, (∀ j, ch j ≠ c) →
      shiftV P ch x (Sum.inr c) = 0 := fun x c h => shiftV_off P ch x c h
  have hNu : ∀ x, run (MB P H) N (ψ x) = fun f => u (f + shiftV P ch x) := by
    intro x
    rw [hψ x, hu]
    have : ∀ (L : List (LG P)), (∀ h ∈ L, h ∈ pre ∧ C h = false) → ∀ φ : Reg P → ℂ,
        run (MB P H) L (fun f => φ (f + shiftV P ch x)) =
          fun f => run (MB P H) L φ (f + shiftV P ch x) := by
      intro L
      induction L with
      | nil => intro _ φ; rfl
      | cons a L ih =>
        intro hL φ
        have ha := hL a List.mem_cons_self
        rw [run_cons, run_cons]
        have hs : MB P H a *ᵥ (fun f => φ (f + shiftV P ch x)) =
            fun f => (MB P H a *ᵥ φ) (f + shiftV P ch x) := by
          refine Loc.shift (lg_loc P orc a) _ (fun i hi => ?_) φ
          rw [touches_map] at hi
          obtain ⟨c, rfl, hc⟩ := hi
          refine hv0 x c (fun j hj => ?_)
          have := hch a (List.mem_append_left _ ha.1) j (hj ▸ hc)
          rw [ha.2] at this
          exact Bool.false_ne_true this
        rw [hs]
        exact ih (fun h hh => hL h (List.mem_cons_of_mem _ hh)) _
    exact this N hNmem ψ₀
  have step : ∀ x, normSq (res (fun f : Reg P => (fun j => f (Sum.inr (inp j))) = x + w)
        (run (MB P H) pre (ψ x))) =
      normSq (res (fun f : Reg P => (fun j => f (Sum.inr (inp j))) = x + w) u) := by
    intro x
    set S : Reg P → Prop := fun f => (fun j => f (Sum.inr (inp j))) = x + w with hS
    have hre : run (MB P H) pre (ψ x) =
        run (MB P H) (pre.filter C) (run (MB P H) N (ψ x)) := by
      refine run_reorder (MB P H) C pre (hpre.imp (fun {a b} h ha hb => ?_)) _
      refine lg_comm P orc b a (fun c hcb hca => ?_)
      rw [h ha ⟨c, hca, hcb⟩] at hb
      exact Bool.false_ne_true hb.symm
    have hcomm : ∀ (L : List (LG P)), (∀ h ∈ L, h ∈ pre ∧ C h = true) → ∀ φ : Reg P → ℂ,
        res S (run (MB P H) L φ) = run (MB P H) L (res S φ) := by
      intro L
      induction L with
      | nil => intro _ φ; rfl
      | cons a L ih =>
        intro hL φ
        have ha := hL a List.mem_cons_self
        rw [run_cons, run_cons, ih (fun h hh => hL h (List.mem_cons_of_mem _ hh))]
        congr 1
        refine Loc.res_comm (lg_loc P orc a) S (fun f f' hff => ?_) φ
        have : (fun j => f (Sum.inr (inp j))) = (fun j => f' (Sum.inr (inp j))) := by
          funext j
          refine hff _ (fun ht => ?_)
          rw [touches_map] at ht
          obtain ⟨c, e, hc⟩ := ht
          cases Sum.inr_injective e
          have := hlast a ha.1 g (List.mem_singleton_self g) ha.2 ⟨inp j, hc, hg j⟩
          rw [hgC] at this
          exact Bool.false_ne_true this
        simp only [hS, this]
    have hmemC : ∀ h ∈ pre.filter C, h ∈ pre ∧ C h = true := by
      intro h hh
      exact List.mem_filter.1 hh
    rw [hre, hcomm _ hmemC,
      normSq_run (MB P H) _ (fun a ha => lg_iso P orc a (hwf a (hmemC a ha).1)), hNu x]
    have hinv : ∀ f : Reg P, S (f + shiftV P ch x) ↔ S f := by
      intro f
      have : (fun j => (f + shiftV P ch x) (Sum.inr (inp j))) =
          (fun j => f (Sum.inr (inp j))) := by
        funext j
        have h0 : shiftV P ch x (Sum.inr (inp j)) = 0 := by
          refine hv0 x _ (fun k hk => ?_)
          have := hch g (List.mem_append_right _ (List.mem_singleton_self g)) k (hk ▸ hg j)
          rw [hgC] at this
          exact Bool.false_ne_true this
        rw [Pi.add_apply, h0, add_zero]
      simp only [hS, this]
    have e : res S (fun f => u (f + shiftV P ch x)) =
        fun f => res S u (f + shiftV P ch x) := by
      funext f
      simp only [res, hinv f]
    rw [e]
    exact normSq_comp_equiv (Equiv.addRight (shiftV P ch x)) (res S u)
  simp_rw [step]
  have hunorm : normSq u = 1 := by
    rw [hu, normSq_run (MB P H) _ (fun a ha => lg_iso P orc a (hwf a (hNmem a ha).1)), hψ₀]
  refine le_of_eq ?_
  rw [← hunorm]
  simp_rw [normSq_res]
  rw [Finset.sum_comm]
  unfold normSq
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [Finset.sum_eq_single ((fun j => f (Sum.inr (inp j))) - w)]
  · rw [if_pos (by simp)]
  · intro x _ hx
    rw [if_neg]
    intro h
    apply hx
    rw [h, add_sub_cancel_right]
  · simp

open Classical in
/-- The weight of the `i`-th gate: how much amplitude it sends to the reprogrammed input. -/
noncomputable def wt (H : Bits (Fin l) → Bits (Fin m)) (xl xr : Bits (Fin l))
    (i : Fin P.gates.length) : ℝ :=
  match P.gates[i].gate with
  | .query _ inp _ =>
    if InReprogRegion tl tr P.gates[i].pos P.gates[i].time then 0
    else normSq (res (fun f : Reg P => (fun j => f (Sum.inr (inp j))) = xl + xr)
      (run (MB P H) (P.gates.take i) (init31 P xl xr)))
  | _ => 0

lemma wt_nonneg (H : Bits (Fin l) → Bits (Fin m)) (xl xr : Bits (Fin l))
    (i : Fin P.gates.length) : 0 ≤ wt P H xl xr i := by
  have : ∀ (S : Reg P → Prop) [DecidablePred S] (φ : Reg P → ℂ), 0 ≤ normSq (res S φ) := by
    intro S _ φ
    exact Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  unfold wt
  split
  · split_ifs
    · exact le_rfl
    · exact this _ _
  · exact le_rfl

include hv in
lemma dist_bound (H : Bits (Fin l) → Bits (Fin m)) (xl xr : Bits (Fin l)) (y : Bits (Fin m)) :
    nv (psiP P H xl xr y - psiR P (Function.update H (xl + xr) y) xl xr) ≤
      ∑ i, 2 * Real.sqrt (wt P (Function.update H (xl + xr) y) xl xr i) := by
  classical
  set H' := Function.update H (xl + xr) y with hH'
  unfold psiP psiR
  refine hybrid (MA P H (xl + xr) y) (MB P H') P.gates
    (fun g hg => lg_iso P _ g (hv.wellFormed g hg)) _ _ (fun i => ?_)
  have hmem : P.gates[i] ∈ P.gates := List.getElem_mem _
  have hwf := wf_map P _ (hv.wellFormed _ hmem)
  set φ := run (MB P H') (P.gates.take i) (init31 P xl xr) with hφ
  unfold wt
  rw [← hφ]
  unfold MA MB Prover.lgMat
  generalize P.gates[i] = g at hwf ⊢
  obtain ⟨p, t, gate⟩ := g
  cases gate with
  | one c U => simp [Gate.map, Gate.mat, nv_zero]
  | two c₁ c₂ U => simp [Gate.map, Gate.mat, nv_zero]
  | query k inp out =>
    simp only [Gate.map, Gate.mat]
    by_cases hr : InReprogRegion tl tr p t
    · have e : (fun q => if InReprogRegion tl tr p t ∧ q = xl + xr then y else H q) = H' := by
        funext q
        simp [hr, hH', Function.update_apply]
      rw [e, sub_self, nv_zero, if_pos hr, Real.sqrt_zero, mul_zero]
    · have e : (fun q => if InReprogRegion tl tr p t ∧ q = xl + xr then y else H q) = H := by
        funext q
        simp [hr]
      rw [e, if_neg hr, ← nv_eq_sqrt]
      refine query_diff H H' (Sum.inr ∘ inp) (Sum.inr ∘ out) hwf (fun q => q = xl + xr)
        (fun q hq => ?_) φ
      rw [hH', Function.update_of_ne hq]

include hv in
lemma wt_sum (H : Bits (Fin l) → Bits (Fin m)) (i : Fin P.gates.length) :
    ∑ xl : Bits (Fin l), ∑ xr : Bits (Fin l), wt P H xl xr i ≤ (Fintype.card (Bits (Fin l)) : ℝ) := by
  classical
  have hcard : ∑ _x : Bits (Fin l), (1 : ℝ) = (Fintype.card (Bits (Fin l)) : ℝ) := by simp
  have hmem : P.gates[i] ∈ P.gates := List.getElem_mem _
  have hsplit : P.gates = P.gates.take i ++ P.gates[i] :: P.gates.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i.1 P.gates, List.drop_eq_getElem_cons i.2]
    rfl
  have hsub : (P.gates.take i ++ [P.gates[i]]).Sublist P.gates := by
    conv_rhs => rw [hsplit]
    exact List.Sublist.append_left (List.Sublist.cons_cons _ (List.nil_sublist _)) _
  have hsorted := hv.sorted.sublist hsub
  have hinmem : ∀ h ∈ P.gates.take i ++ [P.gates[i]], h ∈ P.gates := fun h hh => hsub.subset hh
  have hwf : ∀ h ∈ P.gates.take i, h.gate.WellFormed :=
    fun h hh => hv.wellFormed h (List.mem_of_mem_take hh)
  have move : ∀ a b : LG P, a ∈ P.gates → b ∈ P.gates → ∀ c, a.gate.Touches c →
      b.gate.Touches c → a.time ≤ b.time → |b.pos - a.pos| ≤ b.time - a.time := by
    intro a b ha hb c hca hcb hab
    have h := (hv.traj_lip c).dist_le_mul b.time a.time
    rw [hv.colocated b hb c hcb, hv.colocated a ha c hca, NNReal.coe_one, one_mul,
      Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hab)] at h
    exact h
  cases hgate : P.gates[i].gate with
  | one c U =>
    have : ∀ xl xr, wt P H xl xr i = 0 := fun xl xr => by unfold wt; rw [hgate]
    simp [this]
  | two c₁ c₂ U =>
    have : ∀ xl xr, wt P H xl xr i = 0 := fun xl xr => by unfold wt; rw [hgate]
    simp [this]
  | query k inp out =>
    by_cases hr : InReprogRegion tl tr P.gates[i].pos P.gates[i].time
    · have : ∀ xl xr, wt P H xl xr i = 0 := fun xl xr => by
        unfold wt; rw [hgate]; exact if_pos hr
      simp [this]
    have hw : ∀ xl xr, wt P H xl xr i =
        normSq (res (fun f : Reg P => (fun j => f (Sum.inr (inp j))) = xl + xr)
          (run (MB P H) (P.gates.take i) (init31 P xl xr))) := fun xl xr => by
      unfold wt; rw [hgate]; exact if_neg hr
    have htouch : ∀ j, P.gates[i].gate.Touches (inp j) := fun j => by
      rw [hgate]; exact Or.inl ⟨j, rfl⟩
    unfold InReprogRegion at hr
    rcases not_and_or.1 hr with hr | hr
    · rw [Finset.sum_comm, ← hcard]
      refine Finset.sum_le_sum (fun xr _ => ?_)
      simp_rw [hw]
      refine light P H (P.gates.take i) P.gates[i] inp htouch
        (fun h => decide (h.pos + 1 ≤ h.time - tl)) (P.chalL 0) hwf ?_ ?_ ?_
        (fun x => init31 P x xr) (init31 P 0 xr) (fun x => init_shiftL P hv x xr)
        (normSq_init P hv _ _) xr
      · refine hsorted.imp_of_mem (fun {a b} ha hb hab hCa hc => ?_)
        obtain ⟨c, hca, hcb⟩ := hc
        have := (abs_le.1 (move a b (hinmem a ha) (hinmem b hb) c hca hcb hab)).2
        simp only [decide_eq_true_eq] at hCa ⊢
        linarith
      · intro h hh j ht
        have hP := hinmem h hh
        have h1 : tl ≤ h.time := hv.chalL_after h hP 0 j ht
        have h2 : h.pos = lightL tl h.time := by
          rw [← hv.colocated h hP _ ht]
          exact hv.chalL_traj 0 j h.time
        have h3 : lightL tl h.time ≤ -1 + (h.time - tl) :=
          max_le (by linarith) (min_le_right _ _)
        simp only [decide_eq_true_eq]
        linarith
      · exact decide_eq_false hr
    · rw [← hcard]
      refine Finset.sum_le_sum (fun xl _ => ?_)
      refine le_trans (le_of_eq (Finset.sum_congr rfl (fun xr _ =>
        show wt P H xl xr i = normSq (res (fun f : Reg P => (fun j => f (Sum.inr (inp j))) = xr + xl)
          (run (MB P H) (P.gates.take i) (init31 P xl xr))) by rw [hw, add_comm]))) ?_
      refine light P H (P.gates.take i) P.gates[i] inp htouch
        (fun h => decide (1 - h.pos ≤ h.time - tr)) (P.chalR 0) hwf ?_ ?_ ?_
        (fun x => init31 P xl x) (init31 P xl 0) (fun x => init_shiftR P hv xl x)
        (normSq_init P hv _ _) xl
      · refine hsorted.imp_of_mem (fun {a b} ha hb hab hCa hc => ?_)
        obtain ⟨c, hca, hcb⟩ := hc
        have := (abs_le.1 (move a b (hinmem a ha) (hinmem b hb) c hca hcb hab)).1
        simp only [decide_eq_true_eq] at hCa ⊢
        linarith
      · intro h hh j ht
        have hP := hinmem h hh
        have h1 : tr ≤ h.time := hv.chalR_after h hP 0 j ht
        have h2 : h.pos = lightR tr h.time := by
          rw [← hv.colocated h hP _ ht]
          exact hv.chalR_traj 0 j h.time
        have h3 : 1 - (h.time - tr) ≤ lightR tr h.time := by
          unfold lightR
          rw [min_eq_right (by linarith)]
          exact le_max_right _ _
        simp only [decide_eq_true_eq]
        linarith
      · exact decide_eq_false hr

include hv in
lemma main (E : Matrix (Reg P) (Reg P) ℂ) (hE : IsEffect E) :
    |(E * (rhoReal31 P - rhoReprog31 P)).trace.re| ≤
      4 * (P.gates.length : ℝ) * Real.sqrt (((2 : ℝ) ^ l)⁻¹) := by
  classical
  let Ω₁ := (Bits (Fin l) → Bits (Fin m)) × Bits (Fin l) × Bits (Fin l)
  let Ω₂ := (Bits (Fin l) → Bits (Fin m)) × Bits (Fin l) × Bits (Fin l) × Bits (Fin m)
  let f : Ω₂ → Ω₂ := fun ω =>
    (Function.update ω.1 (ω.2.1 + ω.2.2.1) ω.2.2.2, ω.2.1, ω.2.2.1, ω.1 (ω.2.1 + ω.2.2.1))
  have hf : Function.Involutive f := by
    rintro ⟨H, a, b, y⟩
    simp [f]
  let e : Ω₂ ≃ Ω₂ := ⟨f, f, hf, hf⟩
  let Q : (Reg P → ℂ) → ℝ := fun a => (E * proj a).trace.re
  have htr : ∀ {Ω : Type} [Fintype Ω] (F : Ω → Reg P → ℂ),
      (E * avgMat (fun ω => proj (F ω))).trace.re =
        (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, Q (F ω) := by
    intro Ω _ F
    unfold avgMat
    rw [Matrix.mul_smul, trace_smul, Matrix.mul_sum, trace_sum, smul_eq_mul]
    have : ((Fintype.card Ω : ℂ))⁻¹ = (((Fintype.card Ω : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul, Complex.re_sum]
  have hreal : rhoReal31 P = avgMat (fun ω : Ω₁ => proj (psiR P ω.1 ω.2.1 ω.2.2)) := by
    unfold rhoReal31 psiR
    simp only [finalState_eq]
    rfl
  have hrep : rhoReprog31 P =
      avgMat (fun ω : Ω₂ => proj (psiP P ω.1 ω.2.1 ω.2.2.1 ω.2.2.2)) := by
    unfold rhoReprog31 psiP
    simp only [finalState_eq]
    rfl
  set n₂ : ℝ := (Fintype.card Ω₂ : ℝ) with hn₂
  have hn₂pos : 0 < n₂ := by
    rw [hn₂]
    exact_mod_cast Fintype.card_pos (α := Ω₂)
  set Y : ℝ := (Fintype.card (Bits (Fin m)) : ℝ) with hY
  have hYpos : 0 < Y := by
    rw [hY]; exact_mod_cast Fintype.card_pos (α := Bits (Fin m))
  have hcard : n₂ = (Fintype.card Ω₁ : ℝ) * Y := by
    rw [hn₂, hY]
    have : Fintype.card Ω₂ = Fintype.card Ω₁ * Fintype.card (Bits (Fin m)) := by
      simp only [Ω₁, Ω₂, Fintype.card_prod]; ring
    rw [this, Nat.cast_mul]
  have hsum12 : ∀ F : Ω₁ → ℝ, ∑ ω : Ω₂, F (ω.1, ω.2.1, ω.2.2.1) = Y * ∑ ω : Ω₁, F ω := by
    intro F
    simp only [Ω₁, Ω₂, hY, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Finset.mul_sum]
  have havg : ∀ F : Ω₁ → ℝ, (Fintype.card Ω₁ : ℝ)⁻¹ * ∑ ω, F ω =
      n₂⁻¹ * ∑ ω : Ω₂, F ((e ω).1, (e ω).2.1, (e ω).2.2.1) := by
    intro F
    rw [Equiv.sum_comp e (fun ω => F (ω.1, ω.2.1, ω.2.2.1)), hsum12, hcard]
    field_simp
  have hdiff : (E * (rhoReal31 P - rhoReprog31 P)).trace.re =
      n₂⁻¹ * ∑ ω : Ω₂, (Q (psiR P (e ω).1 (e ω).2.1 (e ω).2.2.1) -
        Q (psiP P ω.1 ω.2.1 ω.2.2.1 ω.2.2.2)) := by
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re, hreal, hrep, htr, htr, ← hn₂,
      havg (fun ω => Q (psiR P ω.1 ω.2.1 ω.2.2)), Finset.sum_sub_distrib, mul_sub]
  set s : ℝ := Real.sqrt (((2 : ℝ) ^ l)⁻¹) with hs
  have hpt : ∀ ω : Ω₂, |Q (psiR P (e ω).1 (e ω).2.1 (e ω).2.2.1) -
        Q (psiP P ω.1 ω.2.1 ω.2.2.1 ω.2.2.2)| ≤
      ∑ i, 4 * Real.sqrt (wt P (e ω).1 (e ω).2.1 (e ω).2.2.1 i) := by
    intro ω
    refine le_trans (effect_diff E hE _ _ (nv_init_run P hv _ _ _) (nv_init_run P hv _ _ _)) ?_
    have h : nv (psiP P ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 - psiR P (e ω).1 (e ω).2.1 (e ω).2.2.1) ≤
        ∑ i, 2 * Real.sqrt (wt P (e ω).1 (e ω).2.1 (e ω).2.2.1 i) :=
      dist_bound P hv ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
    have hsym : ∀ a b : Reg P → ℂ, nv (a - b) = nv (b - a) := by
      intro a b
      simp only [nv, WithLp.toLp_sub, norm_sub_rev]
    rw [hsym]
    refine le_trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)) ?_
    rw [Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl (fun i _ => by ring))
  have hgate : ∀ i : Fin P.gates.length,
      n₂⁻¹ * ∑ ω : Ω₂, Real.sqrt (wt P (e ω).1 (e ω).2.1 (e ω).2.2.1 i) ≤ s := by
    intro i
    rw [← havg (fun ω => Real.sqrt (wt P ω.1 ω.2.1 ω.2.2 i))]
    set n₁ : ℝ := (Fintype.card Ω₁ : ℝ) with hn₁
    have hn₁pos : 0 < n₁ := by
      rw [hn₁]; exact_mod_cast Fintype.card_pos (α := Ω₁)
    set X : ℝ := (Fintype.card (Bits (Fin l)) : ℝ) with hX
    have hXpos : 0 < X := by
      rw [hX]; exact_mod_cast Fintype.card_pos (α := Bits (Fin l))
    have hX2 : X = (2 : ℝ) ^ l := by
      simp [hX]
    set K : ℝ := (Fintype.card (Bits (Fin l) → Bits (Fin m)) : ℝ) with hK
    have hn₁eq : n₁ = K * (X * X) := by
      rw [hn₁, hK, hX]
      simp only [Ω₁, Fintype.card_prod]
      push_cast; ring
    have htot : ∑ ω : Ω₁, wt P ω.1 ω.2.1 ω.2.2 i ≤ K * X := by
      simp only [Ω₁, Fintype.sum_prod_type]
      refine le_trans (Finset.sum_le_sum (fun H _ => wt_sum P hv H i)) (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcs : (∑ ω : Ω₁, Real.sqrt (wt P ω.1 ω.2.1 ω.2.2 i)) ^ 2 ≤
        n₁ * ∑ ω : Ω₁, wt P ω.1 ω.2.1 ω.2.2 i := by
      refine le_trans sq_sum_le_card_mul_sum_sq (le_of_eq ?_)
      rw [Finset.card_univ, ← hn₁]
      congr 1
      exact Finset.sum_congr rfl (fun ω _ => Real.sq_sqrt (wt_nonneg P _ _ _ _))
    rw [hs, ← hX2]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow]
    refine le_trans (mul_le_mul_of_nonneg_left
      (le_trans hcs (mul_le_mul_of_nonneg_left htot hn₁pos.le)) (sq_nonneg _)) (le_of_eq ?_)
    have hKpos : 0 < K := by
      rw [hK]; exact_mod_cast Fintype.card_pos (α := Bits (Fin l) → Bits (Fin m))
    rw [hn₁eq]
    field_simp
  rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.2 hn₂pos.le)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun ω _ => hpt ω)))
    (inv_nonneg.2 hn₂pos.le)) ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum (g := fun _ : Fin P.gates.length => 4 * s)
    (fun i _ => ?_)) (le_of_eq ?_)
  · rw [← Finset.mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hgate i) (by norm_num)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

end Experiment

lemma negl (p : ℕ → ℕ) (hp : PPADSIS.SubexpSIS.PolyBounded p) :
    PPADSIS.SubexpSIS.Negligible (fun l => 4 * (p l : ℝ) * Real.sqrt (((2 : ℝ) ^ l)⁻¹)) := by
  obtain ⟨k, hk⟩ := hp
  refine ⟨fun l => by positivity, fun c hc => ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_ge c
  set r : ℝ := Real.sqrt (2⁻¹) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 1 := by
    rw [hr, Real.sqrt_lt' one_pos]; norm_num
  have hpow : ∀ l : ℕ, Real.sqrt (((2 : ℝ) ^ l)⁻¹) = r ^ l := by
    intro l
    rw [← inv_pow]
    refine (Real.sqrt_eq_iff_eq_sq (by positivity) (pow_nonneg hr0 l)).2 ?_
    rw [← pow_mul, mul_comm l 2, pow_mul, hr, Real.sq_sqrt (by norm_num)]
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one (k + K) (r := r)
    (by rw [abs_of_nonneg hr0]; exact hr1)
  have ht' := ht.const_mul (4 * (3 : ℝ) ^ k)
  rw [mul_zero] at ht'
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (ht'.eventually_le_const (u := 1) one_pos)
  refine ⟨max N 1, fun l hl => ?_⟩
  have hl1 : 1 ≤ l := le_trans (le_max_right _ _) hl
  have hlpos : (0 : ℝ) < l := by exact_mod_cast hl1
  have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have h1 := hN l (le_trans (le_max_left _ _) hl)
  have hpl : (p l : ℝ) ≤ (3 : ℝ) ^ k * (l : ℝ) ^ k := by
    have h2 : p l ≤ (3 * l) ^ k := le_trans (hk l) (Nat.pow_le_pow_left (by omega) k)
    rw [← mul_pow]
    exact_mod_cast h2
  have hlc : (l : ℝ) ^ c ≤ (l : ℝ) ^ K := by
    rw [← Real.rpow_natCast (l : ℝ) K]
    exact Real.rpow_le_rpow_of_exponent_le hl1' hK
  beta_reduce
  rw [Real.rpow_neg hlpos.le, hpow, inv_eq_one_div, le_div_iff₀ (Real.rpow_pos_of_pos hlpos c)]
  refine le_trans ?_ h1
  calc 4 * (p l : ℝ) * r ^ l * (l : ℝ) ^ c
      ≤ 4 * ((3 : ℝ) ^ k * (l : ℝ) ^ k) * r ^ l * (l : ℝ) ^ K := by
        refine mul_le_mul ?_ hlc (Real.rpow_nonneg hlpos.le _) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpl (by norm_num))
          (pow_nonneg hr0 _)
    _ = 4 * (3 : ℝ) ^ k * ((l : ℝ) ^ (k + K) * r ^ l) := by rw [pow_add]; ring

end QubitTracking.Dev.Q713B31

namespace QubitTracking

theorem chk_lemma_3_1 (m : ℕ → ℕ) (hm : PPADSIS.SubexpSIS.PolyBounded m) (hml : ∀ l, l ≤ m l)
    (tl tr : ℕ → ℝ) (P : (l : ℕ) → Prover31 l (m l) (tl l) (tr l)) (hP : IsQPT P) :
    ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
      ∀ l, TDLe (rhoReal31 (P l)) (rhoReprog31 (P l)) (ν l) := by
  obtain ⟨p, hp, h⟩ := hP
  refine ⟨_, Dev.Q713B31.negl p hp, fun l E hE => ?_⟩
  refine le_trans (Dev.Q713B31.main (P l) (h l).1 E hE) ?_
  have : ((P l).gates.length : ℝ) ≤ (p l : ℝ) := by exact_mod_cast (h l).2
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num))
    (Real.sqrt_nonneg _)

end QubitTracking
end

theorem solution : type_of% @QubitTracking.chk_lemma_3_1 := @QubitTracking.chk_lemma_3_1
