-- Prove2me | solution 1 for SATotalCoeffLB.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:16:42.156675+00:00
-- url     : https://prove2.me/submissions/dbb1b4ef-e1d7-412c-93ee-8cd689dd680a

import Mathlib
import Theorems.hex_ca.hex_0f.Thm_SATotalCoeffLB_L15_kassabov_word_bound
import Theorems.hex_60.hex_1b.Thm_SATotalCoeffLB_L15_lossless_expander_exists
import Theorems.hex_c6.hex_22.Thm_SATotalCoeffLB_L15_expander_code_agreement
import Theorems.hex_40.hex_05.Thm_SATotalCoeffLB_L15_quad_complex_distance
import Theorems.hex_bc.hex_a6.Thm_SATotalCoeffLB_L15_quad_complex_ltc
set_option linter.unusedSectionVars false
namespace L15Asm
lemma card_SL_ge (s : ℕ) :
    s ≤ Fintype.card (Matrix.SpecialLinearGroup (Fin (3 * s)) (ZMod 2)) := by
  let f : Equiv.Perm (Fin (3 * s)) → Matrix.SpecialLinearGroup (Fin (3 * s)) (ZMod 2) :=
    fun σ => ⟨σ.permMatrix (ZMod 2), by
      rw [Matrix.det_permutation]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]⟩
  have hf : Function.Injective f := by
    intro σ τ hστ
    have h2 : σ.permMatrix (ZMod 2) = τ.permMatrix (ZMod 2) := congrArg Subtype.val hστ
    ext i
    have h3 := congrFun (congrFun h2 i) (σ i)
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply] at h3
    simp [h3]
  calc s ≤ 3 * s := by omega
    _ ≤ (3 * s).factorial := Nat.self_le_factorial _
    _ = Fintype.card (Equiv.Perm (Fin (3 * s))) := by simp [Fintype.card_perm]
    _ ≤ _ := Fintype.card_le_of_injective f hf
section gen
variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {A : Type} [Fintype A] [DecidableEq A]
  {R : Type} [Fintype R] [DecidableEq R] (φ : A → G) (h : Matrix R A (ZMod 2))
def view (ι : Fin 2) (v : G) (a b : A) : G × A × A :=
  if ι = 0 then (v, a, b) else ((φ a)⁻¹ * v * (φ b)⁻¹, a, b)
def H0 : Matrix (Fin 2 × G × (A × R ⊕ A × R)) (G × A × A) (ZMod 2) := fun ρ q =>
  Sum.elim (fun p : A × R => ∑ b, if view φ ρ.1 ρ.2.1 p.1 b = q then h p.2 b else 0)
    (fun p : A × R => ∑ a, if view φ ρ.1 ρ.2.1 a p.1 = q then h p.2 a else 0) ρ.2.2
lemma H0_mulVec_inl (X : G × A × A → ZMod 2) (ι : Fin 2) (v : G) (a : A) (k : R) :
    (H0 φ h).mulVec X (ι, v, Sum.inl (a, k)) = ∑ b, h k b * X (view φ ι v a b) := by
  simp only [Matrix.mulVec, dotProduct, H0, Sum.elim_inl, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]
lemma H0_mulVec_inr (X : G × A × A → ZMod 2) (ι : Fin 2) (v : G) (b : A) (k : R) :
    (H0 φ h).mulVec X (ι, v, Sum.inr (b, k)) = ∑ a, h k a * X (view φ ι v a b) := by
  simp only [Matrix.mulVec, dotProduct, H0, Sum.elim_inr, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]
lemma view_zero (v : G) (a b : A) : view φ 0 v a b = (v, a, b) := by simp [view]
lemma view_one (v : G) (a b : A) : view φ 1 v a b = ((φ a)⁻¹ * v * (φ b)⁻¹, a, b) := by
  simp [view]
lemma vertex_ok_iff (X : G × A × A → ZMod 2) (ι : Fin 2) (v : G) :
    ((∀ a, h.mulVec (fun b => X (view φ ι v a b)) = 0) ∧
      ∀ b, h.mulVec (fun a => X (view φ ι v a b)) = 0) ↔
    ∀ p : A × R ⊕ A × R, (H0 φ h).mulVec X (ι, v, p) = 0 := by
  constructor
  · rintro ⟨h1, h2⟩ (⟨a, k⟩ | ⟨b, k⟩)
    · rw [H0_mulVec_inl]; exact congrFun (h1 a) k
    · rw [H0_mulVec_inr]; exact congrFun (h2 b) k
  · intro hp
    refine ⟨fun a => funext fun k => ?_, fun b => funext fun k => ?_⟩
    · have := hp (Sum.inl (a, k)); rw [H0_mulVec_inl] at this; simpa [Matrix.mulVec, dotProduct] using this
    · have := hp (Sum.inr (b, k)); rw [H0_mulVec_inr] at this; simpa [Matrix.mulVec, dotProduct] using this
lemma colweight_le (q : G × A × A) :
    (Finset.univ.filter fun ρ => H0 φ h ρ q ≠ 0).card ≤ 4 * Fintype.card R := by
  classical
  let vOf : Fin 2 → G := fun ι => if ι = 0 then q.1 else φ q.2.1 * q.1 * φ q.2.2
  let F : Fin 2 × Fin 2 × R → Fin 2 × G × (A × R ⊕ A × R) := fun x =>
    (x.1, vOf x.1, if x.2.1 = 0 then Sum.inl (q.2.1, x.2.2) else Sum.inr (q.2.2, x.2.2))
  have hsub : (Finset.univ.filter fun ρ => H0 φ h ρ q ≠ 0) ⊆ Finset.univ.image F := by
    intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    obtain ⟨ι, v, p⟩ := ρ
    have key : ∀ a b, view φ ι v a b = q → v = vOf ι ∧ a = q.2.1 ∧ b = q.2.2 := by
      intro a b hab
      obtain ⟨g', a', b'⟩ := q
      fin_cases ι
      · simp [view] at hab; obtain ⟨rfl, rfl, rfl⟩ := hab; simp [vOf]
      · simp [view] at hab; obtain ⟨h1, rfl, rfl⟩ := hab
        refine ⟨?_, rfl, rfl⟩
        simp [vOf, ← h1]; group
    rcases p with ⟨a, k⟩ | ⟨b, k⟩
    · simp only [H0, Sum.elim_inl] at hρ
      obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hρ
      have hv : view φ ι v a b = q := by by_contra hc; simp [hc] at hb
      obtain ⟨rfl, rfl, -⟩ := key a b hv
      exact ⟨(ι, 0, k), by simp [F]⟩
    · simp only [H0, Sum.elim_inr] at hρ
      obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hρ
      have hv : view φ ι v a b = q := by by_contra hc; simp [hc] at ha
      obtain ⟨rfl, -, rfl⟩ := key a b hv
      exact ⟨(ι, 1, k), by simp [F]⟩
  calc _ ≤ (Finset.univ.image F).card := Finset.card_le_card hsub
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = 4 * Fintype.card R := by simp; ring
end gen
end L15Asm
set_option linter.unusedSectionVars false
open SATotalCoeffLB.L15
namespace L15Asm
lemma zmod2_add_ne_zero_iff (a b : ZMod 2) : a + b ≠ 0 ↔ a ≠ b := by
  revert a b; decide
lemma ham_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (F : α → ZMod 2) :
    hammingNorm (fun i => F (e.symm i)) = (Finset.univ.filter fun a => F a ≠ 0).card := by
  unfold hammingNorm
  apply Finset.card_bij (fun i _ => e.symm i)
  · intro i hi; simpa using hi
  · intro i _ j _ hij; exact e.symm.injective hij
  · intro a ha; exact ⟨e a, by simpa using ha, by simp⟩
lemma build {G : Type} [Group G] [Fintype G] [DecidableEq G] (r : ℕ) (hr : 1 ≤ r)
    (φ : Fin (6 * r) → G) (h : Matrix (Fin r) (Fin (6 * r)) (ZMod 2)) (lam δe κ₀ : ℝ)
    (hlam : 0 ≤ lam)
    (hL : ∀ u v : G → ℝ, ∑ g, u g = 0 → ∑ g, v g = 0 →
      |∑ g, ∑ a, u g * v (φ a * g)| ≤
        lam * Fintype.card (Fin (6 * r)) * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2))
    (hR : ∀ u v : G → ℝ, ∑ g, u g = 0 → ∑ g, v g = 0 →
      |∑ g, ∑ a, u g * v (g * φ a)| ≤
        lam * Fintype.card (Fin (6 * r)) * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2))
    (hδe : 0 < δe) (hκ₀ : 0 < κ₀)
    (hd : ∀ z : Fin (6 * r) → ZMod 2, h.mulVec z = 0 → z ≠ 0 →
      δe * (6 * r : ℕ) ≤ ((Finset.univ.filter fun i => z i ≠ 0).card : ℝ))
    (hagr : ∀ w₁ w₂ : Fin (6 * r) → Fin (6 * r) → ZMod 2,
      (∀ a, h.mulVec (w₁ a) = 0) → (∀ b, h.mulVec (fun a => w₂ a b) = 0) →
      ∃ w : Fin (6 * r) → Fin (6 * r) → ZMod 2,
        (∀ a, h.mulVec (w a) = 0) ∧ (∀ b, h.mulVec (fun a => w a b) = 0) ∧
        κ₀ * (6 * r : ℕ) *
            (((Finset.univ.filter fun a => w₁ a ≠ w a).card : ℝ) +
              ((Finset.univ.filter fun b => (fun a => w₂ a b) ≠ (fun a => w a b)).card : ℝ)) ≤
          ((Finset.univ.filter fun p : Fin (6 * r) × Fin (6 * r) =>
            w₁ p.1 p.2 ≠ w₂ p.1 p.2).card : ℝ))
    (hc : lam < κ₀ / (8 + κ₀) * δe) :
    ∃ t : ℕ, ∃ H : Matrix (Fin t) (Fin (Fintype.card G * ((6 * r) * (6 * r)))) (ZMod 2),
      (t : ℝ) ≤ ((Fintype.card G * ((6 * r) * (6 * r)) : ℕ) : ℝ) ∧
      (∀ j, hammingNorm (fun i => H i j) ≤ 4 * r) ∧
      ((Fintype.card G * ((6 * r) * (6 * r)) : ℕ) : ℝ) / 3 ≤
        (Module.finrank (ZMod 2) (LinearMap.ker H.mulVecLin) : ℝ) ∧
      (∀ z, H.mulVec z = 0 → z ≠ 0 →
        δe * δe * (δe - lam) * ((Fintype.card G * ((6 * r) * (6 * r)) : ℕ) : ℝ) ≤
          (hammingNorm z : ℝ)) ∧
      ∀ z, ∃ c, H.mulVec c = 0 ∧
        (hammingNorm (z + c) : ℝ) ≤
          ((6 * r : ℕ) : ℝ) ^ 2 * (1 + 2 * ((6 * r : ℕ) : ℝ)) ^ 2 *
            (1 + 1 / (κ₀ / (8 + κ₀) * δe - lam)) * (hammingNorm (H.mulVec z) : ℝ) := by
  classical
  have : Nonempty (Fin (6 * r)) := ⟨⟨0, by omega⟩⟩
  set m := Fintype.card G * ((6 * r) * (6 * r)) with hmdef
  have hm : Fintype.card (G × Fin (6 * r) × Fin (6 * r)) = m := by
    simp [Fintype.card_prod, hmdef]
  let e1 : (G × Fin (6 * r) × Fin (6 * r)) ≃ Fin m := Fintype.equivFinOfCardEq hm
  set t := Fintype.card (Fin 2 × G × (Fin (6 * r) × Fin r ⊕ Fin (6 * r) × Fin r)) with htdef
  let e2 : (Fin 2 × G × (Fin (6 * r) × Fin r ⊕ Fin (6 * r) × Fin r)) ≃ Fin t :=
    Fintype.equivFin _
  let H : Matrix (Fin t) (Fin m) (ZMod 2) := Matrix.of fun i j => H0 φ h (e2.symm i) (e1.symm j)
  have hHv : ∀ z : Fin m → ZMod 2, ∀ i, H.mulVec z i = (H0 φ h).mulVec (z ∘ e1) (e2.symm i) := by
    intro z i
    simp only [Matrix.mulVec, dotProduct, H, Matrix.of_apply, Function.comp_apply]
    rw [← Equiv.sum_comp e1 (fun j => H0 φ h (e2.symm i) (e1.symm j) * z j)]
    simp
  have hHz0 : ∀ z : Fin m → ZMod 2, H.mulVec z = 0 ↔ (H0 φ h).mulVec (z ∘ e1) = 0 := by
    intro z
    constructor
    · intro hz; funext ρ
      have := congrFun hz (e2 ρ); rw [hHv] at this; simpa using this
    · intro hz; funext i; rw [hHv, hz]; rfl
  have hHam : ∀ z : Fin m → ZMod 2, hammingNorm (H.mulVec z) =
      (Finset.univ.filter fun ρ => (H0 φ h).mulVec (z ∘ e1) ρ ≠ 0).card := by
    intro z
    unfold hammingNorm
    apply Finset.card_bij (fun i _ => e2.symm i)
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; rwa [← hHv]
    · intro i _ j _ hij; exact e2.symm.injective hij
    · intro ρ hρ
      refine ⟨e2 ρ, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
      rw [hHv]; simpa using hρ
  let C₀ : Submodule (ZMod 2) (Fin (6 * r) → ZMod 2) := LinearMap.ker h.mulVecLin
  have hmem : ∀ z, z ∈ C₀ ↔ h.mulVec z = 0 := by
    intro z; simp [C₀]
  have hInC : ∀ X : G × Fin (6 * r) × Fin (6 * r) → ZMod 2,
      ((∀ g a, (fun b => X (g, a, b)) ∈ C₀) ∧ (∀ g b, (fun a => X (g, a, b)) ∈ C₀) ∧
        (∀ v a, (fun b => X ((φ a)⁻¹ * v * (φ b)⁻¹, a, b)) ∈ C₀) ∧
        (∀ v b, (fun a => X ((φ a)⁻¹ * v * (φ b)⁻¹, a, b)) ∈ C₀)) ↔
      (H0 φ h).mulVec X = 0 := by
    intro X
    simp only [hmem]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      funext ⟨ι, v, p⟩
      fin_cases ι
      · exact (vertex_ok_iff φ h X 0 v).1
          ⟨fun a => by simpa [view_zero] using h1 v a, fun b => by simpa [view_zero] using h2 v b⟩ p
      · exact (vertex_ok_iff φ h X 1 v).1
          ⟨fun a => by simpa [view_one] using h3 v a, fun b => by simpa [view_one] using h4 v b⟩ p
    · intro hX
      have h0 := fun v => (vertex_ok_iff φ h X 0 v).2 (fun p => congrFun hX (0, v, p))
      have h1 := fun v => (vertex_ok_iff φ h X 1 v).2 (fun p => congrFun hX (1, v, p))
      refine ⟨fun g a => ?_, fun g b => ?_, fun v a => ?_, fun v b => ?_⟩
      · simpa [view_zero] using (h0 g).1 a
      · simpa [view_zero] using (h0 g).2 b
      · simpa [view_one] using (h1 v).1 a
      · simpa [view_one] using (h1 v).2 b
  have hcardA : (Fintype.card (Fin (6 * r)) : ℝ) = ((6 * r : ℕ) : ℝ) := by simp
  have hd' : ∀ z ∈ C₀, z ≠ 0 →
      δe * Fintype.card (Fin (6 * r)) ≤ ((Finset.univ.filter fun a => z a ≠ 0).card : ℝ) := by
    intro z hz hz0; rw [hcardA]; exact hd z ((hmem z).1 hz) hz0
  have hagr' : ∀ w₁ w₂ : Fin (6 * r) → Fin (6 * r) → ZMod 2, (∀ a, w₁ a ∈ C₀) →
      (∀ b, (fun a => w₂ a b) ∈ C₀) →
      ∃ w : Fin (6 * r) → Fin (6 * r) → ZMod 2, (∀ a, w a ∈ C₀) ∧ (∀ b, (fun a => w a b) ∈ C₀) ∧
        κ₀ * Fintype.card (Fin (6 * r)) * (((Finset.univ.filter fun a => w₁ a ≠ w a).card : ℝ) +
          ((Finset.univ.filter fun b => (fun a => w₂ a b) ≠ (fun a => w a b)).card : ℝ)) ≤
        ((Finset.univ.filter fun p : Fin (6 * r) × Fin (6 * r) => w₁ p.1 p.2 ≠ w₂ p.1 p.2).card : ℝ) := by
    intro w₁ w₂ h1 h2
    obtain ⟨w, hw1, hw2, hle⟩ := hagr w₁ w₂ (fun a => (hmem _).1 (h1 a)) (fun b => (hmem _).1 (h2 b))
    refine ⟨w, fun a => (hmem _).2 (hw1 a), fun b => (hmem _).2 (hw2 b), ?_⟩
    rw [hcardA]; exact hle
  have hcardSq : ((Fintype.card G : ℝ) * Fintype.card (Fin (6 * r)) * Fintype.card (Fin (6 * r))) =
      ((m : ℕ) : ℝ) := by
    simp [hmdef]; ring
  refine ⟨t, H, ?_, ?_, ?_, ?_, ?_⟩
  · 
    have : t = Fintype.card G * (24 * r * r) := by
      simp [htdef, Fintype.card_prod, Fintype.card_sum]; ring
    rw [this]; simp only [hmdef]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card G),
      Nat.cast_nonneg (α := ℝ) r]
  · 
    intro j
    have := colweight_le φ h (e1.symm j)
    rw [Fintype.card_fin] at this
    show hammingNorm (fun i => H0 φ h (e2.symm i) (e1.symm j)) ≤ 4 * r
    rw [ham_equiv e2 (fun ρ => H0 φ h ρ (e1.symm j))]
    exact this
  · 
    have hrn := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
    rw [Module.finrank_fin_fun] at hrn
    have hle : Module.finrank (ZMod 2) (LinearMap.range H.mulVecLin) ≤ t := by
      have := Submodule.finrank_le (LinearMap.range H.mulVecLin)
      rwa [Module.finrank_fin_fun] at this
    have ht : t = Fintype.card G * (24 * r * r) := by
      simp [htdef, Fintype.card_prod, Fintype.card_sum]; ring
    have hmr : m = Fintype.card G * (36 * r * r) := by simp only [hmdef]; ring
    have : (m : ℝ) / 3 ≤ (m : ℝ) - t := by
      rw [ht, hmr]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card G),
        Nat.cast_nonneg (α := ℝ) r]
    have h2 : (m : ℝ) - t ≤ Module.finrank (ZMod 2) (LinearMap.ker H.mulVecLin) := by
      have : (m : ℝ) = (Module.finrank (ZMod 2) (LinearMap.range H.mulVecLin) : ℝ) +
          Module.finrank (ZMod 2) (LinearMap.ker H.mulVecLin) := by exact_mod_cast hrn.symm
      have hle' : (Module.finrank (ZMod 2) (LinearMap.range H.mulVecLin) : ℝ) ≤ t := by exact_mod_cast hle
      linarith
    linarith
  · 
    intro z hz hz0
    have hX := (hInC (z ∘ e1)).2 ((hHz0 z).1 hz)
    have hx0 : (fun g a b => (z ∘ e1) (g, a, b)) ≠ 0 := by
      intro hzero; apply hz0; funext j
      have := congrFun (congrFun (congrFun hzero (e1.symm j).1) (e1.symm j).2.1) (e1.symm j).2.2
      simpa using this
    have hD := quad_complex_distance φ lam hlam hR C₀ δe hd' (fun g a b => (z ∘ e1) (g, a, b))
      hX hx0
    rw [hcardSq] at hD
    refine le_trans hD (le_of_eq ?_)
    norm_cast
    unfold hammingNorm
    apply Finset.card_bij (fun q _ => e1 q)
    · intro q hq; simpa using hq
    · intro q _ q' _ hqq; exact e1.injective hqq
    · intro j hj; exact ⟨e1.symm j, by simpa using hj, by simp⟩
  · 
    intro z
    obtain ⟨y, hy, hle⟩ := quad_complex_ltc φ lam hlam hL hR C₀ δe κ₀ hδe hκ₀ hd' hagr' hc
      (fun g a b => (z ∘ e1) (g, a, b))
    let Y : G × Fin (6 * r) × Fin (6 * r) → ZMod 2 := fun q => y q.1 q.2.1 q.2.2
    have hY : (H0 φ h).mulVec Y = 0 := (hInC Y).1 hy
    refine ⟨Y ∘ e1.symm, ?_, ?_⟩
    · rw [hHz0]; simpa [Function.comp_def] using hY
    · have e_ham : hammingNorm (z + Y ∘ e1.symm) =
          (Finset.univ.filter fun p : G × Fin (6 * r) × Fin (6 * r) =>
            (fun g a b => (z ∘ e1) (g, a, b)) p.1 p.2.1 p.2.2 ≠ y p.1 p.2.1 p.2.2).card := by
        unfold hammingNorm
        apply Finset.card_bij (fun j _ => e1.symm j)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
            Function.comp_apply] at hj ⊢
          rw [zmod2_add_ne_zero_iff] at hj; simpa [Y] using hj
        · intro j _ j' _ hjj; exact e1.symm.injective hjj
        · intro q hq
          refine ⟨e1 q, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
            Function.comp_apply] at hq ⊢
          rw [zmod2_add_ne_zero_iff]; simpa [Y] using hq
      have hzeta : (((Finset.univ.filter fun g =>
              ¬ ((∀ a, (fun b => (z ∘ e1) (g, a, b)) ∈ C₀) ∧
                ∀ b, (fun a => (z ∘ e1) (g, a, b)) ∈ C₀)).card : ℝ) +
            ((Finset.univ.filter fun v =>
              ¬ ((∀ a, (fun b => (z ∘ e1) ((φ a)⁻¹ * v * (φ b)⁻¹, a, b)) ∈ C₀) ∧
                ∀ b, (fun a => (z ∘ e1) ((φ a)⁻¹ * v * (φ b)⁻¹, a, b)) ∈ C₀)).card : ℝ)) ≤
          (hammingNorm (H.mulVec z) : ℝ) := by
        rw [hHam]
        set X := z ∘ e1 with hXdef
        let S := Finset.univ.filter fun ρ => (H0 φ h).mulVec X ρ ≠ 0
        let T0 := Finset.univ.filter fun g : G =>
          ¬ ((∀ a, (fun b => X (g, a, b)) ∈ C₀) ∧ ∀ b, (fun a => X (g, a, b)) ∈ C₀)
        let T1 := Finset.univ.filter fun v : G =>
          ¬ ((∀ a, (fun b => X ((φ a)⁻¹ * v * (φ b)⁻¹, a, b)) ∈ C₀) ∧
            ∀ b, (fun a => X ((φ a)⁻¹ * v * (φ b)⁻¹, a, b)) ∈ C₀)
        have hsub : (T0.map ⟨fun g => ((0 : Fin 2), g), fun _ _ h => by simpa using h⟩) ∪
            (T1.map ⟨fun g => ((1 : Fin 2), g), fun _ _ h => by simpa using h⟩) ⊆
            S.image (fun ρ => (ρ.1, ρ.2.1)) := by
          intro p hp
          simp only [Finset.mem_union, Finset.mem_map] at hp
          simp only [Finset.mem_image]
          rcases hp with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
          · simp only [T0, Finset.mem_filter, Finset.mem_univ, true_and, hmem] at hg
            have : ¬ ∀ p, (H0 φ h).mulVec X (0, g, p) = 0 := by
              rw [← vertex_ok_iff]; simpa [view_zero] using hg
            push Not at this
            obtain ⟨p, hp⟩ := this
            exact ⟨(0, g, p), by simpa [S] using hp, rfl⟩
          · simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and, hmem] at hg
            have : ¬ ∀ p, (H0 φ h).mulVec X (1, g, p) = 0 := by
              rw [← vertex_ok_iff]; simpa [view_one] using hg
            push Not at this
            obtain ⟨p, hp⟩ := this
            exact ⟨(1, g, p), by simpa [S] using hp, rfl⟩
        have hdisj : Disjoint (T0.map ⟨fun g => ((0 : Fin 2), g), fun _ _ h => by simpa using h⟩)
            (T1.map ⟨fun g => ((1 : Fin 2), g), fun _ _ h => by simpa using h⟩) := by
          rw [Finset.disjoint_left]
          intro p hp hq
          simp only [Finset.mem_map] at hp hq
          obtain ⟨g, -, rfl⟩ := hp
          obtain ⟨g', -, h'⟩ := hq
          have h'' := congrArg Prod.fst h'
          change (1 : Fin 2) = 0 at h''
          exact absurd h'' (by decide)
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map] at hcard
        have hcard2 := le_trans hcard Finset.card_image_le
        have : (T0.card : ℝ) + T1.card ≤ S.card := by exact_mod_cast hcard2
        convert this using 3
      rw [e_ham]
      refine le_trans hle ?_
      rw [hcardA]
      have hpos : 0 < κ₀ / (8 + κ₀) * δe - lam := by linarith
      have hK0 : (0 : ℝ) ≤ ((6 * r : ℕ) : ℝ) ^ 2 * (1 + 2 * ((6 * r : ℕ) : ℝ)) ^ 2 *
          (1 + 1 / (κ₀ / (8 + κ₀) * δe - lam)) := by positivity
      have key := mul_le_mul_of_nonneg_left hzeta hK0
      convert key using 6
end L15Asm
open SATotalCoeffLB.L15 L15Asm
theorem solution :
    ∃ δ : ℝ, 0 < δ ∧ ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ ∃ w : ℕ, 1 ≤ w ∧
      ∀ M : ℕ, ∃ m ≥ M, ∃ t : ℕ, ∃ H : Matrix (Fin t) (Fin m) (ZMod 2),
        (t : ℝ) ≤ B * m ∧
        (∀ j : Fin m, hammingNorm (fun i => H i j) ≤ w) ∧
        (m : ℝ) / 3 ≤ (Module.finrank (ZMod 2) (LinearMap.ker H.mulVecLin) : ℝ) ∧
        (∀ z : Fin m → ZMod 2, H.mulVec z = 0 → z ≠ 0 → δ * m ≤ (hammingNorm z : ℝ)) ∧
        ∀ z : Fin m → ZMod 2, ∃ c : Fin m → ZMod 2, H.mulVec c = 0 ∧
          (hammingNorm (z + c) : ℝ) ≤ A * (hammingNorm (H.mulVec z) : ℝ) := by
  obtain ⟨γ, hγ0, hγ1, hKas⟩ := kassabov_word_bound
  obtain ⟨δe, hδe0, hδe1, hexp⟩ := lossless_expander_exists
  have hκ₀ : 0 < δe ^ 2 / 5000 := by positivity
  set κ₀ : ℝ := δe ^ 2 / 5000 with hκ₀def
  set c : ℝ := κ₀ / (8 + κ₀) * δe with hcdef
  have hc0 : 0 < c := by positivity
  have hcδ : c < δe := by
    have h1 : κ₀ / (8 + κ₀) < 1 := by rw [div_lt_one (by positivity)]; linarith
    calc c = κ₀ / (8 + κ₀) * δe := rfl
      _ < 1 * δe := by gcongr
      _ = δe := one_mul _
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hc0) (show 1 - γ < 1 by linarith)
  set lam : ℝ := (1 - γ) ^ k with hlamdef
  have hlam0 : 0 ≤ lam := pow_nonneg (by linarith) _
  have hlamc : lam < c := by linarith
  set r : ℕ := 14 ^ k with hrdef
  have hr : 1 ≤ r := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨nbr, hdeg, hexpS⟩ := hexp r hr
  obtain ⟨hdist0, hagr0⟩ :=
    expander_code_agreement δe hδe0 hδe1 r nbr (fun j => (hdeg j).le) hexpS
  set K : ℝ := ((6 * r : ℕ) : ℝ) ^ 2 * (1 + 2 * ((6 * r : ℕ) : ℝ)) ^ 2 *
    (1 + 1 / (κ₀ / (8 + κ₀) * δe - lam)) with hKdef
  refine ⟨δe * δe * (δe - lam), by have : 0 < δe - lam := by linarith
                                   positivity,
    max K 1, 1, le_max_right _ _, le_rfl, 4 * r, by omega, ?_⟩
  intro M
  have hs : 1 ≤ max M 1 := le_max_right _ _
  have hcardW : Fintype.card (Fin 6 × (Fin k → Fin 14)) = 6 * r := by simp [hrdef]
  let eW : Fin (6 * r) ≃ Fin 6 × (Fin k → Fin 14) := (Fintype.equivFinOfCardEq hcardW).symm
  let φ : Fin (6 * r) → Matrix.SpecialLinearGroup (Fin (3 * max M 1)) (ZMod 2) :=
    fun a => (List.ofFn fun i => DepthOneQExp.sigma (max M 1) ((eW a).2 i)).prod
  have hsumW : ∀ F : (Fin k → Fin 14) → ℝ, ∑ a : Fin (6 * r), F (eW a).2 = 6 * ∑ w, F w := by
    intro F
    rw [Equiv.sum_comp eW (fun p => F p.2), Fintype.sum_prod_type]
    simp
  have hcard6 : ((Fintype.card (Fin (6 * r)) : ℕ) : ℝ) = 6 * 14 ^ k := by
    simp [hrdef]
  have hL : ∀ u v : Matrix.SpecialLinearGroup (Fin (3 * max M 1)) (ZMod 2) → ℝ,
      ∑ g, u g = 0 → ∑ g, v g = 0 →
      |∑ g, ∑ a, u g * v (φ a * g)| ≤
        lam * Fintype.card (Fin (6 * r)) * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2) := by
    intro u v hu hv
    have h1 : ∑ g, ∑ a, u g * v (φ a * g) = 6 * ∑ g, ∑ w : Fin k → Fin 14,
        u g * v ((List.ofFn fun i => DepthOneQExp.sigma (max M 1) (w i)).prod * g) := by
      rw [Finset.mul_sum]; congr 1; ext g
      exact hsumW (fun w => u g * v ((List.ofFn fun i => DepthOneQExp.sigma (max M 1) (w i)).prod * g))
    have h2 := (hKas (max M 1) hs k u v hu hv).1
    rw [h1, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6), hcard6]
    have e : lam * (6 * 14 ^ k) * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2) =
        6 * ((14 : ℝ) ^ k * (1 - γ) ^ k * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2)) := by
      rw [hlamdef]; ring
    rw [e]; linarith
  have hR : ∀ u v : Matrix.SpecialLinearGroup (Fin (3 * max M 1)) (ZMod 2) → ℝ,
      ∑ g, u g = 0 → ∑ g, v g = 0 →
      |∑ g, ∑ a, u g * v (g * φ a)| ≤
        lam * Fintype.card (Fin (6 * r)) * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2) := by
    intro u v hu hv
    have h1 : ∑ g, ∑ a, u g * v (g * φ a) = 6 * ∑ g, ∑ w : Fin k → Fin 14,
        u g * v (g * (List.ofFn fun i => DepthOneQExp.sigma (max M 1) (w i)).prod) := by
      rw [Finset.mul_sum]; congr 1; ext g
      exact hsumW (fun w => u g * v (g * (List.ofFn fun i => DepthOneQExp.sigma (max M 1) (w i)).prod))
    have h2 := (hKas (max M 1) hs k u v hu hv).2
    rw [h1, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6), hcard6]
    have e : lam * (6 * 14 ^ k) * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2) =
        6 * ((14 : ℝ) ^ k * (1 - γ) ^ k * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2)) := by
      rw [hlamdef]; ring
    rw [e]; linarith
  obtain ⟨t, H, ht, hcw, hdim, hdist, hltc⟩ :=
    build r hr φ _ lam δe κ₀ hlam0 hL hR hδe0 hκ₀ hdist0 hagr0 hlamc
  refine ⟨_, ?_, t, H, ?_, hcw, hdim, hdist, ?_⟩
  · have h1 := card_SL_ge (max M 1)
    have h2 : 1 ≤ (6 * r) * (6 * r) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc M ≤ max M 1 := le_max_left _ _
      _ ≤ Fintype.card (Matrix.SpecialLinearGroup (Fin (3 * max M 1)) (ZMod 2)) := h1
      _ ≤ _ := Nat.le_mul_of_pos_right _ h2
  · simpa using ht
  · intro z
    obtain ⟨c', hc', hle⟩ := hltc z
    refine ⟨c', hc', le_trans hle ?_⟩
    apply mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
