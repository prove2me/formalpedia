-- Prove2me | solution 1 for IntrinsicCutCost.corollary_3_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:16:31.723708+00:00
-- url     : https://prove2.me/submissions/36d62148-8223-4b66-be84-05c64675cd5c

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
import Definitions.hex_60.hex_71.Def_IntrinsicCutCost_Circuit
import Definitions.hex_e7.hex_f0.Def_IntrinsicCutCost_Approx
import Theorems.hex_32.hex_9c.Thm_IntrinsicCutCost_lemma_3_4

open IntrinsicCutCost
open Matrix
open scoped ComplexOrder
open scoped Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! ### Kraus operators of a rank-one channel -/

lemma t35_single_conj {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) (x y u w : n) :
    (B * Matrix.single x y (1 : ℂ) * Bᴴ) u w = B u x * star (B w y) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  · intro k _ hk
    apply mul_eq_zero_of_left
    apply Finset.sum_eq_zero
    intro j _
    simp [Ne.symm hk]
  · simp

lemma t35_kraus_entry {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
    (K : ι → Matrix n n ℂ) (A : Matrix n n ℂ)
    (h : ∀ ρ : Matrix n n ℂ, ∑ i, K i * ρ * (K i)ᴴ = A * ρ * Aᴴ) (u x w y : n) :
    ∑ i, K i u x * star (K i w y) = A u x * star (A w y) := by
  have := congrFun (congrFun (h (Matrix.single x y 1)) u) w
  rw [Matrix.sum_apply, t35_single_conj] at this
  simp only [t35_single_conj] at this
  exact this

lemma t35_kraus_prop {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
    (K : ι → Matrix n n ℂ) (A : Matrix n n ℂ)
    (h : ∀ ρ : Matrix n n ℂ, ∑ i, K i * ρ * (K i)ᴴ = A * ρ * Aᴴ) (i : ι) :
    ∃ c : ℂ, K i = c • A := by
  have hsq : ∀ z : ℂ, z * star z = (Complex.normSq z : ℂ) := fun z => by
    rw [Complex.star_def, Complex.mul_conj]
  by_cases hA : A = 0
  · refine ⟨0, ?_⟩
    ext u x
    have h1 := t35_kraus_entry K A h u x u x
    rw [hA] at h1
    simp only [hsq, Matrix.zero_apply, Complex.normSq_zero, Complex.ofReal_zero,
      ← Complex.ofReal_sum] at h1
    have h2 : ∑ j, Complex.normSq (K j u x) = 0 := by exact_mod_cast h1
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp h2 i
      (Finset.mem_univ _)
    rw [Complex.normSq_eq_zero] at h3
    simp [h3]
  · obtain ⟨u0, x0, h0⟩ : ∃ u x, A u x ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hA (Matrix.ext hc)
    refine ⟨K i u0 x0 / A u0 x0, ?_⟩
    ext u x
    set a := A u x
    set a0 := A u0 x0
    set c : ι → ℂ := fun j => K j u0 x0 / a0 with hc
    have e1 : ∑ j, K j u x * star (K j u x) = a * star a := t35_kraus_entry K A h u x u x
    have e2 : ∑ j, K j u x * star (c j) = a := by
      have h1 : ∀ j, K j u x * star (c j) = (K j u x * star (K j u0 x0)) / star a0 := by
        intro j
        simp only [hc, star_div₀]
        ring
      simp only [h1]
      rw [← Finset.sum_div, t35_kraus_entry K A h u x u0 x0]
      exact mul_div_cancel_right₀ _ (star_ne_zero.mpr h0)
    have e3 : ∑ j, c j * star (K j u x) = star a := by
      have := congrArg star e2
      rw [star_sum] at this
      simpa [mul_comm] using this
    have e4 : ∑ j, c j * star (c j) = 1 := by
      have h1 : ∀ j, c j * star (c j) = (K j u0 x0 * star (K j u0 x0)) / (a0 * star a0) := by
        intro j
        simp only [hc, star_div₀]
        ring
      simp only [h1]
      rw [← Finset.sum_div, t35_kraus_entry K A h u0 x0 u0 x0]
      exact div_self (mul_ne_zero h0 (star_ne_zero.mpr h0))
    have key : ∑ j, (K j u x - c j * a) * star (K j u x - c j * a) = 0 := by
      have : ∀ j, (K j u x - c j * a) * star (K j u x - c j * a) =
          K j u x * star (K j u x) - star a * (K j u x * star (c j)) -
            a * (c j * star (K j u x)) + a * star a * (c j * star (c j)) := by
        intro j
        rw [star_sub, star_mul']
        ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, e1, e2,
        e3, e4]
      ring
    simp only [hsq] at key
    rw [← Complex.ofReal_sum] at key
    have h2 : ∑ j, Complex.normSq (K j u x - c j * a) = 0 := by exact_mod_cast key
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp h2 i
      (Finset.mem_univ _)
    rw [Complex.normSq_eq_zero, sub_eq_zero] at h3
    rw [Matrix.smul_apply, smul_eq_mul, h3]

/-! ### Operator Schmidt decompositions across a cut -/

section SR

variable {W : Type} [Fintype W] [DecidableEq W]

def t35_rV (L : Finset W) (x : W → Fin 2) : {w : W // w ∉ L} → Fin 2 := fun w => x w

def t35_tens (L : Finset W) (P : Matrix (↥L → Fin 2) (↥L → Fin 2) ℂ)
    (Q : Matrix ({w : W // w ∉ L} → Fin 2) ({w : W // w ∉ L} → Fin 2) ℂ) :
    Matrix (W → Fin 2) (W → Fin 2) ℂ :=
  fun x y => P (restrictCfg L x) (restrictCfg L y) * Q (t35_rV L x) (t35_rV L y)

/-- `X` is a sum of `m` tensor products across `L | Lᶜ`. -/
def t35_SR (L : Finset W) (m : ℕ) (X : Matrix (W → Fin 2) (W → Fin 2) ℂ) : Prop :=
  ∃ (P : Fin m → Matrix (↥L → Fin 2) (↥L → Fin 2) ℂ)
    (Q : Fin m → Matrix ({w : W // w ∉ L} → Fin 2) ({w : W // w ∉ L} → Fin 2) ℂ),
    X = ∑ i, t35_tens L (P i) (Q i)

noncomputable def t35_split (L : Finset W) :
    (W → Fin 2) ≃ ((↥L → Fin 2) × ({x : W // x ∉ L} → Fin 2)) where
  toFun x := (restrictCfg L x, fun q => x q)
  invFun p := glueCfg L p.1 p.2
  left_inv x := by
    funext q
    simp only [glueCfg, restrictCfg]
    split_ifs <;> rfl
  right_inv p := by
    obtain ⟨a, c⟩ := p
    refine Prod.ext ?_ ?_
    · funext ⟨q, hq⟩
      simp [glueCfg, restrictCfg, hq]
    · funext ⟨q, hq⟩
      simp [glueCfg, hq]

lemma t35_restrict_glue (L : Finset W) (a : ↥L → Fin 2) (c : {x : W // x ∉ L} → Fin 2) :
    restrictCfg L (glueCfg L a c) = a := by
  funext ⟨q, hq⟩
  simp [glueCfg, restrictCfg, hq]

lemma t35_rV_glue (L : Finset W) (a : ↥L → Fin 2) (c : {x : W // x ∉ L} → Fin 2) :
    t35_rV L (glueCfg L a c) = c := by
  funext ⟨q, hq⟩
  simp [glueCfg, t35_rV, hq]

lemma t35_sum_split (L : Finset W) {M : Type} [AddCommMonoid M] (F : (W → Fin 2) → M) :
    ∑ x, F x = ∑ a : ↥L → Fin 2, ∑ c : {x : W // x ∉ L} → Fin 2, F (glueCfg L a c) := by
  rw [← (t35_split L).symm.sum_comp, Fintype.sum_prod_type]
  rfl

lemma t35_tens_mul (L : Finset W) (P P' : Matrix (↥L → Fin 2) (↥L → Fin 2) ℂ)
    (Q Q' : Matrix ({w : W // w ∉ L} → Fin 2) ({w : W // w ∉ L} → Fin 2) ℂ) :
    t35_tens L P Q * t35_tens L P' Q' = t35_tens L (P * P') (Q * Q') := by
  ext x z
  rw [Matrix.mul_apply, t35_sum_split L]
  simp only [t35_tens, t35_restrict_glue, t35_rV_glue, Matrix.mul_apply]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro c _
  ring

lemma t35_one_eq (L : Finset W) : (1 : Matrix (W → Fin 2) (W → Fin 2) ℂ) = t35_tens L 1 1 := by
  ext x y
  simp only [t35_tens, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    have : ¬ (restrictCfg L x = restrictCfg L y ∧ t35_rV L x = t35_rV L y) := by
      rintro ⟨h1, h2⟩
      apply h
      funext w
      by_cases hw : w ∈ L
      · exact congrFun h1 ⟨w, hw⟩
      · exact congrFun h2 ⟨w, hw⟩
    by_cases h1 : restrictCfg L x = restrictCfg L y
    · rw [if_pos h1, if_neg (fun h2 => this ⟨h1, h2⟩), mul_zero]
    · rw [if_neg h1, zero_mul]

lemma t35_SR_one (L : Finset W) : t35_SR L 1 1 :=
  ⟨fun _ => 1, fun _ => 1, by rw [Fin.sum_univ_one, t35_one_eq L]⟩

lemma t35_SR_mul (L : Finset W) {m m' : ℕ} {X Y : Matrix (W → Fin 2) (W → Fin 2) ℂ}
    (hX : t35_SR L m X) (hY : t35_SR L m' Y) : t35_SR L (m * m') (X * Y) := by
  obtain ⟨P, Q, rfl⟩ := hX
  obtain ⟨P', Q', rfl⟩ := hY
  refine ⟨fun k => P (finProdFinEquiv.symm k).1 * P' (finProdFinEquiv.symm k).2,
    fun k => Q (finProdFinEquiv.symm k).1 * Q' (finProdFinEquiv.symm k).2, ?_⟩
  rw [Finset.sum_mul_sum]
  simp only [t35_tens_mul]
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp finProdFinEquiv.symm
    (fun p => t35_tens L (P p.1 * P' p.2) (Q p.1 * Q' p.2))).symm

lemma t35_SR_smul (L : Finset W) {m : ℕ} {X : Matrix (W → Fin 2) (W → Fin 2) ℂ} (c : ℂ)
    (hX : t35_SR L m X) : t35_SR L m (c • X) := by
  obtain ⟨P, Q, rfl⟩ := hX
  refine ⟨fun i => c • P i, Q, ?_⟩
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ext x y
  simp [t35_tens, mul_assoc]

lemma t35_SR_mono (L : Finset W) {m m' : ℕ} {X : Matrix (W → Fin 2) (W → Fin 2) ℂ}
    (hmm : m ≤ m') (hX : t35_SR L m X) : t35_SR L m' X := by
  obtain ⟨P, Q, rfl⟩ := hX
  refine ⟨fun i => if h : (i : ℕ) < m then P ⟨i, h⟩ else 0, fun i => if h : (i : ℕ) < m then
    Q ⟨i, h⟩ else 0, ?_⟩
  have hz : ∀ i : Fin m', ¬ ((i : ℕ) < m) →
      t35_tens L (if h : (i : ℕ) < m then P ⟨i, h⟩ else 0)
        (if h : (i : ℕ) < m then Q ⟨i, h⟩ else 0) = 0 := by
    intro i hi
    rw [dif_neg hi, dif_neg hi]
    ext x y
    simp [t35_tens]
  rw [← Finset.sum_subset (Finset.subset_univ
    ((Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hmm)))
    (fun i _ hi => hz i (by
      intro h
      apply hi
      exact Finset.mem_map.mpr ⟨⟨i, h⟩, Finset.mem_univ _, rfl⟩))]
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  simp [Fin.castLEEmb]

end SR

section SRembed

variable {W : Type} [Fintype W] [DecidableEq W]

lemma t35_SR_in (L S : Finset W) (hS : S ⊆ L) (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) :
    t35_SR L 1 (embedOp S M) := by
  let P : Matrix (↥L → Fin 2) (↥L → Fin 2) ℂ := fun a b =>
    if (∀ w : ↥L, w.1 ∉ S → a w = b w) then
      M (fun s => a ⟨s.1, hS s.2⟩) (fun s => b ⟨s.1, hS s.2⟩) else 0
  refine ⟨fun _ => P, fun _ => 1, ?_⟩
  rw [Fin.sum_univ_one]
  ext x y
  simp only [embedOp, t35_tens, P, Matrix.one_apply]
  by_cases h : ∀ w, w ∉ S → x w = y w
  · rw [if_pos h, if_pos (show ∀ w : ↥L, w.1 ∉ S → restrictCfg L x w = restrictCfg L y w from
      fun w hw => h w.1 hw)]
    have : t35_rV L x = t35_rV L y := by
      funext w
      exact h w.1 (fun hw => w.2 (hS hw))
    rw [if_pos this, mul_one]
    rfl
  · rw [if_neg h]
    push Not at h
    obtain ⟨w, hwS, hne⟩ := h
    by_cases hwL : w ∈ L
    · rw [if_neg (fun h' => hne (h' ⟨w, hwL⟩ hwS)), zero_mul]
    · have : t35_rV L x ≠ t35_rV L y := fun h' => hne (congrFun h' ⟨w, hwL⟩)
      rw [if_neg this, mul_zero]

lemma t35_SR_out (L S : Finset W) (hS : ∀ s ∈ S, s ∉ L) (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) :
    t35_SR L 1 (embedOp S M) := by
  let Q : Matrix ({w : W // w ∉ L} → Fin 2) ({w : W // w ∉ L} → Fin 2) ℂ := fun c d =>
    if (∀ w : {w : W // w ∉ L}, w.1 ∉ S → c w = d w) then
      M (fun s => c ⟨s.1, hS s.1 s.2⟩) (fun s => d ⟨s.1, hS s.1 s.2⟩) else 0
  refine ⟨fun _ => 1, fun _ => Q, ?_⟩
  rw [Fin.sum_univ_one]
  ext x y
  simp only [embedOp, t35_tens, Q, Matrix.one_apply]
  by_cases h : ∀ w, w ∉ S → x w = y w
  · rw [if_pos h, if_pos (show ∀ w : {w : W // w ∉ L}, w.1 ∉ S → t35_rV L x w = t35_rV L y w from
      fun w hw => h w.1 hw)]
    have : restrictCfg L x = restrictCfg L y := by
      funext w
      exact h w.1 (fun hw => hS w.1 hw w.2)
    rw [if_pos this, one_mul]
    rfl
  · rw [if_neg h]
    push Not at h
    obtain ⟨w, hwS, hne⟩ := h
    by_cases hwL : w ∈ L
    · have : restrictCfg L x ≠ restrictCfg L y := fun h' => hne (congrFun h' ⟨w, hwL⟩)
      rw [if_neg this, zero_mul]
    · rw [if_neg (show ¬ (∀ w' : {w : W // w ∉ L}, w'.1 ∉ S → t35_rV L x w' = t35_rV L y w') from
        fun h' => hne (h' ⟨w, hwL⟩ hwS)), mul_zero]

lemma t35_SR_cross (L S : Finset W) (u v : W) (hS : S = {u, v}) (hu : u ∈ L) (hv : v ∉ L)
    (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) : t35_SR L 4 (embedOp S M) := by
  have huv : u ≠ v := fun h => hv (h ▸ hu)
  let σ : Fin 2 → Fin 2 → (↥S → Fin 2) := fun p t s => if s.1 = u then p else t
  let P : Fin 2 → Fin 2 → Matrix (↥L → Fin 2) (↥L → Fin 2) ℂ := fun p q a b =>
    if a ⟨u, hu⟩ = p ∧ b ⟨u, hu⟩ = q ∧ (∀ w : ↥L, w.1 ≠ u → a w = b w) then 1 else 0
  let Q : Fin 2 → Fin 2 → Matrix ({w : W // w ∉ L} → Fin 2) ({w : W // w ∉ L} → Fin 2) ℂ :=
    fun p q c d => if (∀ w : {w : W // w ∉ L}, w.1 ≠ v → c w = d w) then
      M (σ p (c ⟨v, hv⟩)) (σ q (d ⟨v, hv⟩)) else 0
  let e : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
  refine ⟨fun k => P (e.symm k).1 (e.symm k).2, fun k => Q (e.symm k).1 (e.symm k).2, ?_⟩
  rw [← Equiv.sum_comp e (fun k => t35_tens L (P (e.symm k).1 (e.symm k).2)
      (Q (e.symm k).1 (e.symm k).2))]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  have hσ : ∀ z : W → Fin 2, σ (z u) (z v) = restrictCfg S z := by
    intro z
    funext ⟨s, hs⟩
    have hs' : s = u ∨ s = v := by rw [hS] at hs; simpa using hs
    rcases hs' with rfl | rfl
    · simp [σ, restrictCfg]
    · simp [σ, restrictCfg, Ne.symm huv]
  ext x y
  simp only [Matrix.sum_apply, t35_tens]
  rw [Fintype.sum_eq_single (x u)]
  · rw [Fintype.sum_eq_single (y u)]
    · simp only [embedOp, P, Q]
      have e1 : (restrictCfg L x ⟨u, hu⟩ = x u ∧ restrictCfg L y ⟨u, hu⟩ = y u ∧
          ∀ w : ↥L, w.1 ≠ u → restrictCfg L x w = restrictCfg L y w) ↔
          ∀ w : ↥L, w.1 ≠ u → x w = y w := by
        simp [restrictCfg]
      by_cases h : ∀ w, w ∉ S → x w = y w
      · have h1 : ∀ w : ↥L, w.1 ≠ u → x w = y w := by
          intro w hw
          apply h
          rw [hS]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hw, fun h' => hv (h' ▸ w.2)⟩
        have h2 : ∀ w : {w : W // w ∉ L}, w.1 ≠ v → t35_rV L x w = t35_rV L y w := by
          intro w hw
          apply h
          rw [hS]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h' => w.2 (h' ▸ hu), hw⟩
        rw [if_pos h, if_pos (e1.mpr h1), if_pos h2, one_mul, ← hσ x, ← hσ y]
        rfl
      · rw [if_neg h]
        push Not at h
        obtain ⟨w, hwS, hne⟩ := h
        have hw' : w ≠ u ∧ w ≠ v := by
          rw [hS] at hwS
          simpa using hwS
        by_cases hwL : w ∈ L
        · rw [if_neg (fun h' => hne ((e1.mp h') ⟨w, hwL⟩ hw'.1)), zero_mul]
        · rw [if_neg (show ¬ (∀ w' : {w : W // w ∉ L}, w'.1 ≠ v → t35_rV L x w' = t35_rV L y w')
            from fun h' => hne (h' ⟨w, hwL⟩ hw'.2)), mul_zero]
    · intro q hq
      simp only [P]
      rw [if_neg (fun h' => hq (by simpa [restrictCfg] using h'.2.1.symm)), zero_mul]
  · intro p hp
    apply Finset.sum_eq_zero
    intro q _
    simp only [P]
    rw [if_neg (fun h' => hp (by simpa [restrictCfg] using h'.1.symm)), zero_mul]

end SRembed

/-! ### Schmidt bounds for primitives, layers and trajectories -/

section Tree

variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
lemma t35_SR_prim (G : SimpleGraph V) (L : Finset V) (p : QOp V) (hp : HwLocal G p)
    (M : Matrix (↥p.sites → Fin 2) (↥p.sites → Fin 2) ℂ) :
    t35_SR L (if p.Crosses L then 4 else 1) (embedOp p.sites M) := by
  rcases hp with h1 | ⟨u, v, huv, hS⟩
  · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
    have hnc : ¬ p.Crosses L := by
      rintro ⟨a, ha, b, hb, haL, hbL⟩
      rw [hu, Finset.mem_singleton] at ha hb
      exact hbL (hb ▸ ha ▸ haL)
    rw [if_neg hnc]
    by_cases huL : u ∈ L
    · exact t35_SR_in L p.sites (by rw [hu]; simpa using huL) M
    · exact t35_SR_out L p.sites (by intro s hs; rw [hu, Finset.mem_singleton] at hs; exact hs ▸ huL) M
  · have hne : u ≠ v := G.ne_of_adj huv
    by_cases hu : u ∈ L <;> by_cases hv : v ∈ L
    · have hnc : ¬ p.Crosses L := by
        rintro ⟨a, ha, b, hb, haL, hbL⟩
        rw [hS] at hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl <;> contradiction
      rw [if_neg hnc]
      exact t35_SR_in L p.sites (by rw [hS]; intro s hs; simp at hs; rcases hs with rfl | rfl <;>
        assumption) M
    · have hc : p.Crosses L := ⟨u, by rw [hS]; simp, v, by rw [hS]; simp, hu, hv⟩
      rw [if_pos hc]
      exact t35_SR_cross L p.sites u v hS hu hv M
    · have hc : p.Crosses L := ⟨v, by rw [hS]; simp, u, by rw [hS]; simp, hv, hu⟩
      rw [if_pos hc]
      exact t35_SR_cross L p.sites v u (by rw [hS, Finset.pair_comm]) hv hu M
    · have hnc : ¬ p.Crosses L := by
        rintro ⟨a, ha, b, hb, haL, hbL⟩
        rw [hS] at ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> contradiction
      rw [if_neg hnc]
      exact t35_SR_out L p.sites (by rw [hS]; intro s hs; simp at hs; rcases hs with rfl | rfl <;>
        assumption) M

lemma t35_SR_list (L : Finset V) : ∀ (m : ℕ) (f : Fin m → Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (b : Fin m → ℕ), (∀ i, t35_SR L (b i) (f i)) → t35_SR L (∏ i, b i) (List.ofFn f).prod
  | 0, f, b, _ => by simpa using t35_SR_one L
  | m + 1, f, b, h => by
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    exact t35_SR_mul L (h 0) (t35_SR_list L m (fun i => f i.succ) (fun i => b i.succ)
      (fun i => h i.succ))

open Classical in
lemma t35_SR_layer (G : SimpleGraph V) (L : Finset V) (Lr : GLayer V (HwLocal G)) (o : Lr.Out)
    (a : Lr.KIdx) :
    t35_SR L (4 ^ (Finset.univ.filter fun i => (Lr.prim i).Crosses L).card) (Lr.op o a) := by
  have h := t35_SR_list L Lr.m (fun i => embedOp (Lr.prim i).sites ((Lr.prim i).kraus (o i) (a i)))
    (fun i => if (Lr.prim i).Crosses L then 4 else 1)
    (fun i => t35_SR_prim G L (Lr.prim i) (Lr.prim_ok i) _)
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one] at h
  exact h

lemma t35_SR_tree (G : SimpleGraph V) (L : Finset V) {R : Type} :
    ∀ (t : GTree V (HwLocal G) R) (β : t.Traj),
      t35_SR L (4 ^ t.countWith (fun p => p.Crosses L) β) (t.op β)
  | GTree.stop _, β => by
    simpa [GTree.op, GTree.countWith] using t35_SR_one L
  | GTree.step Lr next, ⟨o, a, β⟩ => by
    have h1 := t35_SR_tree G L (next o) β
    have h2 := t35_SR_layer G L Lr o a
    have h3 := t35_SR_mul L h1 h2
    simp only [GTree.op, GTree.countWith]
    convert h3 using 1
    rw [pow_add, mul_comm]
  | GTree.coin n p hp next, ⟨i, β⟩ => by
    simp only [GTree.op, GTree.countWith]
    exact t35_SR_smul L _ (t35_SR_tree G L (next i) β)

end Tree

/-! ### Contracting the ancillas -/

section Contract

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

/-- The contraction of a hardware operator with the ancilla input and output. -/
noncomputable def t35_Phi (pos : D ↪ V) (b : Anc pos → Fin 2) (φ : (Anc pos → Fin 2) → ℂ)
    (T : Matrix (V → Fin 2) (V → Fin 2) ℂ) : Matrix (D → Fin 2) (D → Fin 2) ℂ :=
  fun x y => ∑ a : Anc pos → Fin 2, T (fullCfg pos x b) (fullCfg pos y a) * φ a

lemma t35_Phi_sum (pos : D ↪ V) (b : Anc pos → Fin 2) (φ : (Anc pos → Fin 2) → ℂ) {ι : Type}
    (s : Finset ι) (T : ι → Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    t35_Phi pos b φ (∑ i ∈ s, T i) = ∑ i ∈ s, t35_Phi pos b φ (T i) := by
  ext x y
  simp only [t35_Phi, Matrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma t35_mem_dataIn (pos : D ↪ V) (L : Finset V) (q : D) : q ∈ dataIn pos L ↔ pos q ∈ L := by
  simp [dataIn]

/-- The configuration on `L` from data on `U = Q ∩ L` and ancillas in `L`. -/
noncomputable def t35_cfgL (pos : D ↪ V) (L : Finset V) (α : ↥(dataIn pos L) → Fin 2)
    (a1 : {w : Anc pos // w.1 ∈ L} → Fin 2) : ↥L → Fin 2 := fun w => by
  classical
  exact if h : ∃ q, pos q = w.1 then
    α ⟨h.choose, (t35_mem_dataIn pos L _).mpr (by rw [h.choose_spec]; exact w.2)⟩
  else a1 ⟨⟨w.1, fun q hq => h ⟨q, hq⟩⟩, w.2⟩

/-- The configuration off `L`. -/
noncomputable def t35_cfgLc (pos : D ↪ V) (L : Finset V)
    (γ : {q : D // q ∉ dataIn pos L} → Fin 2)
    (a2 : {w : Anc pos // w.1 ∉ L} → Fin 2) : {w : V // w ∉ L} → Fin 2 := fun w => by
  classical
  exact if h : ∃ q, pos q = w.1 then
    γ ⟨h.choose, fun hq => w.2 (by rw [← h.choose_spec]; exact (t35_mem_dataIn pos L _).mp hq)⟩
  else a2 ⟨⟨w.1, fun q hq => h ⟨q, hq⟩⟩, w.2⟩

lemma t35_cfgL_spec (pos : D ↪ V) (L : Finset V) (x : D → Fin 2) (a : Anc pos → Fin 2) :
    restrictCfg L (fullCfg pos x a) =
      t35_cfgL pos L (restrictCfg (dataIn pos L) x) (fun w => a w.1) := by
  funext w
  simp only [restrictCfg, fullCfg, t35_cfgL]
  all_goals (split_ifs <;> rfl)

lemma t35_cfgLc_spec (pos : D ↪ V) (L : Finset V) (x : D → Fin 2) (a : Anc pos → Fin 2) :
    t35_rV L (fullCfg pos x a) =
      t35_cfgLc pos L (t35_rV (dataIn pos L) x) (fun w => a w.1) := by
  funext w
  simp only [t35_rV, fullCfg, t35_cfgLc]
  all_goals (split_ifs <;> rfl)

lemma t35_cut_Phi_tens (pos : D ↪ V) (L : Finset V) (b : Anc pos → Fin 2)
    (ψ : (w : Anc pos) → Fin 2 → ℂ)
    (P : Matrix (↥L → Fin 2) (↥L → Fin 2) ℂ)
    (Q : Matrix ({w : V // w ∉ L} → Fin 2) ({w : V // w ∉ L} → Fin 2) ℂ) :
    cutMatrix (dataIn pos L) (vecOp (t35_Phi pos b (fun a => ∏ w, ψ w (a w)) (t35_tens L P Q))) =
      Matrix.vecMulVec
        (fun p : (↥(dataIn pos L) → Fin 2) × (↥(dataIn pos L) → Fin 2) =>
          ∑ a1 : {w : Anc pos // w.1 ∈ L} → Fin 2,
            P (t35_cfgL pos L p.1 (fun w => b w.1)) (t35_cfgL pos L p.2 a1) * ∏ w, ψ w.1 (a1 w))
        (fun p : ({q : D // q ∉ dataIn pos L} → Fin 2) × ({q : D // q ∉ dataIn pos L} → Fin 2) =>
          ∑ a2 : {w : Anc pos // w.1 ∉ L} → Fin 2,
            Q (t35_cfgLc pos L p.1 (fun w => b w.1)) (t35_cfgLc pos L p.2 a2) *
              ∏ w, ψ w.1 (a2 w)) := by
  ext p q
  simp only [cutMatrix, vecOp, t35_Phi, t35_tens, Matrix.vecMulVec_apply, t35_cfgL_spec,
    t35_cfgLc_spec, t35_restrict_glue, t35_rV_glue]
  rw [Finset.sum_mul_sum]
  rw [← (Equiv.piEquivPiSubtypeProd (fun w : Anc pos => w.1 ∈ L) (fun _ => Fin 2)).symm.sum_comp,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a1 _
  apply Finset.sum_congr rfl; intro a2 _
  have hprod : ∏ w, ψ w ((Equiv.piEquivPiSubtypeProd (fun w : Anc pos => w.1 ∈ L)
      (fun _ => Fin 2)).symm (a1, a2) w) = (∏ w, ψ w.1 (a1 w)) * ∏ w, ψ w.1 (a2 w) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun w : Anc pos => w.1 ∈ L)]
    congr 1
    · apply Finset.prod_congr rfl; intro w _
      simp [Equiv.piEquivPiSubtypeProd, w.2]
    · apply Finset.prod_congr rfl; intro w _
      simp [Equiv.piEquivPiSubtypeProd, w.2]
  have h1 : (fun w : {w : Anc pos // w.1 ∈ L} => (Equiv.piEquivPiSubtypeProd
      (fun w : Anc pos => w.1 ∈ L) (fun _ => Fin 2)).symm (a1, a2) w.1) = a1 := by
    funext w; simp [Equiv.piEquivPiSubtypeProd, w.2]
  have h2 : (fun w : {w : Anc pos // w.1 ∉ L} => (Equiv.piEquivPiSubtypeProd
      (fun w : Anc pos => w.1 ∈ L) (fun _ => Fin 2)).symm (a1, a2) w.1) = a2 := by
    funext w; simp [Equiv.piEquivPiSubtypeProd, w.2]
  rw [hprod, h1, h2]
  ring

end Contract


/-! ### Single-qubit Paulis -/

/-- `σ(b) = (-1)^b`. -/
def l33_sg (b : ZMod 2) : ℂ := if b = 1 then -1 else 1

lemma l33_zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  exact this a

lemma l33_sg_add (a b : ZMod 2) : l33_sg (a + b) = l33_sg a * l33_sg b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases l33_zmod2_cases a with rfl | rfl <;> rcases l33_zmod2_cases b with rfl | rfl <;>
    simp [l33_sg, h11]

lemma l33_sg_mul_self (a : ZMod 2) : l33_sg a * l33_sg a = 1 := by
  rcases l33_zmod2_cases a with rfl | rfl <;> simp [l33_sg]

/-- `X^x Z^z` on one qubit: entry `(a, b)` is `[a = b + x] (-1)^{z b}`. -/
def l33_xz (x z : ZMod 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => (if ((a : ℕ) : ZMod 2) = ((b : ℕ) : ZMod 2) + x then 1 else 0) *
    l33_sg (z * ((b : ℕ) : ZMod 2))

lemma l33_h11 : (1 : ZMod 2) + 1 = 0 := by decide
lemma l33_hv1 : ZMod.val (1 : ZMod 2) = 1 := rfl
lemma l33_hv0 : ZMod.val (0 : ZMod 2) = 0 := rfl

lemma l33_pauli1_eq (x z : ZMod 2) :
    pauli1 x z = (if x = 1 ∧ z = 1 then Complex.I else 1) • l33_xz x z := by
  ext a b
  rcases l33_zmod2_cases x with rfl | rfl <;> rcases l33_zmod2_cases z with rfl | rfl <;>
    fin_cases a <;> fin_cases b <;> simp [pauli1, l33_xz, l33_sg, l33_h11, l33_hv1, l33_hv0]

lemma l33_xz_mul (x z x' z' : ZMod 2) :
    l33_xz x z * l33_xz x' z' = l33_sg (z * x') • l33_xz (x + x') (z + z') := by
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  rcases l33_zmod2_cases x with rfl | rfl <;> rcases l33_zmod2_cases z with rfl | rfl <;>
    rcases l33_zmod2_cases x' with rfl | rfl <;> rcases l33_zmod2_cases z' with rfl | rfl <;>
    fin_cases a <;> fin_cases b <;> simp [l33_xz, l33_sg, l33_h11]

lemma l33_xz_trace (x z : ZMod 2) :
    Matrix.trace (l33_xz x z) = if x = 0 ∧ z = 0 then 2 else 0 := by
  rw [Matrix.trace, Fin.sum_univ_two]
  rcases l33_zmod2_cases x with rfl | rfl <;> rcases l33_zmod2_cases z with rfl | rfl <;>
    simp [l33_xz, l33_sg, l33_h11] <;> norm_num

lemma l33_sg_sum {ι : Type} (s : Finset ι) (t : ι → ZMod 2) :
    ∏ i ∈ s, l33_sg (t i) = l33_sg (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l33_sg]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, l33_sg_add]

/-! ### Multi-qubit Paulis -/

/-- `X^x Z^z` on all the qubits `D`. -/
def l33_XZ {D : Type} [Fintype D] (v : BinVec D) : Matrix (D → Fin 2) (D → Fin 2) ℂ :=
  fun a b => ∏ q, l33_xz (v (q, 0)) (v (q, 1)) (a q) (b q)

/-- The phase of `pauliOp v` relative to `l33_XZ v`. -/
def l33_th {D : Type} [Fintype D] (v : BinVec D) : ℂ :=
  ∏ q, (if v (q, 0) = 1 ∧ v (q, 1) = 1 then Complex.I else 1)

lemma l33_pauliOp_eq {D : Type} [Fintype D] (v : BinVec D) :
    pauliOp v = l33_th v • l33_XZ v := by
  ext a b
  simp only [pauliOp, l33_pauli1_eq, Matrix.smul_apply, smul_eq_mul, l33_XZ, l33_th,
    Finset.prod_mul_distrib]

/-- The exponent of the sign in `XZ v * XZ w`. -/
def l33_sv {D : Type} [Fintype D] (v w : BinVec D) : ZMod 2 := ∑ q, v (q, 1) * w (q, 0)

lemma l33_XZ_mul {D : Type} [Fintype D] [DecidableEq D] (v w : BinVec D) :
    l33_XZ v * l33_XZ w = l33_sg (l33_sv v w) • l33_XZ (v + w) := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [l33_XZ]
  have h1 : (∑ c : D → Fin 2, (∏ q, l33_xz (v (q, 0)) (v (q, 1)) (a q) (c q)) *
      ∏ q, l33_xz (w (q, 0)) (w (q, 1)) (c q) (b q)) =
      ∏ q, ∑ cq : Fin 2, l33_xz (v (q, 0)) (v (q, 1)) (a q) cq *
        l33_xz (w (q, 0)) (w (q, 1)) cq (b q) := by
    rw [Fintype.prod_sum (fun q (cq : Fin 2) => l33_xz (v (q, 0)) (v (q, 1)) (a q) cq *
        l33_xz (w (q, 0)) (w (q, 1)) cq (b q))]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.prod_mul_distrib]
  rw [h1]
  have h2 : ∀ q, (∑ cq : Fin 2, l33_xz (v (q, 0)) (v (q, 1)) (a q) cq *
        l33_xz (w (q, 0)) (w (q, 1)) cq (b q)) =
      l33_sg (v (q, 1) * w (q, 0)) * l33_xz ((v + w) (q, 0)) ((v + w) (q, 1)) (a q) (b q) := by
    intro q
    rw [← Matrix.mul_apply, l33_xz_mul]
    rfl
  rw [Finset.prod_congr rfl (fun q _ => h2 q), Finset.prod_mul_distrib, l33_sg_sum]
  rfl

lemma l33_xz_trace' (x z : ZMod 2) :
    ∑ a : Fin 2, l33_xz x z a a = if x = 0 ∧ z = 0 then 2 else 0 := l33_xz_trace x z

lemma l33_XZ_trace {D : Type} [Fintype D] [DecidableEq D] (v : BinVec D) :
    Matrix.trace (l33_XZ v) = if v = 0 then (2 : ℂ) ^ Fintype.card D else 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag, l33_XZ]
  rw [← Fintype.prod_sum (fun q (aq : Fin 2) => l33_xz (v (q, 0)) (v (q, 1)) aq aq)]
  simp only [l33_xz_trace']
  split_ifs with hv
  · subst hv
    simp
  · obtain ⟨⟨q, i⟩, hq⟩ : ∃ p, v p ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ q)
    rw [if_neg]
    intro h
    fin_cases i
    · exact hq h.1
    · exact hq h.2

lemma l33_XZ_zero {D : Type} [Fintype D] [DecidableEq D] : l33_XZ (0 : BinVec D) = 1 := by
  ext a b
  simp only [l33_XZ, Pi.zero_apply, Matrix.one_apply]
  have h1 : ∀ q, l33_xz 0 0 (a q) (b q) = if a q = b q then 1 else 0 := by
    intro q
    simp only [l33_xz, add_zero, zero_mul, l33_sg, mul_one]
    have hc : ∀ x y : Fin 2, ((x : ℕ) : ZMod 2) = ((y : ℕ) : ZMod 2) ↔ x = y := by decide
    simp only [hc]
    split_ifs <;> simp_all
  simp only [h1]
  split_ifs with hab
  · subst hab; simp
  · obtain ⟨q, hq⟩ : ∃ q, a q ≠ b q := by
      by_contra h; push Not at h; exact hab (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

lemma l33_sv_add_symm {D : Type} [Fintype D] (v w : BinVec D) :
    l33_sv v w + l33_sv w v = symp v w := by
  simp only [l33_sv, symp, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  ring

lemma l33_XZ_comm {D : Type} [Fintype D] [DecidableEq D] (v w : BinVec D) (h : symp v w = 0) :
    l33_XZ v * l33_XZ w = l33_XZ w * l33_XZ v := by
  rw [l33_XZ_mul, l33_XZ_mul, add_comm v w]
  congr 1
  have h1 := l33_sv_add_symm v w
  rw [h] at h1
  have h2 : l33_sv v w = l33_sv w v := by
    have : l33_sv v w = - l33_sv w v := eq_neg_of_add_eq_zero_left h1
    rw [this, ZMod.neg_eq_self_mod_two]
  rw [h2]

lemma l33_th_sq {D : Type} [Fintype D] (v : BinVec D) :
    l33_th v * l33_th v = l33_sg (∑ q, v (q, 0) * v (q, 1)) := by
  rw [l33_th, ← Finset.prod_mul_distrib, ← l33_sg_sum]
  apply Finset.prod_congr rfl
  intro q _
  rcases l33_zmod2_cases (v (q, 0)) with h0 | h0 <;> rcases l33_zmod2_cases (v (q, 1)) with h1 | h1 <;>
    simp [h0, h1, l33_sg]

lemma l33_pauliOp_sq {D : Type} [Fintype D] [DecidableEq D] (v : BinVec D) :
    pauliOp v * pauliOp v = 1 := by
  rw [l33_pauliOp_eq, Matrix.smul_mul, Matrix.mul_smul, l33_XZ_mul, smul_smul, smul_smul]
  have hvv : v + v = 0 := by
    funext p
    have : ∀ b : ZMod 2, b + b = 0 := by decide
    exact this (v p)
  rw [hvv, l33_XZ_zero, l33_th_sq, ← l33_sg_add]
  have : ∑ q, v (q, 0) * v (q, 1) + l33_sv v v = 0 := by
    simp only [l33_sv, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro q _
    have : ∀ a b : ZMod 2, a * b + b * a = 0 := by decide
    exact this _ _
  rw [this]
  simp [l33_sg]

lemma l33_pauli1_herm (x z : ZMod 2) (a b : Fin 2) : star (pauli1 x z b a) = pauli1 x z a b := by
  rcases l33_zmod2_cases x with rfl | rfl <;> rcases l33_zmod2_cases z with rfl | rfl <;>
    fin_cases a <;> fin_cases b <;> simp [pauli1, l33_hv1, l33_hv0]

lemma l33_pauliOp_herm {D : Type} [Fintype D] (v : BinVec D) : (pauliOp v)ᴴ = pauliOp v := by
  ext a b
  simp only [Matrix.conjTranspose_apply, pauliOp, star_prod, l33_pauli1_herm]

lemma l33_pauliOp_comm {D : Type} [Fintype D] [DecidableEq D] (v w : BinVec D) (h : symp v w = 0) :
    pauliOp v * pauliOp w = pauliOp w * pauliOp v := by
  rw [l33_pauliOp_eq, l33_pauliOp_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, l33_XZ_comm v w h, smul_smul, smul_smul, mul_comm (l33_th v)]

/-! ### Hermiticity of syndrome projectors -/

lemma t35_list_herm {n : Type} [Fintype n] [DecidableEq n] : ∀ (r : ℕ) (f : Fin r → Matrix n n ℂ),
    (∀ i j, f i * f j = f j * f i) → (∀ i, (f i)ᴴ = f i) → ((List.ofFn f).prod)ᴴ = (List.ofFn f).prod
  | 0, f, _, _ => by simp
  | r + 1, f, hc, hh => by
    rw [List.ofFn_succ, List.prod_cons, Matrix.conjTranspose_mul,
      t35_list_herm r (fun i => f i.succ) (fun i j => hc _ _) (fun i => hh _), hh 0]
    symm
    apply Commute.eq
    apply Commute.list_prod_right
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    exact hc 0 j.succ

lemma t35_check_herm {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (j : Fin C.r) :
    (C.check j)ᴴ = C.check j := by
  simp only [PauliList.check, Matrix.conjTranspose_smul, l33_pauliOp_herm]
  split_ifs <;> simp

lemma t35_check_comm {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting)
    (i j : Fin C.r) : C.check i * C.check j = C.check j * C.check i := by
  simp only [PauliList.check, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    l33_pauliOp_comm _ _ (hC i j), mul_comm]

lemma t35_proj_herm {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting)
    (s : Fin C.r → ZMod 2) : (C.proj s)ᴴ = C.proj s := by
  unfold PauliList.proj
  apply t35_list_herm
  · intro i j
    have hc : Commute (C.check i) (C.check j) := t35_check_comm C hC i j
    have h1 : Commute (C.check i) (1 + (if s j = 1 then (-1 : ℂ) else 1) • C.check j) :=
      (Commute.one_right _).add_right (hc.smul_right _)
    have h2 : Commute (1 + (if s i = 1 then (-1 : ℂ) else 1) • C.check i)
        (1 + (if s j = 1 then (-1 : ℂ) else 1) • C.check j) :=
      (Commute.one_left _).add_left (h1.smul_left _)
    exact ((h2.smul_left _).smul_right _).eq
  · intro i
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, t35_check_herm]
    congr 1
    · simp
    · congr 2
      split_ifs <;> simp

/-! ### Rank facts -/

lemma t35_rank_add_le {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℂ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma t35_rank_sum_le {m n ι : Type} [Fintype m] [Fintype n] [DecidableEq n] (s : Finset ι)
    (A : ι → Matrix m n ℂ) (h : ∀ i, (A i).rank ≤ 1) : (∑ i ∈ s, A i).rank ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.rank_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    exact (t35_rank_add_le _ _).trans (by have := h a; omega)

lemma t35_rank_smul {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (c : ℂ) (hc : c ≠ 0)
    (A : Matrix m n ℂ) : (c • A).rank = A.rank :=
  Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)

/-! ### Part 1: `χ ≤ 2 g_L(β)` -/

section Part1

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

lemma t35_cut_sum {X : Type} [Fintype X] [DecidableEq X] (U : Finset X) {ι : Type}
    (s : Finset ι) (A : ι → Matrix (X → Fin 2) (X → Fin 2) ℂ) :
    cutMatrix U (vecOp (∑ i ∈ s, A i)) = ∑ i ∈ s, cutMatrix U (vecOp (A i)) := by
  ext p q
  simp [cutMatrix, vecOp, Matrix.sum_apply]

lemma t35_cut_smul {X : Type} [Fintype X] [DecidableEq X] (U : Finset X) (z : ℂ)
    (A : Matrix (X → Fin 2) (X → Fin 2) ℂ) :
    cutMatrix U (vecOp (z • A)) = z • cutMatrix U (vecOp A) := by
  ext p q
  simp [cutMatrix, vecOp]

lemma t35_K_rank {G : SimpleGraph V} {pos : D ↪ V} {R : Type} (c : HwCircuit G pos R)
    (L : Finset V) (β : c.FTraj) :
    (cutMatrix (dataIn pos L) (vecOp (c.K β))).rank ≤ 4 ^ c.cross L β := by
  obtain ⟨P, Q, hPQ⟩ := t35_SR_tree G L c.tree β.2.1
  have hK : c.K β = t35_Phi pos β.2.2 (fun a => ∏ w, c.ancVec w (β.1 w) (a w))
      (c.tree.op β.2.1) := rfl
  rw [hK, hPQ, t35_Phi_sum, t35_cut_sum]
  have := t35_rank_sum_le Finset.univ
    (fun i => cutMatrix (dataIn pos L) (vecOp (t35_Phi pos β.2.2
      (fun a => ∏ w, c.ancVec w (β.1 w) (a w)) (t35_tens L (P i) (Q i)))))
    (fun i => by
      rw [t35_cut_Phi_tens pos L β.2.2 (fun w t => c.ancVec w (β.1 w) t)]
      exact Matrix.rank_vecMulVec_le _ _)
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this

lemma t35_K_prop {G : SimpleGraph V} {pos : D ↪ V} (C : PauliList D) (hC : C.Commuting)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) (β : c.FTraj) :
    ∃ z : ℂ, c.K β = z • C.proj (c.report β) := by
  set F := Finset.univ.filter (fun β' : c.FTraj => c.report β' = c.report β)
  have h : ∀ ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ,
      ∑ β' : F, c.K β'.1 * ρ * (c.K β'.1)ᴴ =
        C.proj (c.report β) * ρ * (C.proj (c.report β))ᴴ := by
    intro ρ
    rw [t35_proj_herm C hC, ← hex (c.report β) ρ]
    exact Finset.sum_coe_sort F (fun β' => c.K β' * ρ * (c.K β')ᴴ)
  exact t35_kraus_prop (fun β' : F => c.K β'.1) (C.proj (c.report β)) h
    ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

lemma t35_rank_proj (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (s : Fin C.r → ZMod 2)
    (U : Finset D) :
    (cutMatrix U (vecOp (C.proj s))).rank = 2 ^ chi C.space (U : Set D) := by
  have h34 := lemma_3_4 C hC hI s U
  simp only [] at h34
  obtain ⟨_, hrank, _⟩ := h34
  rw [Matrix.rank_self_mul_conjTranspose] at hrank
  set σ : ℂ := ((Real.sqrt (C.proj s).trace.re : ℝ) : ℂ)⁻¹
  have hM : cutMatrix U (fun p => σ * vecOp (C.proj s) p) = σ • cutMatrix U (vecOp (C.proj s)) := by
    ext p q
    simp [cutMatrix, vecOp]
  rw [hM] at hrank
  by_cases hσ : σ = 0
  · rw [hσ, zero_smul, Matrix.rank_zero] at hrank
    exact absurd hrank.symm (by positivity)
  · rw [t35_rank_smul σ hσ] at hrank
    exact hrank

lemma t35_part1 {G : SimpleGraph V} {pos : D ↪ V} (C : PauliList D) (hC : C.Commuting)
    (hI : C.Indep) (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) (L : Finset V)
    (β : c.FTraj) (hβ : c.K β ≠ 0) :
    chi C.space (dataIn pos L : Set D) ≤ 2 * c.cross L β := by
  obtain ⟨z, hz⟩ := t35_K_prop C hC c hex β
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hz
    exact hβ hz
  have h1 := t35_K_rank c L β
  rw [hz, t35_cut_smul, t35_rank_smul z hz0, t35_rank_proj C hC hI] at h1
  have h2 : 2 ^ chi C.space (dataIn pos L : Set D) ≤ 2 ^ (2 * c.cross L β) := by
    rw [pow_mul]; norm_num; exact h1
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2

end Part1

/-! ### Parts 2 and 3 -/

section Parts23

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

lemma t35_pair_eq (a b c d : V) (h : s(a, b) = s(c, d)) : ({a, b} : Finset V) = {c, d} := by
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, Finset.pair_comm]

lemma t35_mem_edgeBoundary (G : SimpleGraph V) (L : Finset V) (u v : V) (h : G.Adj u v)
    (hu : u ∈ L) (hv : v ∉ L) : s(u, v) ∈ edgeBoundary G L := by
  classical
  unfold edgeBoundary
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, h, u, v, rfl, hu, hv⟩

open Classical in
lemma t35_layer_cross_le (G : SimpleGraph V) (L : Finset V) (Lr : GLayer V (HwLocal G)) :
    (Finset.univ.filter fun i => (Lr.prim i).Crosses L).card ≤ (edgeBoundary G L).card := by
  set F := Finset.univ.filter fun i => (Lr.prim i).Crosses L
  by_cases hF : F = ∅
  · rw [hF, Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hF
  have hcr0 : (Lr.prim i0).Crosses L := (Finset.mem_filter.mp hi0).2
  obtain ⟨v0, -, -, -, -, -⟩ := hcr0
  have hpair : ∀ i, (Lr.prim i).Crosses L →
      ∃ u v, G.Adj u v ∧ (Lr.prim i).sites = {u, v} ∧ u ∈ L ∧ v ∉ L := by
    intro i hi
    obtain ⟨a, ha, b, hb, haL, hbL⟩ := hi
    have hab : a ≠ b := fun h => hbL (h ▸ haL)
    rcases Lr.prim_ok i with h1 | ⟨u, v, huv, hS⟩
    · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
      rw [hw, Finset.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
    · have ha' := ha
      have hb' := hb
      rw [hS] at ha' hb'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
      refine ⟨a, b, ?_, ?_, haL, hbL⟩
      · rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2 <;> subst h1 <;> subst h2
        · exact absurd rfl hab
        · exact huv
        · exact huv.symm
        · exact absurd rfl hab
      · rw [hS]
        rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2 <;> subst h1 <;> subst h2
        · exact absurd rfl hab
        · rfl
        · exact Finset.pair_comm _ _
        · exact absurd rfl hab
  let f : Fin Lr.m → Sym2 V := fun i =>
    if h : (Lr.prim i).Crosses L then s((hpair i h).choose, (hpair i h).choose_spec.choose)
    else s(v0, v0)
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    have hc : (Lr.prim i).Crosses L := (Finset.mem_filter.mp hi).2
    obtain ⟨huv, hS, hu, hv⟩ := (hpair i hc).choose_spec.choose_spec
    have : f i = s((hpair i hc).choose, (hpair i hc).choose_spec.choose) := dif_pos hc
    rw [this]
    exact t35_mem_edgeBoundary G L _ _ huv hu hv
  · intro i hi j hj hij
    have hci : (Lr.prim i).Crosses L := (Finset.mem_filter.mp hi).2
    have hcj : (Lr.prim j).Crosses L := (Finset.mem_filter.mp hj).2
    obtain ⟨-, hSi, -, -⟩ := (hpair i hci).choose_spec.choose_spec
    obtain ⟨-, hSj, -, -⟩ := (hpair j hcj).choose_spec.choose_spec
    have hfi : f i = s((hpair i hci).choose, (hpair i hci).choose_spec.choose) := dif_pos hci
    have hfj : f j = s((hpair j hcj).choose, (hpair j hcj).choose_spec.choose) := dif_pos hcj
    have hsame : (Lr.prim i).sites = (Lr.prim j).sites :=
      hSi.trans ((t35_pair_eq _ _ _ _ (hfi.symm.trans (hij.trans hfj))).trans hSj.symm)
    by_contra hne
    have hd := Lr.disj i j hne
    rw [hsame] at hd
    have hne' : (Lr.prim j).sites.Nonempty := ⟨_, hSj ▸ Finset.mem_insert_self _ _⟩
    rw [Finset.disjoint_self_iff_empty] at hd
    rw [hd] at hne'
    exact Finset.not_nonempty_empty hne'

open Classical in
lemma t35_cross_le_layers (G : SimpleGraph V) (L : Finset V) {R : Type} :
    ∀ (t : GTree V (HwLocal G) R) (β : t.Traj),
      t.countWith (fun p => p.Crosses L) β ≤ t.layers β * (edgeBoundary G L).card
  | GTree.stop _, β => by simp [GTree.countWith, GTree.layers]
  | GTree.step Lr next, ⟨o, a, β⟩ => by
    have ih := t35_cross_le_layers G L (next o) β
    simp only [GTree.countWith, GTree.layers]
    have hl := t35_layer_cross_le G L Lr
    by_cases hm : 0 < Lr.m
    · rw [if_pos hm]
      calc _ ≤ (edgeBoundary G L).card + GTree.layers (next o) β * (edgeBoundary G L).card := by
            convert Nat.add_le_add hl ih using 2
        _ = _ := by ring
    · rw [if_neg hm]
      have h0 : Lr.m = 0 := by omega
      have : (Finset.univ.filter fun i => (Lr.prim i).Crosses L) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro i
        exact absurd i.2 (by omega)
      calc _ ≤ 0 + GTree.layers (next o) β * (edgeBoundary G L).card := by
            convert Nat.add_le_add (le_of_eq (Finset.card_eq_zero.mpr (by convert this))) ih using 2
        _ = _ := by ring
  | GTree.coin n p hp next, ⟨i, β⟩ => by
    simp only [GTree.countWith, GTree.layers]
    exact t35_cross_le_layers G L (next i) β

lemma t35_exists_nonzero {G : SimpleGraph V} {pos : D ↪ V} (C : PauliList D) (hC : C.Commuting)
    (hI : C.Indep) (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) :
    ∃ β : c.FTraj, c.K β ≠ 0 := by
  have hr := t35_rank_proj C hC hI 0 ∅
  have hP : C.proj 0 ≠ 0 := by
    intro h
    rw [h] at hr
    have : cutMatrix (∅ : Finset D) (vecOp (0 : Matrix (D → Fin 2) (D → Fin 2) ℂ)) = 0 := by
      ext p q; simp [cutMatrix, vecOp]
    rw [this, Matrix.rank_zero] at hr
    exact absurd hr.symm (by positivity)
  by_contra hall
  push Not at hall
  have h := hex 0 1
  simp only [Matrix.mul_one, hall, Matrix.zero_mul, Finset.sum_const_zero] at h
  have h2 : (C.proj 0)ᴴ * C.proj 0 = 0 := by rw [t35_proj_herm C hC]; exact h.symm
  exact hP (Matrix.conjTranspose_mul_self_eq_zero.mp h2)

lemma t35_layers_le_depth {G : SimpleGraph V} {pos : D ↪ V} {R : Type} (c : HwCircuit G pos R)
    (β : c.FTraj) (hβ : c.K β ≠ 0) : c.tree.layers β.2.1 ≤ c.depth := by
  unfold HwCircuit.depth
  exact Finset.le_sup (f := fun β : c.FTraj => c.tree.layers β.2.1) (by simp [hβ])

end Parts23


/-! ## Rank-two primitives -/

section RankTwo

variable {W : Type} [Fintype W] [DecidableEq W]

lemma f1_pair_cases (S : Finset W) (u v : W) (hS : S = {u, v}) (q : ↥S) :
    q.1 = u ∨ q.1 = v := by
  have h' : q.1 ∈ ({u, v} : Finset W) := by rw [← hS]; exact q.2
  simpa using h'

lemma f1_prod_pair (S : Finset W) (u v : W) (hS : S = {u, v}) (huv : u ≠ v)
    (hu : u ∈ S) (hv : v ∈ S) (f : ↥S → ℂ) : ∏ q, f q = f ⟨u, hu⟩ * f ⟨v, hv⟩ := by
  have huniv : (Finset.univ : Finset ↥S) = {⟨u, hu⟩, ⟨v, hv⟩} := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases f1_pair_cases S u v hS q with h | h
    · left; exact Subtype.ext h
    · right; exact Subtype.ext h
  rw [huniv, Finset.prod_pair (fun h => huv (congrArg Subtype.val h))]

lemma f1_fun_ext_pair (S : Finset W) (u v : W) (hS : S = {u, v}) (hu : u ∈ S) (hv : v ∈ S)
    (x y : ↥S → Fin 2) : x = y ↔ x ⟨u, hu⟩ = y ⟨u, hu⟩ ∧ x ⟨v, hv⟩ = y ⟨v, hv⟩ := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    funext q
    rcases f1_pair_cases S u v hS q with h | h
    · have : q = ⟨u, hu⟩ := Subtype.ext h
      rw [this]; exact h1
    · have : q = ⟨v, hv⟩ := Subtype.ext h
      rw [this]; exact h2

/-- A two-site operator that is a sum of two products across the cut has Schmidt rank `≤ 2`. -/
lemma f1_SR_two (L S : Finset W) (u v : W) (hS : S = {u, v}) (hu : u ∈ L) (hv : v ∉ L)
    (huS : u ∈ S) (hvS : v ∈ S) (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ)
    (A B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ x y : ↥S → Fin 2, M x y =
      ∑ k, A k (x ⟨u, huS⟩) (y ⟨u, huS⟩) * B k (x ⟨v, hvS⟩) (y ⟨v, hvS⟩)) :
    t35_SR L 2 (embedOp S M) := by
  have huv : u ≠ v := fun h => hv (h ▸ hu)
  let P : Fin 2 → Matrix (↥L → Fin 2) (↥L → Fin 2) ℂ := fun k a b =>
    A k (a ⟨u, hu⟩) (b ⟨u, hu⟩) * (if (∀ w : ↥L, w.1 ≠ u → a w = b w) then 1 else 0)
  let Q : Fin 2 → Matrix ({w : W // w ∉ L} → Fin 2) ({w : W // w ∉ L} → Fin 2) ℂ := fun k c d =>
    B k (c ⟨v, hv⟩) (d ⟨v, hv⟩) * (if (∀ w : {w : W // w ∉ L}, w.1 ≠ v → c w = d w) then 1 else 0)
  refine ⟨P, Q, ?_⟩
  ext x y
  simp only [Matrix.sum_apply, t35_tens, P, Q, embedOp]
  by_cases h : ∀ w, w ∉ S → x w = y w
  · have h1 : ∀ w : ↥L, w.1 ≠ u → restrictCfg L x w = restrictCfg L y w := by
      intro w hw
      apply h
      rw [hS]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hw, fun h' => hv (h' ▸ w.2)⟩
    have h2 : ∀ w : {w : W // w ∉ L}, w.1 ≠ v → t35_rV L x w = t35_rV L y w := by
      intro w hw
      apply h
      rw [hS]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h' => w.2 (h' ▸ hu), hw⟩
    rw [if_pos h, hM]
    apply Finset.sum_congr rfl
    intro k _
    rw [if_pos h1, if_pos h2]
    simp only [mul_one]
    rfl
  · rw [if_neg h]
    push Not at h
    obtain ⟨w, hwS, hne⟩ := h
    have hw' : w ≠ u ∧ w ≠ v := by
      rw [hS] at hwS
      simpa using hwS
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases hwL : w ∈ L
    · rw [if_neg (show ¬ (∀ w' : ↥L, w'.1 ≠ u → restrictCfg L x w' = restrictCfg L y w') from
        fun h' => hne (h' ⟨w, hwL⟩ hw'.1))]
      simp
    · rw [if_neg (show ¬ (∀ w' : {w : W // w ∉ L}, w'.1 ≠ v → t35_rV L x w' = t35_rV L y w') from
        fun h' => hne (h' ⟨w, hwL⟩ hw'.2))]
      simp

end RankTwo

section Gates

variable {W : Type} [Fintype W] [DecidableEq W]

lemma f1_embed_smul (S : Finset W) (z : ℂ) (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) :
    embedOp S (z • M) = z • embedOp S M := by
  ext x y
  simp only [embedOp, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

lemma f1_other (S : Finset W) (u v : W) (hS : S = {u, v}) (huS : u ∈ S) (hvS : v ∈ S)
    (c t : ↥S) (hct : c ≠ t) :
    (c = ⟨u, huS⟩ ∧ t = ⟨v, hvS⟩) ∨ (c = ⟨v, hvS⟩ ∧ t = ⟨u, huS⟩) := by
  rcases f1_pair_cases S u v hS c with hc | hc <;> rcases f1_pair_cases S u v hS t with ht | ht
  · exact absurd (Subtype.ext (hc.trans ht.symm)) hct
  · left; exact ⟨Subtype.ext hc, Subtype.ext ht⟩
  · right; exact ⟨Subtype.ext hc, Subtype.ext ht⟩
  · exact absurd (Subtype.ext (hc.trans ht.symm)) hct

lemma f1_forall_ne (S : Finset W) (u v : W) (hS : S = {u, v}) (huS : u ∈ S) (hvS : v ∈ S)
    (huv : u ≠ v) (x y : ↥S → Fin 2) :
    (∀ w : ↥S, w ≠ ⟨v, hvS⟩ → x w = y w) ↔ x ⟨u, huS⟩ = y ⟨u, huS⟩ := by
  constructor
  · intro h; exact h _ (fun h' => huv (congrArg Subtype.val h'))
  · intro h w hw
    rcases f1_pair_cases S u v hS w with h1 | h1
    · have : w = ⟨u, huS⟩ := Subtype.ext h1
      rw [this]; exact h
    · exact absurd (Subtype.ext h1) hw

lemma f1_cnot_decomp (S : Finset W) (u v : W) (hS : S = {u, v}) (huv : u ≠ v) (huS : u ∈ S)
    (hvS : v ∈ S) (c t : ↥S) (hct : c ≠ t) :
    ∃ A B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ, ∀ x y : ↥S → Fin 2, QOp.cnotOn c t x y =
      ∑ k, A k (x ⟨u, huS⟩) (y ⟨u, huS⟩) * B k (x ⟨v, hvS⟩) (y ⟨v, hvS⟩) := by
  rcases f1_other S u v hS huS hvS c t hct with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨fun k a a' => if a = k ∧ a' = k then 1 else 0, fun k b b' => if b = b' + k then 1 else 0,
      ?_⟩
    intro x y
    simp only [QOp.cnotOn, f1_forall_ne S u v hS huS hvS huv x y, Fin.sum_univ_two]
    generalize x ⟨u, huS⟩ = a1
    generalize y ⟨u, huS⟩ = a2
    generalize x ⟨v, hvS⟩ = b1
    generalize y ⟨v, hvS⟩ = b2
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp <;> decide
  · refine ⟨fun k a a' => if a = a' + k then 1 else 0, fun k b b' => if b = k ∧ b' = k then 1 else 0,
      ?_⟩
    intro x y
    simp only [QOp.cnotOn, f1_forall_ne S v u (by rw [hS, Finset.pair_comm]) hvS huS (Ne.symm huv) x y,
      Fin.sum_univ_two]
    generalize x ⟨u, huS⟩ = a1
    generalize y ⟨u, huS⟩ = a2
    generalize x ⟨v, hvS⟩ = b1
    generalize y ⟨v, hvS⟩ = b2
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp <;> decide

lemma f1_cz_decomp (S : Finset W) (u v : W) (hS : S = {u, v}) (huv : u ≠ v) (huS : u ∈ S)
    (hvS : v ∈ S) (a b : ↥S) (hab : a ≠ b) :
    ∃ A B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ, ∀ x y : ↥S → Fin 2, QOp.czOn a b x y =
      ∑ k, A k (x ⟨u, huS⟩) (y ⟨u, huS⟩) * B k (x ⟨v, hvS⟩) (y ⟨v, hvS⟩) := by
  refine ⟨fun k a1 a2 => if a1 = k ∧ a2 = k then 1 else 0,
    fun k b1 b2 => if b1 = b2 then (if k = 1 ∧ b1 = 1 then -1 else 1) else 0, ?_⟩
  intro x y
  have hext := f1_fun_ext_pair S u v hS huS hvS x y
  rcases f1_other S u v hS huS hvS a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [QOp.czOn, hext, Fin.sum_univ_two]
    generalize x ⟨u, huS⟩ = a1
    generalize y ⟨u, huS⟩ = a2
    generalize x ⟨v, hvS⟩ = b1
    generalize y ⟨v, hvS⟩ = b2
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp
  · simp only [QOp.czOn, hext, Fin.sum_univ_two]
    generalize x ⟨u, huS⟩ = a1
    generalize y ⟨u, huS⟩ = a2
    generalize x ⟨v, hvS⟩ = b1
    generalize y ⟨v, hvS⟩ = b2
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp

lemma f1_meas_decomp (S : Finset W) (u v : W) (hS : S = {u, v}) (huv : u ≠ v) (huS : u ∈ S)
    (hvS : v ∈ S) (w : BinVec ↥S) (σ : ℂ) :
    ∃ A B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ, ∀ x y : ↥S → Fin 2,
      ((1 / 2 : ℂ) • (1 + σ • pauliOp w)) x y =
      ∑ k, A k (x ⟨u, huS⟩) (y ⟨u, huS⟩) * B k (x ⟨v, hvS⟩) (y ⟨v, hvS⟩) := by
  refine ⟨![(1 / 2 : ℂ) • 1, (σ / 2) • pauli1 (w (⟨u, huS⟩, 0)) (w (⟨u, huS⟩, 1))],
    ![1, pauli1 (w (⟨v, hvS⟩, 0)) (w (⟨v, hvS⟩, 1))], ?_⟩
  intro x y
  have hext := f1_fun_ext_pair S u v hS huS hvS x y
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul, pauliOp]
  rw [f1_prod_pair S u v hS huv huS hvS]
  simp only [Matrix.one_apply, hext]
  by_cases h1 : x ⟨u, huS⟩ = y ⟨u, huS⟩ <;> by_cases h2 : x ⟨v, hvS⟩ = y ⟨v, hvS⟩ <;>
    simp [h1, h2] <;> ring

end Gates

section Tree2

variable {V : Type} [Fintype V] [DecidableEq V]

lemma f1_pair (G : SimpleGraph V) (L : Finset V) (p : QOp V) (hp : HwLocal G p)
    (hc : p.Crosses L) : ∃ u v, G.Adj u v ∧ p.sites = {u, v} ∧ u ∈ L ∧ v ∉ L := by
  obtain ⟨a, ha, b, hb, haL, hbL⟩ := hc
  have hab : a ≠ b := fun h => hbL (h ▸ haL)
  rcases hp with h1 | ⟨u, v, huv, hS⟩
  · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
    rw [hw, Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  · have ha' := ha
    have hb' := hb
    rw [hS] at ha' hb'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
    refine ⟨a, b, ?_, ?_, haL, hbL⟩
    · rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2 <;> subst h1 <;> subst h2
      · exact absurd rfl hab
      · exact huv
      · exact huv.symm
      · exact absurd rfl hab
    · rw [hS]
      rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2 <;> subst h1 <;> subst h2
      · exact absurd rfl hab
      · rfl
      · exact Finset.pair_comm _ _
      · exact absurd rfl hab

lemma f1_cross_twoQubit (G : SimpleGraph V) (L : Finset V) (p : QOp V) (hp : HwLocal G p)
    (hc : p.Crosses L) : p.IsTwoQubit := by
  obtain ⟨u, v, huv, hS, -, -⟩ := f1_pair G L p hp hc
  unfold QOp.IsTwoQubit
  rw [hS, Finset.card_pair (G.ne_of_adj huv)]

lemma f1_SR_prim2 (G : SimpleGraph V) (L : Finset V) (p : QOp V) (hp : HwLocal G p)
    (hc : p.Crosses L) (hr : p.IsRankTwo) (o : Fin p.nOut) (a : Fin p.nKr) :
    t35_SR L 2 (embedOp p.sites (p.kraus o a)) := by
  obtain ⟨u, v, huv, hS, hu, hv⟩ := f1_pair G L p hp hc
  have hne : u ≠ v := G.ne_of_adj huv
  have huS : u ∈ p.sites := by rw [hS]; simp
  have hvS : v ∈ p.sites := by rw [hS]; simp
  rcases hr with ⟨-, c, t, hct, hK⟩ | ⟨-, c, t, hct, hK⟩ | ⟨-, w, b, hK⟩
  · obtain ⟨z, hz⟩ := hK o a
    obtain ⟨A, B, hAB⟩ := f1_cnot_decomp p.sites u v hS hne huS hvS c t hct
    rw [hz, f1_embed_smul]
    exact t35_SR_smul L z (f1_SR_two L p.sites u v hS hu hv huS hvS _ A B hAB)
  · obtain ⟨z, hz⟩ := hK o a
    obtain ⟨A, B, hAB⟩ := f1_cz_decomp p.sites u v hS hne huS hvS c t hct
    rw [hz, f1_embed_smul]
    exact t35_SR_smul L z (f1_SR_two L p.sites u v hS hu hv huS hvS _ A B hAB)
  · obtain ⟨z, hz⟩ := hK o a
    obtain ⟨A, B, hAB⟩ := f1_meas_decomp p.sites u v hS hne huS hvS w
      (if b o = 1 then (-1 : ℂ) else 1)
    rw [hz, f1_embed_smul]
    exact t35_SR_smul L z (f1_SR_two L p.sites u v hS hu hv huS hvS _ A B hAB)

open Classical in
lemma f1_SR_layer2 (G : SimpleGraph V) (L : Finset V) (Lr : GLayer V (HwLocal G))
    (hr : ∀ i, (Lr.prim i).IsTwoQubit → (Lr.prim i).IsRankTwo) (o : Lr.Out) (a : Lr.KIdx) :
    t35_SR L (2 ^ (Finset.univ.filter fun i => (Lr.prim i).Crosses L).card) (Lr.op o a) := by
  have h := t35_SR_list L Lr.m (fun i => embedOp (Lr.prim i).sites ((Lr.prim i).kraus (o i) (a i)))
    (fun i => if (Lr.prim i).Crosses L then 2 else 1)
    (fun i => by
      by_cases hc : (Lr.prim i).Crosses L
      · rw [if_pos hc]
        exact f1_SR_prim2 G L (Lr.prim i) (Lr.prim_ok i) hc
          (hr i (f1_cross_twoQubit G L _ (Lr.prim_ok i) hc)) _ _
      · rw [if_neg hc]
        have := t35_SR_prim G L (Lr.prim i) (Lr.prim_ok i) ((Lr.prim i).kraus (o i) (a i))
        rw [if_neg hc] at this
        exact this)
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one] at h
  exact h

lemma f1_SR_tree2 (G : SimpleGraph V) (L : Finset V) {R : Type} :
    ∀ (t : GTree V (HwLocal G) R), t.AllPrims (fun p => p.IsTwoQubit → p.IsRankTwo) →
      ∀ (β : t.Traj), t35_SR L (2 ^ t.countWith (fun p => p.Crosses L) β) (t.op β)
  | GTree.stop _, _, β => by
    simpa [GTree.op, GTree.countWith] using t35_SR_one L
  | GTree.step Lr next, hall, ⟨o, a, β⟩ => by
    simp only [GTree.AllPrims] at hall
    have h1 := f1_SR_tree2 G L (next o) (hall.2 o) β
    have h2 := f1_SR_layer2 G L Lr hall.1 o a
    have h3 := t35_SR_mul L h1 h2
    simp only [GTree.op, GTree.countWith]
    convert h3 using 1
    rw [pow_add, mul_comm]
  | GTree.coin n p hp next, hall, ⟨i, β⟩ => by
    simp only [GTree.AllPrims] at hall
    simp only [GTree.op, GTree.countWith]
    exact t35_SR_smul L _ (f1_SR_tree2 G L (next i) (hall i) β)

end Tree2

section F1

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

lemma f1_part1_rank2 {G : SimpleGraph V} {pos : D ↪ V} (C : PauliList D) (hC : C.Commuting)
    (hI : C.Indep) (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C)
    (hr : c.AllPrims (fun p => p.IsTwoQubit → p.IsRankTwo)) (L : Finset V)
    (β : c.FTraj) (hβ : c.K β ≠ 0) :
    chi C.space (dataIn pos L : Set D) ≤ c.cross L β := by
  obtain ⟨z, hz⟩ := t35_K_prop C hC c hex β
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hz
    exact hβ hz
  have h1 : (cutMatrix (dataIn pos L) (vecOp (c.K β))).rank ≤ 2 ^ c.cross L β := by
    obtain ⟨P, Q, hPQ⟩ := f1_SR_tree2 G L c.tree hr β.2.1
    have hK : c.K β = t35_Phi pos β.2.2 (fun a => ∏ w, c.ancVec w (β.1 w) (a w))
        (c.tree.op β.2.1) := rfl
    rw [hK, hPQ, t35_Phi_sum, t35_cut_sum]
    have := t35_rank_sum_le Finset.univ
      (fun i => cutMatrix (dataIn pos L) (vecOp (t35_Phi pos β.2.2
        (fun a => ∏ w, c.ancVec w (β.1 w) (a w)) (t35_tens L (P i) (Q i)))))
      (fun i => by
        rw [t35_cut_Phi_tens pos L β.2.2 (fun w t => c.ancVec w (β.1 w) t)]
        exact Matrix.rank_vecMulVec_le _ _)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  rw [hz, t35_cut_smul, t35_rank_smul z hz0, t35_rank_proj C hC hI] at h1
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h1

open Classical in
lemma f1_layer_weight (G : SimpleGraph V) {m : ℕ} (W : Fin m → Finset V) (w : Fin m → ℝ)
    (y : V → ℝ) (hw : ∀ i, 0 ≤ w i) (hy : ∀ v, 0 ≤ y v)
    (hfeas : ∀ u v, G.Adj u v →
      ∑ i ∈ Finset.univ.filter (fun i => s(u, v) ∈ edgeBoundary G (W i)), w i ≤ y u + y v)
    (Lr : GLayer V (HwLocal G)) :
    ∑ i, w i * ((Finset.univ.filter fun j => (Lr.prim j).Crosses (W i)).card : ℝ) ≤
      (if ∃ j, (Lr.prim j).IsTwoQubit then 1 else 0) * ∑ v, y v := by
  -- per primitive bound
  have hprim : ∀ j, ∑ i ∈ Finset.univ.filter (fun i => (Lr.prim j).Crosses (W i)), w i ≤
      ∑ v ∈ (Lr.prim j).sites, y v := by
    intro j
    by_cases hex : ∃ i, (Lr.prim j).Crosses (W i)
    · obtain ⟨i0, hi0⟩ := hex
      obtain ⟨u, v, huv, hS, -, -⟩ := f1_pair G (W i0) (Lr.prim j) (Lr.prim_ok j) hi0
      have hsub : Finset.univ.filter (fun i => (Lr.prim j).Crosses (W i)) ⊆
          Finset.univ.filter (fun i => s(u, v) ∈ edgeBoundary G (W i)) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        obtain ⟨a, b, hab, hS', ha, hb⟩ := f1_pair G (W i) (Lr.prim j) (Lr.prim_ok j) hi
        have hpair : s(u, v) = s(a, b) := by
          have : ({u, v} : Finset V) = {a, b} := hS.symm.trans hS'
          have hu : u ∈ ({a, b} : Finset V) := this ▸ Finset.mem_insert_self _ _
          have hv : v ∈ ({a, b} : Finset V) := this ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          have hne : u ≠ v := G.ne_of_adj huv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd rfl hne
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hne
        rw [hpair]
        classical
        unfold edgeBoundary
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (SimpleGraph.mem_edgeSet G).mpr hab, a, b, rfl, ha, hb⟩
      calc ∑ i ∈ Finset.univ.filter (fun i => (Lr.prim j).Crosses (W i)), w i
          ≤ ∑ i ∈ Finset.univ.filter (fun i => s(u, v) ∈ edgeBoundary G (W i)), w i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hw i)
        _ ≤ y u + y v := hfeas u v huv
        _ = ∑ v ∈ (Lr.prim j).sites, y v := by
            rw [hS, Finset.sum_pair (G.ne_of_adj huv)]
    · push Not at hex
      rw [Finset.filter_false_of_mem (fun i _ => hex i), Finset.sum_empty]
      exact Finset.sum_nonneg (fun v _ => hy v)
  have hswap : ∑ i, w i * ((Finset.univ.filter fun j => (Lr.prim j).Crosses (W i)).card : ℝ) =
      ∑ j, ∑ i ∈ Finset.univ.filter (fun i => (Lr.prim j).Crosses (W i)), w i := by
    simp only [Finset.sum_filter, Finset.card_filter]
    push_cast
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro i _
    split_ifs <;> simp
  rw [hswap]
  by_cases h2 : ∃ j, (Lr.prim j).IsTwoQubit
  · rw [if_pos h2, one_mul]
    calc ∑ j, ∑ i ∈ Finset.univ.filter (fun i => (Lr.prim j).Crosses (W i)), w i
        ≤ ∑ j, ∑ v ∈ (Lr.prim j).sites, y v := Finset.sum_le_sum (fun j _ => hprim j)
      _ = ∑ v ∈ Finset.univ.biUnion (fun j => (Lr.prim j).sites), y v := by
          rw [Finset.sum_biUnion]
          intro i _ j _ hij
          exact Lr.disj i j hij
      _ ≤ ∑ v, y v := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun v _ _ => hy v)
  · rw [if_neg h2, zero_mul]
    push Not at h2
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro j _
    rw [Finset.filter_false_of_mem, Finset.sum_empty]
    intro i _ hc
    exact h2 j (f1_cross_twoQubit G (W i) _ (Lr.prim_ok j) hc)

open Classical in
lemma f1_tree_weight (G : SimpleGraph V) {m : ℕ} (W : Fin m → Finset V) (w : Fin m → ℝ)
    (y : V → ℝ) (hw : ∀ i, 0 ≤ w i) (hy : ∀ v, 0 ≤ y v)
    (hfeas : ∀ u v, G.Adj u v →
      ∑ i ∈ Finset.univ.filter (fun i => s(u, v) ∈ edgeBoundary G (W i)), w i ≤ y u + y v)
    {R : Type} : ∀ (t : GTree V (HwLocal G) R) (β : t.Traj),
      ∑ i, w i * (t.countWith (fun p => p.Crosses (W i)) β : ℝ) ≤
        (t.layersWith QOp.IsTwoQubit β : ℝ) * ∑ v, y v
  | GTree.stop _, β => by simp [GTree.countWith, GTree.layersWith]
  | GTree.step Lr next, ⟨o, a, β⟩ => by
    have ih := f1_tree_weight G W w y hw hy hfeas (next o) β
    have hl := f1_layer_weight G W w y hw hy hfeas Lr
    simp only [GTree.countWith, GTree.layersWith]
    push_cast
    simp only [mul_add, Finset.sum_add_distrib, add_mul]
    convert add_le_add hl ih using 2
  | GTree.coin n p hp next, ⟨i, β⟩ => by
    simp only [GTree.countWith, GTree.layersWith]
    exact f1_tree_weight G W w y hw hy hfeas (next i) β

open Classical in
lemma f1_layersWith_le {X : Type} [DecidableEq X] [Fintype X] {ok : QOp X → Prop} {R : Type}
    (P : QOp X → Prop) : ∀ (t : GTree X ok R) (β : t.Traj), t.layersWith P β ≤ t.layers β
  | GTree.stop _, β => by simp [GTree.layersWith, GTree.layers]
  | GTree.step Lr next, ⟨o, a, β⟩ => by
    have ih := f1_layersWith_le P (next o) β
    simp only [GTree.layersWith, GTree.layers]
    have : (if ∃ i, P (Lr.prim i) then 1 else 0) ≤ (if 0 < Lr.m then 1 else 0) := by
      split_ifs with h1 h2
      · exact le_refl _
      · obtain ⟨i, _⟩ := h1
        exact absurd (Fin.pos i) h2
      · exact Nat.zero_le _
      · exact le_refl _
    omega
  | GTree.coin n p hp next, ⟨i, β⟩ => by
    simp only [GTree.layersWith, GTree.layers]
    exact f1_layersWith_le P (next i) β

end F1


/-! ## Remark 3.6: refinements -/

section R36

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

lemma r36_allPrims_mono {X : Type} [DecidableEq X] [Fintype X] {ok : QOp X → Prop} {R : Type}
    {P Q : QOp X → Prop} (h : ∀ p, P p → Q p) :
    ∀ (t : GTree X ok R), t.AllPrims P → t.AllPrims Q
  | GTree.stop _, _ => trivial
  | GTree.step Lr next, hall => by
    simp only [GTree.AllPrims] at hall ⊢
    exact ⟨fun i => h _ (hall.1 i), fun o => r36_allPrims_mono h (next o) (hall.2 o)⟩
  | GTree.coin n p hp next, hall => by
    simp only [GTree.AllPrims] at hall ⊢
    exact fun i => r36_allPrims_mono h (next i) (hall i)

open Classical in
lemma r36_SR_layerC (G : SimpleGraph V) (L : Finset V) (Lr : GLayer V (HwLocal G))
    (hr : ∀ i, (Lr.prim i).Crosses L → (Lr.prim i).IsRankTwo) (o : Lr.Out) (a : Lr.KIdx) :
    t35_SR L (2 ^ (Finset.univ.filter fun i => (Lr.prim i).Crosses L).card) (Lr.op o a) := by
  have h := t35_SR_list L Lr.m (fun i => embedOp (Lr.prim i).sites ((Lr.prim i).kraus (o i) (a i)))
    (fun i => if (Lr.prim i).Crosses L then 2 else 1)
    (fun i => by
      by_cases hc : (Lr.prim i).Crosses L
      · rw [if_pos hc]
        exact f1_SR_prim2 G L (Lr.prim i) (Lr.prim_ok i) hc (hr i hc) _ _
      · rw [if_neg hc]
        have := t35_SR_prim G L (Lr.prim i) (Lr.prim_ok i) ((Lr.prim i).kraus (o i) (a i))
        rw [if_neg hc] at this
        exact this)
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one] at h
  exact h

lemma r36_SR_treeC (G : SimpleGraph V) (L : Finset V) {R : Type} :
    ∀ (t : GTree V (HwLocal G) R), t.AllPrims (fun p => p.Crosses L → p.IsRankTwo) →
      ∀ (β : t.Traj), t35_SR L (2 ^ t.countWith (fun p => p.Crosses L) β) (t.op β)
  | GTree.stop _, _, β => by
    simpa [GTree.op, GTree.countWith] using t35_SR_one L
  | GTree.step Lr next, hall, ⟨o, a, β⟩ => by
    simp only [GTree.AllPrims] at hall
    have h1 := r36_SR_treeC G L (next o) (hall.2 o) β
    have h2 := r36_SR_layerC G L Lr hall.1 o a
    have h3 := t35_SR_mul L h1 h2
    simp only [GTree.op, GTree.countWith]
    convert h3 using 1
    rw [pow_add, mul_comm]
  | GTree.coin n p hp next, hall, ⟨i, β⟩ => by
    simp only [GTree.AllPrims] at hall
    simp only [GTree.op, GTree.countWith]
    exact t35_SR_smul L _ (r36_SR_treeC G L (next i) (hall i) β)

/-- From a Schmidt bound `2^e` on every trajectory operator to `χ ≤ e`. -/
lemma r36_chi_le {G : SimpleGraph V} {pos : D ↪ V} (C : PauliList D) (hC : C.Commuting)
    (hI : C.Indep) (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) (L : Finset V)
    (β : c.FTraj) (hβ : c.K β ≠ 0) (e : ℕ) (hSR : t35_SR L (2 ^ e) (c.tree.op β.2.1)) :
    chi C.space (dataIn pos L : Set D) ≤ e := by
  obtain ⟨z, hz⟩ := t35_K_prop C hC c hex β
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hz
    exact hβ hz
  have h1 : (cutMatrix (dataIn pos L) (vecOp (c.K β))).rank ≤ 2 ^ e := by
    obtain ⟨P, Q, hPQ⟩ := hSR
    have hK : c.K β = t35_Phi pos β.2.2 (fun a => ∏ w, c.ancVec w (β.1 w) (a w))
        (c.tree.op β.2.1) := rfl
    rw [hK, hPQ, t35_Phi_sum, t35_cut_sum]
    have := t35_rank_sum_le Finset.univ
      (fun i => cutMatrix (dataIn pos L) (vecOp (t35_Phi pos β.2.2
        (fun a => ∏ w, c.ancVec w (β.1 w) (a w)) (t35_tens L (P i) (Q i)))))
      (fun i => by
        rw [t35_cut_Phi_tens pos L β.2.2 (fun w t => c.ancVec w (β.1 w) t)]
        exact Matrix.rank_vecMulVec_le _ _)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  rw [hz, t35_cut_smul, t35_rank_smul z hz0, t35_rank_proj C hC hI] at h1
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h1

open Classical in
lemma r36_SR_layerUM (G : SimpleGraph V) (L : Finset V) (Lr : GLayer V (HwLocal G))
    (hr : ∀ i, (Lr.prim i).Crosses L → (Lr.prim i).IsUnitary ∨ (Lr.prim i).IsPauliMeas)
    (o : Lr.Out) (a : Lr.KIdx) :
    t35_SR L (2 ^ (2 * (Finset.univ.filter fun i => (Lr.prim i).Crosses L ∧
        ((Lr.prim i).IsUnitary ∧ ¬ (Lr.prim i).IsPauliMeas)).card +
      (Finset.univ.filter fun i => (Lr.prim i).Crosses L ∧ (Lr.prim i).IsPauliMeas).card))
      (Lr.op o a) := by
  have h := t35_SR_list L Lr.m (fun i => embedOp (Lr.prim i).sites ((Lr.prim i).kraus (o i) (a i)))
    (fun i => if (Lr.prim i).Crosses L ∧ (Lr.prim i).IsPauliMeas then 2 else
      if (Lr.prim i).Crosses L ∧ ((Lr.prim i).IsUnitary ∧ ¬ (Lr.prim i).IsPauliMeas) then 4 else 1)
    (fun i => by
      by_cases hcm : (Lr.prim i).Crosses L ∧ (Lr.prim i).IsPauliMeas
      · rw [if_pos hcm]
        exact f1_SR_prim2 G L (Lr.prim i) (Lr.prim_ok i) hcm.1
          (Or.inr (Or.inr ⟨f1_cross_twoQubit G L _ (Lr.prim_ok i) hcm.1, hcm.2⟩)) _ _
      · rw [if_neg hcm]
        have hp := t35_SR_prim G L (Lr.prim i) (Lr.prim_ok i) ((Lr.prim i).kraus (o i) (a i))
        by_cases hc : (Lr.prim i).Crosses L
        · have hu : (Lr.prim i).IsUnitary ∧ ¬ (Lr.prim i).IsPauliMeas := by
            rcases hr i hc with h1 | h1
            · exact ⟨h1, fun h2 => hcm ⟨hc, h2⟩⟩
            · exact absurd ⟨hc, h1⟩ hcm
          rw [if_pos ⟨hc, hu⟩]
          rw [if_pos hc] at hp
          exact hp
        · rw [if_neg (fun h' => hc h'.1)]
          rw [if_neg hc] at hp
          exact hp)
  have hprod : ∏ i, (if (Lr.prim i).Crosses L ∧ (Lr.prim i).IsPauliMeas then 2 else
      if (Lr.prim i).Crosses L ∧ ((Lr.prim i).IsUnitary ∧ ¬ (Lr.prim i).IsPauliMeas) then 4 else 1) =
      2 ^ (2 * (Finset.univ.filter fun i => (Lr.prim i).Crosses L ∧
        ((Lr.prim i).IsUnitary ∧ ¬ (Lr.prim i).IsPauliMeas)).card +
      (Finset.univ.filter fun i => (Lr.prim i).Crosses L ∧ (Lr.prim i).IsPauliMeas).card) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const_one, mul_one, Finset.filter_filter]
    have hfil : (Finset.univ.filter fun i => ¬ ((Lr.prim i).Crosses L ∧ (Lr.prim i).IsPauliMeas) ∧
        ((Lr.prim i).Crosses L ∧ ((Lr.prim i).IsUnitary ∧ ¬ (Lr.prim i).IsPauliMeas))) =
        Finset.univ.filter fun i => (Lr.prim i).Crosses L ∧
          ((Lr.prim i).IsUnitary ∧ ¬ (Lr.prim i).IsPauliMeas) := by
      apply Finset.filter_congr
      intro i _
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨fun h' => h.2.2 h'.2, h⟩
    rw [hfil, pow_add, pow_mul]
    norm_num
    ring
  rw [hprod] at h
  exact h


open Classical in
lemma r36_SR_layerUM_gen (G : SimpleGraph V) (L : Finset V) (Lr : GLayer V (HwLocal G))
    (hr : ∀ i, (Lr.prim i).Crosses L → (Lr.prim i).IsUnitary ∨ (Lr.prim i).IsPauliMeas)
    (P1 P2 : QOp V → Prop)
    (hP1 : ∀ p, P1 p ↔ p.Crosses L ∧ (p.IsUnitary ∧ ¬ p.IsPauliMeas))
    (hP2 : ∀ p, P2 p ↔ p.Crosses L ∧ p.IsPauliMeas) (o : Lr.Out) (a : Lr.KIdx) :
    t35_SR L (2 ^ (2 * (Finset.univ.filter fun i => P1 (Lr.prim i)).card +
      (Finset.univ.filter fun i => P2 (Lr.prim i)).card)) (Lr.op o a) := by
  have h := r36_SR_layerUM G L Lr hr o a
  have e1 : (Finset.univ.filter fun i => P1 (Lr.prim i)).card =
      (Finset.univ.filter fun i => (Lr.prim i).Crosses L ∧
        ((Lr.prim i).IsUnitary ∧ ¬ (Lr.prim i).IsPauliMeas)).card := by
    congr 1
    exact Finset.filter_congr (fun i _ => hP1 _)
  have e2 : (Finset.univ.filter fun i => P2 (Lr.prim i)).card =
      (Finset.univ.filter fun i => (Lr.prim i).Crosses L ∧ (Lr.prim i).IsPauliMeas).card := by
    congr 1
    exact Finset.filter_congr (fun i _ => hP2 _)
  rw [e1, e2]
  exact h

lemma r36_SR_treeUM (G : SimpleGraph V) (L : Finset V) {R : Type} :
    ∀ (t : GTree V (HwLocal G) R),
      t.AllPrims (fun p => p.Crosses L → p.IsUnitary ∨ p.IsPauliMeas) →
      ∀ (β : t.Traj), t35_SR L (2 ^ (2 * t.countWith (fun p => p.Crosses L ∧
        (p.IsUnitary ∧ ¬ p.IsPauliMeas)) β + t.countWith (fun p => p.Crosses L ∧ p.IsPauliMeas) β))
        (t.op β)
  | GTree.stop _, _, β => by
    simpa [GTree.op, GTree.countWith] using t35_SR_one L
  | GTree.step Lr next, hall, ⟨o, a, β⟩ => by
    simp only [GTree.AllPrims] at hall
    have h1 := r36_SR_treeUM G L (next o) (hall.2 o) β
    have h2 := r36_SR_layerUM_gen G L Lr hall.1
      (fun p => p.Crosses L ∧ (p.IsUnitary ∧ ¬ p.IsPauliMeas)) (fun p => p.Crosses L ∧ p.IsPauliMeas)
      (fun p => Iff.rfl) (fun p => Iff.rfl) o a
    have h3 := t35_SR_mul L h1 h2
    rw [← pow_add] at h3
    simp only [GTree.op, GTree.countWith]
    convert h3 using 2
    ring
  | GTree.coin n p hp next, hall, ⟨i, β⟩ => by
    simp only [GTree.AllPrims] at hall
    simp only [GTree.op, GTree.countWith]
    exact t35_SR_smul L _ (r36_SR_treeUM G L (next i) (hall i) β)

end R36

section R36count

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

open Classical in
lemma r36_layer_edges (G : SimpleGraph V) (L : Finset V) (Lr : GLayer V (HwLocal G)) :
    ∃ E : Finset (Sym2 V), E ⊆ edgeBoundary G L ∧ IsMatching E ∧
      E.card = (Finset.univ.filter fun i => (Lr.prim i).Crosses L).card := by
  set F := Finset.univ.filter fun i => (Lr.prim i).Crosses L
  by_cases hF : F = ∅
  · refine ⟨∅, Finset.empty_subset _, ?_, by rw [hF]; rfl⟩
    intro e he; simp at he
  obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hF
  have hcr0 : (Lr.prim i0).Crosses L := (Finset.mem_filter.mp hi0).2
  obtain ⟨v0, -, -, -, -, -⟩ := hcr0
  have hpair : ∀ i, (Lr.prim i).Crosses L →
      ∃ u v, G.Adj u v ∧ (Lr.prim i).sites = {u, v} ∧ u ∈ L ∧ v ∉ L :=
    fun i hi => f1_pair G L (Lr.prim i) (Lr.prim_ok i) hi
  let f : Fin Lr.m → Sym2 V := fun i =>
    if h : (Lr.prim i).Crosses L then s((hpair i h).choose, (hpair i h).choose_spec.choose)
    else s(v0, v0)
  have hf : ∀ i (h : (Lr.prim i).Crosses L),
      f i = s((hpair i h).choose, (hpair i h).choose_spec.choose) := fun i h => dif_pos h
  have hfS : ∀ i (h : (Lr.prim i).Crosses L), ∀ x, x ∈ f i → x ∈ (Lr.prim i).sites := by
    intro i h x hx
    obtain ⟨-, hS, -, -⟩ := (hpair i h).choose_spec.choose_spec
    rw [hf i h, Sym2.mem_iff] at hx
    rw [hS]
    rcases hx with rfl | rfl <;> simp
  have hinj : Set.InjOn f F := by
    intro i hi j hj hij
    have hci : (Lr.prim i).Crosses L := (Finset.mem_filter.mp hi).2
    have hcj : (Lr.prim j).Crosses L := (Finset.mem_filter.mp hj).2
    by_contra hne
    have hd := Lr.disj i j hne
    obtain ⟨-, hSi, -, -⟩ := (hpair i hci).choose_spec.choose_spec
    have hx : (hpair i hci).choose ∈ f i := by rw [hf i hci]; exact Sym2.mem_mk_left _ _
    have h1 := hfS i hci _ hx
    have h2 := hfS j hcj _ (hij ▸ hx)
    exact Finset.disjoint_left.mp hd h1 h2
  refine ⟨F.image f, ?_, ?_, Finset.card_image_of_injOn hinj⟩
  · intro e he
    rw [Finset.mem_image] at he
    obtain ⟨i, hi, rfl⟩ := he
    have hc : (Lr.prim i).Crosses L := (Finset.mem_filter.mp hi).2
    obtain ⟨huv, -, hu, hv⟩ := (hpair i hc).choose_spec.choose_spec
    rw [hf i hc]
    exact t35_mem_edgeBoundary G L _ _ huv hu hv
  · intro e he e' he' hne x hx hx'
    rw [Finset.mem_image] at he he'
    obtain ⟨i, hi, rfl⟩ := he
    obtain ⟨j, hj, rfl⟩ := he'
    have hci : (Lr.prim i).Crosses L := (Finset.mem_filter.mp hi).2
    have hcj : (Lr.prim j).Crosses L := (Finset.mem_filter.mp hj).2
    have hij : i ≠ j := fun h => hne (h ▸ rfl)
    exact Finset.disjoint_left.mp (Lr.disj i j hij) (hfS i hci x hx) (hfS j hcj x hx')

open Classical in
lemma r36_layer_matching (G : SimpleGraph V) (L : Finset V) (Lr : GLayer V (HwLocal G)) :
    (Finset.univ.filter fun i => (Lr.prim i).Crosses L).card ≤ bdryMatching G L := by
  obtain ⟨E, hE, hM, hcard⟩ := r36_layer_edges G L Lr
  rw [← hcard]
  unfold bdryMatching
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hE, hM⟩)

open Classical in
lemma r36_cross_le_matching (G : SimpleGraph V) (L : Finset V) {R : Type} :
    ∀ (t : GTree V (HwLocal G) R) (β : t.Traj),
      t.countWith (fun p => p.Crosses L) β ≤ t.layers β * bdryMatching G L
  | GTree.stop _, β => by simp [GTree.countWith, GTree.layers]
  | GTree.step Lr next, ⟨o, a, β⟩ => by
    have ih := r36_cross_le_matching G L (next o) β
    simp only [GTree.countWith, GTree.layers]
    have hl := r36_layer_matching G L Lr
    by_cases hm : 0 < Lr.m
    · rw [if_pos hm]
      calc _ ≤ bdryMatching G L + GTree.layers (next o) β * bdryMatching G L := by
            convert Nat.add_le_add hl ih using 2
        _ = _ := by ring
    · rw [if_neg hm]
      have : (Finset.univ.filter fun i => (Lr.prim i).Crosses L) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro i
        exact absurd i.2 (by omega)
      calc _ ≤ 0 + GTree.layers (next o) β * bdryMatching G L := by
            convert Nat.add_le_add (le_of_eq (Finset.card_eq_zero.mpr (by convert this))) ih using 2
        _ = _ := by ring
  | GTree.coin n p hp next, ⟨i, β⟩ => by
    simp only [GTree.countWith, GTree.layers]
    exact r36_cross_le_matching G L (next i) β

open Classical in
lemma r36_cross_le_cnot (G : SimpleGraph V) (L : Finset V) {R : Type} :
    ∀ (t : GTree V (HwLocal G) R), t.AllPrims (fun p => p.Crosses L → p.IsCNOT) →
      ∀ (β : t.Traj),
      t.countWith (fun p => p.Crosses L) β ≤ t.layersWith QOp.IsCNOT β * (edgeBoundary G L).card
  | GTree.stop _, _, β => by simp [GTree.countWith, GTree.layersWith]
  | GTree.step Lr next, hall, ⟨o, a, β⟩ => by
    simp only [GTree.AllPrims] at hall
    have ih := r36_cross_le_cnot G L (next o) (hall.2 o) β
    simp only [GTree.countWith, GTree.layersWith]
    have hl := t35_layer_cross_le G L Lr
    by_cases hc : ∃ i, (Lr.prim i).IsCNOT
    · rw [if_pos hc]
      calc _ ≤ (edgeBoundary G L).card + GTree.layersWith QOp.IsCNOT (next o) β *
            (edgeBoundary G L).card := by
            convert Nat.add_le_add hl ih using 2
        _ = _ := by ring
    · rw [if_neg hc]
      push Not at hc
      have : (Finset.univ.filter fun i => (Lr.prim i).Crosses L) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro i hi
        rw [Finset.mem_filter] at hi
        exact hc i (hall.1 i hi.2)
      calc _ ≤ 0 + GTree.layersWith QOp.IsCNOT (next o) β * (edgeBoundary G L).card := by
            convert Nat.add_le_add (le_of_eq (Finset.card_eq_zero.mpr (by convert this))) ih using 2
        _ = _ := by ring
  | GTree.coin n p hp next, hall, ⟨i, β⟩ => by
    simp only [GTree.AllPrims] at hall
    simp only [GTree.countWith, GTree.layersWith]
    exact r36_cross_le_cnot G L (next i) (hall i) β

end R36count


lemma l33_mem_supportedIn' {D : Type} (S : Submodule (ZMod 2) (BinVec D)) (U : Set D)
    (v : BinVec D) : v ∈ supportedIn S U ↔ v ∈ S ∧ ∀ q, q ∉ U → ∀ i, v (q, i) = 0 := by
  unfold supportedIn
  rw [Submodule.mem_inf]
  rfl

lemma t35_mem_edgeBoundary_iff {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (L : Finset V) (e : Sym2 V) :
    e ∈ edgeBoundary G L ↔ e ∈ G.edgeSet ∧ ∃ u v, e = s(u, v) ∧ u ∈ L ∧ v ∉ L := by
  classical
  unfold edgeBoundary
  rw [Finset.mem_filter]
  simp

/-! ## The Bell-pair code -/

section Bell

def r36_v0 : BinVec (Fin 2) := fun x => if x.2 = 0 then 1 else 0
def r36_v1 : BinVec (Fin 2) := fun x => if x.2 = 1 then 1 else 0

lemma r36_bell_bin : (bellPairCode.bin : Fin 2 → BinVec (Fin 2)) = ![r36_v0, r36_v1] := rfl

lemma r36_bell_comm : bellPairCode.Commuting := by
  intro i j
  have hi : ∀ k : Fin bellPairCode.r, bellPairCode.bin k = r36_v0 ∨ bellPairCode.bin k = r36_v1 := by
    intro k
    have : ∀ k' : Fin 2, (![r36_v0, r36_v1] : Fin 2 → BinVec (Fin 2)) k' = r36_v0 ∨
        (![r36_v0, r36_v1] : Fin 2 → BinVec (Fin 2)) k' = r36_v1 := by
      intro k'; fin_cases k' <;> simp
    exact this k
  rcases hi i with h1 | h1 <;> rcases hi j with h2 | h2 <;> rw [h1, h2] <;>
    simp [symp, Fin.sum_univ_two, r36_v0, r36_v1] <;> decide

lemma r36_bell_indep : bellPairCode.Indep := by
  unfold PauliList.Indep
  show LinearIndependent (ZMod 2) (![r36_v0, r36_v1] : Fin 2 → BinVec (Fin 2))
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 := congrFun hst ((0 : Fin 2), (0 : Fin 2))
  have h1 := congrFun hst ((0 : Fin 2), (1 : Fin 2))
  simp [r36_v0, r36_v1] at h0 h1
  exact ⟨h0, h1⟩

lemma r36_bell_mem (v : BinVec (Fin 2)) (hv : v ∈ bellPairCode.space) :
    ∃ a b : ZMod 2, v = a • r36_v0 + b • r36_v1 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hv
  have hc' : ∑ i : Fin 2, c i • (![r36_v0, r36_v1] : Fin 2 → BinVec (Fin 2)) i = v := hc
  rw [Fin.sum_univ_two] at hc'
  refine ⟨c (show Fin bellPairCode.r from (0 : Fin 2)), c (show Fin bellPairCode.r from (1 : Fin 2)), ?_⟩
  rw [← hc']
  rfl

lemma r36_bell_supp (U : Set (Fin 2)) (q : Fin 2) (hq : q ∉ U) :
    supportedIn bellPairCode.space U = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [l33_mem_supportedIn'] at hv
  obtain ⟨hvS, hvU⟩ := hv
  obtain ⟨a, b, rfl⟩ := r36_bell_mem v hvS
  have h0 := hvU q hq 0
  have h1 := hvU q hq 1
  simp [r36_v0, r36_v1] at h0 h1
  rw [Submodule.mem_bot, h0, h1]
  simp

lemma r36_bell_chi : chi bellPairCode.space ({0} : Set (Fin 2)) = 2 := by
  unfold chi
  rw [PauliList.space, finrank_span_eq_card r36_bell_indep, Fintype.card_fin]
  rw [← PauliList.space, r36_bell_supp ({0} : Set (Fin 2)) 1 (by simp),
    r36_bell_supp (({0} : Set (Fin 2))ᶜ) 0 (by simp), finrank_bot]
  rfl

lemma r36_bell_boundary : (edgeBoundary (⊤ : SimpleGraph (Fin 2)) {0}).card = 1 := by
  have : edgeBoundary (⊤ : SimpleGraph (Fin 2)) {0} = {s(0, 1)} := by
    ext e
    rw [t35_mem_edgeBoundary_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨-, u, v, rfl, hu, hv⟩
      rw [Finset.mem_singleton] at hu hv
      subst hu
      have : v = 1 := by
        fin_cases v
        · exact absurd rfl hv
        · rfl
      rw [this]
    · rintro rfl
      refine ⟨?_, 0, 1, rfl, Finset.mem_singleton_self _, by simp⟩
      rw [SimpleGraph.mem_edgeSet]
      simp
  rw [this, Finset.card_singleton]

end Bell

section BellCircuit

/-- Products of pairwise commuting idempotents are idempotent. -/
lemma r36_list_idem {n : Type} [Fintype n] [DecidableEq n] : ∀ (r : ℕ) (f : Fin r → Matrix n n ℂ),
    (∀ i j, f i * f j = f j * f i) → (∀ i, f i * f i = f i) →
      (List.ofFn f).prod * (List.ofFn f).prod = (List.ofFn f).prod
  | 0, f, _, _ => by simp
  | r + 1, f, hc, hi => by
    rw [List.ofFn_succ, List.prod_cons]
    have hcomm : Commute (f 0) (List.ofFn fun i => f i.succ).prod := by
      apply Commute.list_prod_right
      intro x hx
      rw [List.mem_ofFn] at hx
      obtain ⟨j, rfl⟩ := hx
      exact hc 0 j.succ
    have ih := r36_list_idem r (fun i => f i.succ) (fun i j => hc _ _) (fun i => hi _)
    calc f 0 * (List.ofFn fun i => f i.succ).prod * (f 0 * (List.ofFn fun i => f i.succ).prod)
        = f 0 * (f 0 * ((List.ofFn fun i => f i.succ).prod *
            (List.ofFn fun i => f i.succ).prod)) := by
          rw [mul_assoc, ← mul_assoc (List.ofFn fun i => f i.succ).prod, ← hcomm.eq]
          simp only [mul_assoc]
      _ = f 0 * (List.ofFn fun i => f i.succ).prod := by rw [ih, ← mul_assoc, hi 0]

lemma r36_check_sq {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (j : Fin C.r) :
    C.check j * C.check j = 1 := by
  simp only [PauliList.check, Matrix.smul_mul, Matrix.mul_smul, smul_smul, l33_pauliOp_sq]
  split_ifs <;> simp

lemma r36_proj_idem {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting)
    (s : Fin C.r → ZMod 2) : C.proj s * C.proj s = C.proj s := by
  unfold PauliList.proj
  apply r36_list_idem
  · intro i j
    have hc : Commute (C.check i) (C.check j) := t35_check_comm C hC i j
    have h1 : Commute (C.check i) (1 + (if s j = 1 then (-1 : ℂ) else 1) • C.check j) :=
      (Commute.one_right _).add_right (hc.smul_right _)
    have h2 : Commute (1 + (if s i = 1 then (-1 : ℂ) else 1) • C.check i)
        (1 + (if s j = 1 then (-1 : ℂ) else 1) • C.check j) :=
      (Commute.one_left _).add_left (h1.smul_left _)
    exact ((h2.smul_left _).smul_right _).eq
  · intro i
    have hsq := r36_check_sq C i
    have hσ : (if s i = 1 then (-1 : ℂ) else 1) * (if s i = 1 then (-1 : ℂ) else 1) = 1 := by
      split_ifs <;> norm_num
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hsq, hσ, one_smul]
    rw [show (1 : Matrix _ _ ℂ) + (if s i = 1 then (-1 : ℂ) else 1) • C.check i +
        ((if s i = 1 then (-1 : ℂ) else 1) • C.check i + 1) =
        (2 : ℂ) • (1 + (if s i = 1 then (-1 : ℂ) else 1) • C.check i) by
      rw [two_smul]; abel]
    rw [smul_smul]
    norm_num

lemma r36_sum_cons {M : Type} [AddCommMonoid M] (r : ℕ) (f : (Fin (r + 1) → ZMod 2) → M) :
    ∑ e, f e = ∑ e0 : ZMod 2, ∑ e' : Fin r → ZMod 2, f (Fin.cons e0 e') := by
  rw [← (Fin.consEquiv (fun _ => ZMod 2)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma r36_sum_list {n : Type} [Fintype n] [DecidableEq n] :
    ∀ (r : ℕ) (g : Fin r → ZMod 2 → Matrix n n ℂ),
      ∑ s : Fin r → ZMod 2, (List.ofFn fun j => g j (s j)).prod =
        (List.ofFn fun j => ∑ b : ZMod 2, g j b).prod
  | 0, g => by simp
  | r + 1, g => by
    rw [r36_sum_cons, List.ofFn_succ, List.prod_cons, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    simp only [List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ]
    rw [← Finset.mul_sum]
    congr 1
    exact r36_sum_list r (fun j => g j.succ)

lemma r36_proj_sum {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) :
    ∑ s : Fin C.r → ZMod 2, C.proj s = 1 := by
  unfold PauliList.proj
  rw [r36_sum_list C.r (fun j b => (1 / 2 : ℂ) • (1 + (if b = 1 then (-1 : ℂ) else 1) • C.check j))]
  have : ∀ j : Fin C.r, ∑ b : ZMod 2, (1 / 2 : ℂ) • (1 + (if b = 1 then (-1 : ℂ) else 1) • C.check j)
      = 1 := by
    intro j
    rw [show (∑ b : ZMod 2, (1 / 2 : ℂ) • (1 + (if b = 1 then (-1 : ℂ) else 1) • C.check j)) =
      (1 / 2 : ℂ) • (1 + (if (0 : ZMod 2) = 1 then (-1 : ℂ) else 1) • C.check j) +
      (1 / 2 : ℂ) • (1 + (if (1 : ZMod 2) = 1 then (-1 : ℂ) else 1) • C.check j) from
      Fin.sum_univ_two _]
    have h10 : ¬ ((0 : ZMod 2) = 1) := by decide
    rw [if_neg h10, if_pos rfl, ← smul_add]
    rw [show (1 : Matrix _ _ ℂ) + (1 : ℂ) • C.check j + (1 + (-1 : ℂ) • C.check j) = (2 : ℂ) • 1 by
      rw [one_smul, neg_one_smul, two_smul]; abel]
    rw [smul_smul]; norm_num
  simp only [this]
  clear this
  induction C.r with
  | zero => simp
  | succ r ih => rw [List.ofFn_succ, List.prod_cons, one_mul]; exact ih

end BellCircuit

section BellCirc2

def r36_eS : (↥(Finset.univ : Finset (Fin 2)) → Fin 2) ≃ (Fin 2 → Fin 2) where
  toFun α q := α ⟨q, Finset.mem_univ q⟩
  invFun x := restrictCfg (Finset.univ : Finset (Fin 2)) x
  left_inv α := by funext ⟨q, hq⟩; rfl
  right_inv x := by funext q; rfl

/-- Transport of an operator on `Fin 2` qubits to the register `↥univ`. -/
def r36_T (M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    Matrix (↥(Finset.univ : Finset (Fin 2)) → Fin 2) (↥(Finset.univ : Finset (Fin 2)) → Fin 2) ℂ :=
  fun α β => M (r36_eS α) (r36_eS β)

lemma r36_T_mul (M N : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    r36_T (M * N) = r36_T M * r36_T N := by
  ext α β
  simp only [r36_T, Matrix.mul_apply]
  exact (Equiv.sum_comp r36_eS (fun x => M (r36_eS α) x * N x (r36_eS β))).symm

lemma r36_T_one : r36_T 1 = 1 := by
  ext α β
  simp only [r36_T, Matrix.one_apply, r36_eS.injective.eq_iff]

lemma r36_T_sum {ι : Type} (s : Finset ι) (M : ι → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    r36_T (∑ i ∈ s, M i) = ∑ i ∈ s, r36_T (M i) := by
  ext α β
  simp [r36_T, Matrix.sum_apply]

lemma r36_T_conj (M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) : (r36_T M)ᴴ = r36_T Mᴴ := by
  ext α β
  simp [r36_T, Matrix.conjTranspose_apply]

def r36_e4 : Fin (2 ^ 2) ≃ (Fin bellPairCode.r → ZMod 2) := finFunctionFinEquiv.symm

noncomputable def r36_p : QOp (Fin 2) where
  sites := Finset.univ
  nOut := 2 ^ 2
  nKr := 1
  kraus o _ := r36_T (bellPairCode.proj (r36_e4 o))
  tp := by
    simp only [Fin.sum_univ_one, r36_T_conj, ← r36_T_mul,
      t35_proj_herm bellPairCode r36_bell_comm, r36_proj_idem bellPairCode r36_bell_comm]
    rw [← r36_T_sum, ← r36_T_one]
    congr 1
    rw [Equiv.sum_comp r36_e4 (fun s => bellPairCode.proj s)]
    exact r36_proj_sum bellPairCode

lemma r36_p_local : HwLocal (⊤ : SimpleGraph (Fin 2)) r36_p := by
  right
  refine ⟨0, 1, by simp, ?_⟩
  ext q
  fin_cases q <;> simp [r36_p]

noncomputable def r36_layer : GLayer (Fin 2) (HwLocal (⊤ : SimpleGraph (Fin 2))) where
  m := 1
  prim := fun _ => r36_p
  prim_ok := fun _ => r36_p_local
  disj := fun i j hij => absurd (Subsingleton.elim i j) hij

def r36_i0 : Fin r36_layer.m := ⟨0, Nat.zero_lt_one⟩

noncomputable def r36_circ : HwCircuit (⊤ : SimpleGraph (Fin 2)) (Function.Embedding.refl (Fin 2))
    (Fin bellPairCode.r → ZMod 2) where
  ancK := fun _ => 1
  ancVec := fun _ _ _ => 1
  anc_norm := fun w => absurd rfl (w.2 w.1)
  tree := GTree.step r36_layer (fun o => GTree.stop (r36_e4 (o r36_i0)))

instance r36_anc_empty : IsEmpty (Anc (Function.Embedding.refl (Fin 2))) :=
  ⟨fun w => w.2 w.1 rfl⟩

lemma r36_fullCfg (x : Fin 2 → Fin 2) (a : Anc (Function.Embedding.refl (Fin 2)) → Fin 2) :
    fullCfg (Function.Embedding.refl (Fin 2)) x a = x := by
  funext w
  simp only [fullCfg]
  rw [dif_pos ⟨w, rfl⟩]
  congr 1
  have h := (⟨w, rfl⟩ : ∃ q, (Function.Embedding.refl (Fin 2)) q = w).choose_spec
  exact h

lemma r36_embed (M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    embedOp (Finset.univ : Finset (Fin 2)) (r36_T M) = M := by
  ext x y
  simp only [embedOp, r36_T]
  rw [if_pos (fun w hw => absurd (Finset.mem_univ w) hw)]
  rfl

lemma r36_ofFn_one {M : Type} [Monoid M] (n : ℕ) (hn : n = 1) (f : Fin n → M) (i : Fin n) :
    (List.ofFn f).prod = f i := by
  subst hn
  rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  congr 1
  exact (Subsingleton.elim i 0).symm

lemma r36_K (β : r36_circ.FTraj) :
    r36_circ.K β = bellPairCode.proj (r36_circ.report β) := by
  obtain ⟨b1, ⟨o, k, u⟩, b2⟩ := β
  ext x y
  simp only [HwCircuit.K, HwCircuit.report, r36_circ, GTree.op, GTree.report, r36_fullCfg]
  rw [Fintype.sum_unique]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Matrix.one_mul, GLayer.op]
  rw [r36_ofFn_one r36_layer.m rfl _ r36_i0]
  show embedOp (Finset.univ : Finset (Fin 2)) (r36_T (bellPairCode.proj (r36_e4 (o r36_i0)))) x y = _
  rw [r36_embed]

end BellCirc2

section BellCirc3

lemma r36_report (b1 : (w : Anc (Function.Embedding.refl (Fin 2))) → Fin (r36_circ.ancK w))
    (o : r36_layer.Out) (k : r36_layer.KIdx) (u : (GTree.stop (r36_e4 (o r36_i0)) :
      GTree (Fin 2) (HwLocal (⊤ : SimpleGraph (Fin 2))) (Fin bellPairCode.r → ZMod 2)).Traj)
    (b2 : Anc (Function.Embedding.refl (Fin 2)) → Fin 2) :
    r36_circ.report (b1, ⟨o, k, u⟩, b2) = r36_e4 (o r36_i0) := rfl

lemma r36_inj (β β' : r36_circ.FTraj) (h : r36_circ.report β = r36_circ.report β') : β = β' := by
  obtain ⟨b1, ⟨o, k, u⟩, b2⟩ := β
  obtain ⟨b1', ⟨o', k', u'⟩, b2'⟩ := β'
  rw [r36_report, r36_report] at h
  have ho : o = o' := by
    funext i
    have hi : i = r36_i0 := by
      apply Fin.ext
      have : (i : ℕ) < 1 := i.2
      show (i : ℕ) = 0
      omega
    subst hi
    exact r36_e4.injective h
  subst ho
  have hk : k = k' := by
    funext i
    apply Fin.ext
    have h1 : ((k i : ℕ)) < 1 := (k i).2
    have h2 : ((k' i : ℕ)) < 1 := (k' i).2
    omega
  subst hk
  have hb1 : b1 = b1' := funext fun w => isEmptyElim w
  have hb2 : b2 = b2' := funext fun w => isEmptyElim w
  subst hb1 hb2
  cases u
  cases u'
  rfl

noncomputable def r36_beta (s : Fin bellPairCode.r → ZMod 2) : r36_circ.FTraj :=
  (fun w => isEmptyElim w, ⟨fun _ => r36_e4.symm s, fun _ => ⟨0, Nat.zero_lt_one⟩, ()⟩,
    fun w => isEmptyElim w)

lemma r36_beta_report (s : Fin bellPairCode.r → ZMod 2) : r36_circ.report (r36_beta s) = s := by
  show r36_e4 (r36_e4.symm s) = s
  exact r36_e4.apply_symm_apply s

lemma r36_exact : r36_circ.IsExact bellPairCode := by
  intro s ρ
  refine (Finset.sum_eq_single_of_mem (r36_beta s) ?_ ?_).trans ?_
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r36_beta_report s⟩
  · intro β hβ hne
    exact absurd (r36_inj β (r36_beta s)
      ((Finset.mem_filter.mp hβ).2.trans (r36_beta_report s).symm)) hne
  · rw [r36_K, r36_beta_report, t35_proj_herm bellPairCode r36_bell_comm]

lemma r36_proj_ne (s : Fin bellPairCode.r → ZMod 2) : bellPairCode.proj s ≠ 0 := by
  intro h
  have hr := t35_rank_proj bellPairCode r36_bell_comm r36_bell_indep s ∅
  rw [h] at hr
  have : cutMatrix (∅ : Finset (Fin 2)) (vecOp (0 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)) = 0 := by
    ext p q; simp [cutMatrix, vecOp]
  rw [this, Matrix.rank_zero] at hr
  exact absurd hr.symm (by positivity)

lemma r36_layers (β : r36_circ.FTraj) : r36_circ.tree.layers β.2.1 = 1 := by
  obtain ⟨b1, ⟨o, k, u⟩, b2⟩ := β
  show (if 0 < r36_layer.m then 1 else 0) + GTree.layers _ u = 1
  rw [if_pos (show 0 < r36_layer.m from Nat.zero_lt_one)]
  rfl

lemma r36_depth : r36_circ.depth = 1 := by
  classical
  unfold HwCircuit.depth
  apply le_antisymm
  · apply Finset.sup_le
    intro β _
    rw [r36_layers]
  · have hmem : r36_beta 0 ∈ Finset.univ.filter (fun β : r36_circ.FTraj => r36_circ.K β ≠ 0) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [r36_K]
      exact r36_proj_ne _
    calc 1 = r36_circ.tree.layers (r36_beta 0).2.1 := (r36_layers _).symm
      _ ≤ _ := Finset.le_sup (f := fun β : r36_circ.FTraj => r36_circ.tree.layers β.2.1) hmem

lemma r36_twoQubit : r36_circ.AllPrims QOp.IsTwoQubit := by
  show (r36_circ.tree).AllPrims QOp.IsTwoQubit
  refine ⟨fun i => ?_, fun o => trivial⟩
  show (Finset.univ : Finset (Fin 2)).card = 2
  rfl

end BellCirc3


/-! ## Proposition A.2: rigidity -/

section Rigid

variable {D : Type} [Fintype D] [DecidableEq D]

lemma a2_kraus_prop {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
    (K : ι → Matrix n n ℂ) (A : Matrix n n ℂ)
    (h : ∀ x y : n, ∑ i, K i * Matrix.single x y (1 : ℂ) * (K i)ᴴ =
      A * Matrix.single x y (1 : ℂ) * Aᴴ) (i : ι) :
    ∃ c : ℂ, K i = c • A := by
  have hsq : ∀ z : ℂ, z * star z = (Complex.normSq z : ℂ) := fun z => by
    rw [Complex.star_def, Complex.mul_conj]
  have hent : ∀ u x w y : n, ∑ i, K i u x * star (K i w y) = A u x * star (A w y) := by
    intro u x w y
    have := congrFun (congrFun (h x y) u) w
    rw [Matrix.sum_apply, t35_single_conj] at this
    simp only [t35_single_conj] at this
    exact this
  by_cases hA : A = 0
  · refine ⟨0, ?_⟩
    ext u x
    have h1 := hent u x u x
    rw [hA] at h1
    simp only [hsq, Matrix.zero_apply, Complex.normSq_zero, Complex.ofReal_zero,
      ← Complex.ofReal_sum] at h1
    have h2 : ∑ j, Complex.normSq (K j u x) = 0 := by exact_mod_cast h1
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp h2 i
      (Finset.mem_univ _)
    rw [Complex.normSq_eq_zero] at h3
    simp [h3]
  · obtain ⟨u0, x0, h0⟩ : ∃ u x, A u x ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hA (Matrix.ext hc)
    refine ⟨K i u0 x0 / A u0 x0, ?_⟩
    ext u x
    set a := A u x
    set a0 := A u0 x0
    set c : ι → ℂ := fun j => K j u0 x0 / a0 with hc
    have e1 : ∑ j, K j u x * star (K j u x) = a * star a := hent u x u x
    have e2 : ∑ j, K j u x * star (c j) = a := by
      have h1 : ∀ j, K j u x * star (c j) = (K j u x * star (K j u0 x0)) / star a0 := by
        intro j
        simp only [hc, star_div₀]
        ring
      simp only [h1]
      rw [← Finset.sum_div, hent u x u0 x0]
      exact mul_div_cancel_right₀ _ (star_ne_zero.mpr h0)
    have e3 : ∑ j, c j * star (K j u x) = star a := by
      have := congrArg star e2
      rw [star_sum] at this
      simpa [mul_comm] using this
    have e4 : ∑ j, c j * star (c j) = 1 := by
      have h1 : ∀ j, c j * star (c j) = (K j u0 x0 * star (K j u0 x0)) / (a0 * star a0) := by
        intro j
        simp only [hc, star_div₀]
        ring
      simp only [h1]
      rw [← Finset.sum_div, hent u0 x0 u0 x0]
      exact div_self (mul_ne_zero h0 (star_ne_zero.mpr h0))
    have key : ∑ j, (K j u x - c j * a) * star (K j u x - c j * a) = 0 := by
      have : ∀ j, (K j u x - c j * a) * star (K j u x - c j * a) =
          K j u x * star (K j u x) - star a * (K j u x * star (c j)) -
            a * (c j * star (K j u x)) + a * star a * (c j * star (c j)) := by
        intro j
        rw [star_sub, star_mul']
        ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, e1, e2,
        e3, e4]
      ring
    simp only [hsq] at key
    rw [← Complex.ofReal_sum] at key
    have h2 : ∑ j, Complex.normSq (K j u x - c j * a) = 0 := by exact_mod_cast key
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp h2 i
      (Finset.mem_univ _)
    rw [Complex.normSq_eq_zero, sub_eq_zero] at h3
    rw [Matrix.smul_apply, smul_eq_mul, h3]

lemma a2_phase_unit (θ : ℝ) : Complex.exp ((θ : ℂ) * Complex.I) *
    star (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp [Complex.conj_ofReal]

lemma a2_P_unitary (θ : ℝ) (v : BinVec D) :
    (Complex.exp ((θ : ℂ) * Complex.I) • pauliOp v) *
      (Complex.exp ((θ : ℂ) * Complex.I) • pauliOp v)ᴴ = 1 := by
  rw [Matrix.conjTranspose_smul, l33_pauliOp_herm, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    l33_pauliOp_sq, a2_phase_unit, one_smul]

lemma a2_P_unitary' (θ : ℝ) (v : BinVec D) :
    (Complex.exp ((θ : ℂ) * Complex.I) • pauliOp v)ᴴ *
      (Complex.exp ((θ : ℂ) * Complex.I) • pauliOp v) = 1 := by
  rw [Matrix.conjTranspose_smul, l33_pauliOp_herm, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    l33_pauliOp_sq, mul_comm, a2_phase_unit, one_smul]

end Rigid

section Rigid2

variable {D : Type} [Fintype D] [DecidableEq D]

lemma a2_normalize (ψ0 : (D → Fin 2) → ℂ) (h : ψ0 ≠ 0) :
    ∃ ψ : (D → Fin 2) → ℂ, ∑ x, ‖ψ x‖ ^ 2 = 1 ∧ ∃ c : ℂ, c ≠ 0 ∧ ψ0 = c • ψ := by
  set r : ℝ := ∑ x, ‖ψ0 x‖ ^ 2 with hr
  have hrpos : 0 < r := by
    obtain ⟨x, hx⟩ : ∃ x, ψ0 x ≠ 0 := by
      by_contra hc; push Not at hc; exact h (funext hc)
    have : 0 < ‖ψ0 x‖ ^ 2 := by positivity
    exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun y => ‖ψ0 y‖ ^ 2)
      (fun y _ => sq_nonneg _) (Finset.mem_univ x))
  set c : ℂ := ((Real.sqrt r : ℝ) : ℂ) with hc
  have hc0 : c ≠ 0 := by
    rw [hc]; exact_mod_cast (Real.sqrt_pos.mpr hrpos).ne'
  refine ⟨c⁻¹ • ψ0, ?_, c, hc0, by rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]⟩
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, norm_inv, ← Finset.mul_sum]
  rw [← hr, hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt hrpos.le, inv_mul_cancel₀ hrpos.ne']

lemma a2_zero_of_mulVec {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ)
    (h : ∀ φ, M *ᵥ φ = 0) : M = 0 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

lemma a2_proj_ne (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (t : Fin C.r → ZMod 2) :
    C.proj t ≠ 0 := by
  intro h
  have hr := t35_rank_proj C hC hI t ∅
  rw [h] at hr
  have : cutMatrix (∅ : Finset D) (vecOp (0 : Matrix (D → Fin 2) (D → Fin 2) ℂ)) = 0 := by
    ext p q; simp [cutMatrix, vecOp]
  rw [this, Matrix.rank_zero] at hr
  exact absurd hr.symm (by positivity)

lemma a2_vecMulVec_conj (P : Matrix (D → Fin 2) (D → Fin 2) ℂ) (w : (D → Fin 2) → ℂ) :
    Pᴴ * Matrix.vecMulVec w (star w) * P = Matrix.vecMulVec (Pᴴ *ᵥ w) (star (Pᴴ *ᵥ w)) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  congr 1
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]

variable (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
  {O : Type} [Fintype O] [DecidableEq O] {m : ℕ}
  (K : O → Fin m → Matrix (D → Fin 2) (D → Fin 2) ℂ) (s : O → Fin C.r → ZMod 2)
  (P : O → Matrix (D → Fin 2) (D → Fin 2) ℂ)

include hC in
lemma a2_R3
    (H1 : ∀ (t : Fin C.r → ZMod 2) (ψ : (D → Fin 2) → ℂ), ∑ x, ‖ψ x‖ ^ 2 = 1 →
      C.proj t *ᵥ ψ = ψ →
      ∑ o ∈ Finset.univ.filter (fun o => s o ≠ t), ∑ α, ∑ x, ‖(K o α *ᵥ ψ) x‖ ^ 2 = 0)
    (o : O) (α : Fin m) (t : Fin C.r → ZMod 2) (hst : s o ≠ t) : K o α * C.proj t = 0 := by
  apply a2_zero_of_mulVec
  intro φ
  rw [← Matrix.mulVec_mulVec]
  by_cases h0 : C.proj t *ᵥ φ = 0
  · rw [h0, Matrix.mulVec_zero]
  obtain ⟨ψ, hψ, c, hc0, hc⟩ := a2_normalize _ h0
  have hPψ : C.proj t *ᵥ ψ = ψ := by
    have : C.proj t *ᵥ (C.proj t *ᵥ φ) = C.proj t *ᵥ φ := by
      rw [Matrix.mulVec_mulVec, r36_proj_idem C hC t]
    rw [hc, Matrix.mulVec_smul] at this
    exact smul_right_injective _ hc0 this
  have hsum := H1 t ψ hψ hPψ
  have hnn : ∀ o' ∈ Finset.univ.filter (fun o => s o ≠ t),
      0 ≤ ∑ α, ∑ x, ‖(K o' α *ᵥ ψ) x‖ ^ 2 :=
    fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum o
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))).mp h1 α (Finset.mem_univ _)
  have h3 : K o α *ᵥ ψ = 0 := by
    funext x
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h2 x
      (Finset.mem_univ _)
    have h5 : ‖(K o α *ᵥ ψ) x‖ = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h4
    exact norm_eq_zero.mp h5
  rw [hc, Matrix.mulVec_smul, h3, smul_zero]

include hC in
lemma a2_R4
    (H1 : ∀ (t : Fin C.r → ZMod 2) (ψ : (D → Fin 2) → ℂ), ∑ x, ‖ψ x‖ ^ 2 = 1 →
      C.proj t *ᵥ ψ = ψ →
      ∑ o ∈ Finset.univ.filter (fun o => s o ≠ t), ∑ α, ∑ x, ‖(K o α *ᵥ ψ) x‖ ^ 2 = 0)
    (o : O) (α : Fin m) : K o α = K o α * C.proj (s o) := by
  conv_lhs => rw [← Matrix.mul_one (K o α), ← r36_proj_sum C, Finset.mul_sum]
  rw [Finset.sum_eq_single (s o)]
  · intro t _ ht
    exact a2_R3 C hC K s H1 o α t (Ne.symm ht)
  · intro h; exact absurd (Finset.mem_univ _) h

end Rigid2

section Polar

/-- The sesquilinear defect form. -/
def a2_g {ι n : Type} [Fintype ι] [Fintype n] (B : ι → Matrix n n ℂ) (A : Matrix n n ℂ) (u w : n)
    (φ1 φ2 : n → ℂ) : ℂ :=
  ∑ i, (B i *ᵥ φ1) u * star ((B i *ᵥ φ2) w) - (A *ᵥ φ1) u * star ((A *ᵥ φ2) w)

lemma a2_expand (p q r s c : ℂ) : (p + c * q) * star (r + c * s) =
    p * star r + star c * (p * star s) + c * (q * star r) + c * star c * (q * star s) := by
  rw [star_add, star_mul']; ring

lemma a2_g_add {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n] (B : ι → Matrix n n ℂ)
    (A : Matrix n n ℂ) (u w : n) (x y : n → ℂ) (c : ℂ) :
    a2_g B A u w (x + c • y) (x + c • y) = a2_g B A u w x x + star c * a2_g B A u w x y +
      c * a2_g B A u w y x + c * star c * a2_g B A u w y y := by
  simp only [a2_g, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, a2_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma a2_mulVec_single {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (x u : n) :
    (M *ᵥ Pi.single x (1 : ℂ)) u = M u x := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

lemma a2_polar {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n] (B : ι → Matrix n n ℂ)
    (A : Matrix n n ℂ)
    (hq : ∀ φ : n → ℂ, ∑ i, Matrix.vecMulVec (B i *ᵥ φ) (star (B i *ᵥ φ)) =
      Matrix.vecMulVec (A *ᵥ φ) (star (A *ᵥ φ))) (x y : n) :
    ∑ i, B i * Matrix.single x y (1 : ℂ) * (B i)ᴴ = A * Matrix.single x y (1 : ℂ) * Aᴴ := by
  ext u w
  have h0 : ∀ φ, a2_g B A u w φ φ = 0 := by
    intro φ
    have := congrFun (congrFun (hq φ) u) w
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply] at this
    simp only [a2_g, this, sub_self]
  have h1 := a2_g_add B A u w (Pi.single x 1) (Pi.single y 1) 1
  have h2 := a2_g_add B A u w (Pi.single x 1) (Pi.single y 1) Complex.I
  rw [h0, h0, h0] at h1 h2
  have hI : star Complex.I = -Complex.I := by simp [Complex.ext_iff]
  rw [hI] at h2
  simp only [star_one, one_mul, mul_one, zero_add, add_zero, mul_zero] at h1 h2
  have hxy : a2_g B A u w (Pi.single x 1) (Pi.single y 1) = 0 := by
    have : Complex.I * (2 * a2_g B A u w (Pi.single x 1) (Pi.single y 1)) = 0 := by
      linear_combination h2 - Complex.I * h1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h Complex.I_ne_zero
    · simpa using h
  simp only [a2_g, a2_mulVec_single] at hxy
  rw [Matrix.sum_apply]
  simp only [t35_single_conj]
  linear_combination hxy

end Polar

section Framed

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

lemma a2_cut_tens_mul (U : Finset D) (A : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ)
    (B : Matrix ({x : D // x ∉ U} → Fin 2) ({x : D // x ∉ U} → Fin 2) ℂ)
    (M : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    (cutMatrix U (vecOp (t35_tens U A B * M))).rank ≤ (cutMatrix U (vecOp M)).rank := by
  set X : Matrix ((↥U → Fin 2) × (↥U → Fin 2)) ((↥U → Fin 2) × (↥U → Fin 2)) ℂ :=
    fun p p' => A p.1 p'.1 * (if p.2 = p'.2 then 1 else 0)
  set Y : Matrix (({x : D // x ∉ U} → Fin 2) × ({x : D // x ∉ U} → Fin 2))
      (({x : D // x ∉ U} → Fin 2) × ({x : D // x ∉ U} → Fin 2)) ℂ :=
    fun q' q => B q.1 q'.1 * (if q'.2 = q.2 then 1 else 0)
  have h : cutMatrix U (vecOp (t35_tens U A B * M)) = X * cutMatrix U (vecOp M) * Y := by
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    have hX : ∀ (N : Matrix ((↥U → Fin 2) × (↥U → Fin 2))
        (({x : D // x ∉ U} → Fin 2) × ({x : D // x ∉ U} → Fin 2)) ℂ) (q' : _),
        (X * N) (p1, p2) q' = ∑ a, A p1 a * N (a, p2) q' := by
      intro N q'
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro a _
      simp only [X]
      rw [Finset.sum_eq_single p2]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hY : ∀ (N : Matrix ((↥U → Fin 2) × (↥U → Fin 2))
        (({x : D // x ∉ U} → Fin 2) × ({x : D // x ∉ U} → Fin 2)) ℂ),
        (N * Y) (p1, p2) (q1, q2) = ∑ c, N (p1, p2) (c, q2) * B q1 c := by
      intro N
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro c _
      simp only [Y]
      rw [Finset.sum_eq_single q2]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hY]
    simp only [hX]
    simp only [cutMatrix, vecOp, Matrix.mul_apply]
    rw [t35_sum_split U]
    simp only [t35_tens, t35_restrict_glue, t35_rV_glue]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    ring
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

lemma a2_pauli_tens (U : Finset D) (v : BinVec D) :
    pauliOp v = t35_tens U (fun x y => ∏ q : ↥U, pauli1 (v (q.1, 0)) (v (q.1, 1)) (x q) (y q))
      (fun x y => ∏ q : {x : D // x ∉ U}, pauli1 (v (q.1, 0)) (v (q.1, 1)) (x q) (y q)) := by
  ext x y
  simp only [pauliOp, t35_tens, restrictCfg, t35_rV]
  convert (Fintype.prod_subtype_mul_prod_subtype (fun q => q ∈ U)
    (fun q => pauli1 (v (q, 0)) (v (q, 1)) (x q) (y q))).symm

lemma a2_cut_pauli (U : Finset D) (v : BinVec D) (M : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    (cutMatrix U (vecOp (pauliOp v * M))).rank = (cutMatrix U (vecOp M)).rank := by
  apply le_antisymm
  · rw [a2_pauli_tens U v]
    exact a2_cut_tens_mul U _ _ M
  · calc (cutMatrix U (vecOp M)).rank = (cutMatrix U (vecOp (pauliOp v * (pauliOp v * M)))).rank := by
          rw [← Matrix.mul_assoc, l33_pauliOp_sq, Matrix.one_mul]
      _ ≤ (cutMatrix U (vecOp (pauliOp v * M))).rank := by
          rw [a2_pauli_tens U v]
          exact a2_cut_tens_mul U _ _ _

variable {G : SimpleGraph V} {pos : D ↪ V}

lemma a2_framed_Kprop (C : PauliList D) (hC : C.Commuting)
    (c : HwCircuit G pos ((Fin C.r → ZMod 2) × BinVec D)) (hex : c.IsFramedExact C)
    (β : c.FTraj) :
    ∃ z : ℂ, c.K β = z • (pauliOp (c.report β).2 * C.proj (c.report β).1) := by
  set F := Finset.univ.filter (fun β' : c.FTraj => (c.report β').1 = (c.report β).1)
  have h : ∀ ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ,
      ∑ β' : F, ((pauliOp (c.report β'.1).2)ᴴ * c.K β'.1) * ρ *
        ((pauliOp (c.report β'.1).2)ᴴ * c.K β'.1)ᴴ =
        C.proj (c.report β).1 * ρ * (C.proj (c.report β).1)ᴴ := by
    intro ρ
    rw [t35_proj_herm C hC, ← hex (c.report β).1 ρ]
    rw [← Finset.sum_coe_sort F]
    apply Finset.sum_congr rfl
    intro β' _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  obtain ⟨z, hz⟩ := t35_kraus_prop (fun β' : F => (pauliOp (c.report β'.1).2)ᴴ * c.K β'.1)
    (C.proj (c.report β).1) h ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  refine ⟨z, ?_⟩
  simp only at hz
  have : c.K β = pauliOp (c.report β).2 * ((pauliOp (c.report β).2)ᴴ * c.K β) := by
    rw [l33_pauliOp_herm, ← Matrix.mul_assoc, l33_pauliOp_sq, Matrix.one_mul]
  rw [this, hz, Matrix.mul_smul]

lemma a2_framed_rank (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (c : HwCircuit G pos ((Fin C.r → ZMod 2) × BinVec D)) (hex : c.IsFramedExact C)
    (L : Finset V) (β : c.FTraj) (hβ : c.K β ≠ 0) :
    (cutMatrix (dataIn pos L) (vecOp (c.K β))).rank = 2 ^ chi C.space (dataIn pos L : Set D) := by
  obtain ⟨z, hz⟩ := a2_framed_Kprop C hC c hex β
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hz
    exact hβ hz
  rw [hz, t35_cut_smul, t35_rank_smul z hz0, a2_cut_pauli, t35_rank_proj C hC hI]

lemma a2_framed_nonzero (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (c : HwCircuit G pos ((Fin C.r → ZMod 2) × BinVec D)) (hex : c.IsFramedExact C) :
    ∃ β : c.FTraj, c.K β ≠ 0 := by
  by_contra hall
  push Not at hall
  have h := hex 0 1
  simp only [Matrix.mul_one, hall, Matrix.mul_zero, Matrix.zero_mul, Finset.sum_const_zero] at h
  have h2 : (C.proj 0)ᴴ * C.proj 0 = 0 := by rw [t35_proj_herm C hC]; exact h.symm
  exact a2_proj_ne C hC hI 0 (Matrix.conjTranspose_mul_self_eq_zero.mp h2)

lemma a2_K_rank_le {R : Type} (c : HwCircuit G pos R) (L : Finset V) (β : c.FTraj) (e : ℕ)
    (hSR : t35_SR L (2 ^ e) (c.tree.op β.2.1)) :
    (cutMatrix (dataIn pos L) (vecOp (c.K β))).rank ≤ 2 ^ e := by
  obtain ⟨P, Q, hPQ⟩ := hSR
  have hK : c.K β = t35_Phi pos β.2.2 (fun a => ∏ w, c.ancVec w (β.1 w) (a w))
      (c.tree.op β.2.1) := rfl
  rw [hK, hPQ, t35_Phi_sum, t35_cut_sum]
  have := t35_rank_sum_le Finset.univ
    (fun i => cutMatrix (dataIn pos L) (vecOp (t35_Phi pos β.2.2
      (fun a => ∏ w, c.ancVec w (β.1 w) (a w)) (t35_tens L (P i) (Q i)))))
    (fun i => by
      rw [t35_cut_Phi_tens pos L β.2.2 (fun w t => c.ancVec w (β.1 w) t)]
      exact Matrix.rank_vecMulVec_le _ _)
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this

lemma a2_framed_chi_le (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (c : HwCircuit G pos ((Fin C.r → ZMod 2) × BinVec D)) (hex : c.IsFramedExact C)
    (L : Finset V) (β : c.FTraj) (hβ : c.K β ≠ 0) (e : ℕ)
    (hSR : t35_SR L (2 ^ e) (c.tree.op β.2.1)) :
    chi C.space (dataIn pos L : Set D) ≤ e := by
  have h1 := a2_K_rank_le c L β e hSR
  rw [a2_framed_rank C hC hI c hex L β hβ] at h1
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h1

lemma a2_framed_part1 (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (c : HwCircuit G pos ((Fin C.r → ZMod 2) × BinVec D)) (hex : c.IsFramedExact C)
    (L : Finset V) (β : c.FTraj) (hβ : c.K β ≠ 0) :
    chi C.space (dataIn pos L : Set D) ≤ 2 * c.cross L β := by
  have h1 := t35_K_rank c L β
  rw [a2_framed_rank C hC hI c hex L β hβ, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul] at h1
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h1

end Framed

section Rigid3

variable {D : Type} [Fintype D] [DecidableEq D]
variable (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
  {O : Type} [Fintype O] [DecidableEq O] {m : ℕ}
  (K : O → Fin m → Matrix (D → Fin 2) (D → Fin 2) ℂ) (s : O → Fin C.r → ZMod 2)
  (P : O → Matrix (D → Fin 2) (D → Fin 2) ℂ)

lemma a2_vmv_smul (c : ℂ) (w : (D → Fin 2) → ℂ) :
    Matrix.vecMulVec (c • w) (star (c • w)) = (c * star c) • Matrix.vecMulVec w (star w) := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul',
    Matrix.smul_apply]
  ring

include hC in
lemma a2_R5
    (H2 : ∀ (t : Fin C.r → ZMod 2) (ψ : (D → Fin 2) → ℂ), ∑ x, ‖ψ x‖ ^ 2 = 1 →
      C.proj t *ᵥ ψ = ψ →
      ∑ o ∈ Finset.univ.filter (fun o => s o = t), ∑ α,
        (P o)ᴴ * Matrix.vecMulVec (K o α *ᵥ ψ) (star (K o α *ᵥ ψ)) * P o =
        Matrix.vecMulVec ψ (star ψ))
    (t : Fin C.r → ZMod 2) (o : O) (hso : s o = t) (α : Fin m) :
    ∃ c : ℂ, (P o)ᴴ * K o α * C.proj t = c • C.proj t := by
  set F := Finset.univ.filter (fun o => s o = t)
  let B : {o // o ∈ F} × Fin m → Matrix (D → Fin 2) (D → Fin 2) ℂ :=
    fun i => (P i.1.1)ᴴ * K i.1.1 i.2 * C.proj t
  have hsum : ∀ (f : O → Fin m → Matrix (D → Fin 2) (D → Fin 2) ℂ),
      ∑ i : {o // o ∈ F} × Fin m, f i.1.1 i.2 = ∑ o ∈ F, ∑ α, f o α := by
    intro f
    rw [Fintype.sum_prod_type]
    exact Finset.sum_coe_sort F (fun o => ∑ α, f o α)
  have hq : ∀ φ : (D → Fin 2) → ℂ, ∑ i, Matrix.vecMulVec (B i *ᵥ φ) (star (B i *ᵥ φ)) =
      Matrix.vecMulVec (C.proj t *ᵥ φ) (star (C.proj t *ᵥ φ)) := by
    intro φ
    have hB : ∀ i, B i *ᵥ φ = ((P i.1.1)ᴴ * K i.1.1 i.2) *ᵥ (C.proj t *ᵥ φ) := by
      intro i; simp only [B, Matrix.mulVec_mulVec]
    simp only [hB]
    by_cases h0 : C.proj t *ᵥ φ = 0
    · simp [h0]
    obtain ⟨ψ, hψ, c, hc0, hc⟩ := a2_normalize _ h0
    have hPψ : C.proj t *ᵥ ψ = ψ := by
      have : C.proj t *ᵥ (C.proj t *ᵥ φ) = C.proj t *ᵥ φ := by
        rw [Matrix.mulVec_mulVec, r36_proj_idem C hC t]
      rw [hc, Matrix.mulVec_smul] at this
      exact smul_right_injective _ hc0 this
    have h2 := H2 t ψ hψ hPψ
    rw [hc]
    simp only [Matrix.mulVec_smul, a2_vmv_smul]
    rw [← Finset.smul_sum]
    congr 1
    rw [← h2, ← hsum (fun o α => (P o)ᴴ * Matrix.vecMulVec (K o α *ᵥ ψ) (star (K o α *ᵥ ψ)) * P o)]
    apply Finset.sum_congr rfl
    intro i _
    rw [a2_vecMulVec_conj, Matrix.mulVec_mulVec]
  have hpol := a2_polar B (C.proj t) hq
  have hpol' : ∀ x y, ∑ i, B i * Matrix.single x y (1 : ℂ) * (B i)ᴴ =
      C.proj t * Matrix.single x y (1 : ℂ) * (C.proj t)ᴴ := hpol
  exact a2_kraus_prop B (C.proj t) hpol' ⟨⟨o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hso⟩⟩, α⟩

include hC in
lemma a2_R6
    (hPu : ∀ o, P o * (P o)ᴴ = 1)
    (H1 : ∀ (t : Fin C.r → ZMod 2) (ψ : (D → Fin 2) → ℂ), ∑ x, ‖ψ x‖ ^ 2 = 1 →
      C.proj t *ᵥ ψ = ψ →
      ∑ o ∈ Finset.univ.filter (fun o => s o ≠ t), ∑ α, ∑ x, ‖(K o α *ᵥ ψ) x‖ ^ 2 = 0)
    (H2 : ∀ (t : Fin C.r → ZMod 2) (ψ : (D → Fin 2) → ℂ), ∑ x, ‖ψ x‖ ^ 2 = 1 →
      C.proj t *ᵥ ψ = ψ →
      ∑ o ∈ Finset.univ.filter (fun o => s o = t), ∑ α,
        (P o)ᴴ * Matrix.vecMulVec (K o α *ᵥ ψ) (star (K o α *ᵥ ψ)) * P o =
        Matrix.vecMulVec ψ (star ψ))
    (o : O) (α : Fin m) : ∃ c : ℂ, K o α = c • (P o * C.proj (s o)) := by
  obtain ⟨c, hc⟩ := a2_R5 C hC K s P H2 (s o) o rfl α
  refine ⟨c, ?_⟩
  calc K o α = K o α * C.proj (s o) := a2_R4 C hC K s H1 o α
    _ = P o * ((P o)ᴴ * K o α * C.proj (s o)) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPu, Matrix.one_mul]
    _ = c • (P o * C.proj (s o)) := by rw [hc, Matrix.mul_smul]

end Rigid3

section Rigid4

variable {D : Type} [Fintype D] [DecidableEq D]
variable (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
  {O : Type} [Fintype O] [DecidableEq O] {m : ℕ}
  (K : O → Fin m → Matrix (D → Fin 2) (D → Fin 2) ℂ) (s : O → Fin C.r → ZMod 2)
  (P : O → Matrix (D → Fin 2) (D → Fin 2) ℂ)

include hC hI in
lemma a2_code_vec (t : Fin C.r → ZMod 2) :
    ∃ ψ : (D → Fin 2) → ℂ, ∑ x, ‖ψ x‖ ^ 2 = 1 ∧ C.proj t *ᵥ ψ = ψ := by
  have hne := a2_proj_ne C hC hI t
  obtain ⟨j, hj⟩ : ∃ j, C.proj t *ᵥ Pi.single j 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hne
    ext i j
    have := congrFun (hc j) i
    rw [a2_mulVec_single] at this
    exact this
  obtain ⟨ψ, hψ, c, hc0, hc⟩ := a2_normalize _ hj
  refine ⟨ψ, hψ, ?_⟩
  have : C.proj t *ᵥ (C.proj t *ᵥ Pi.single j 1) = C.proj t *ᵥ Pi.single j 1 := by
    rw [Matrix.mulVec_mulVec, r36_proj_idem C hC t]
  rw [hc, Matrix.mulVec_smul] at this
  exact smul_right_injective _ hc0 this

include hC hI in
lemma a2_R7 (hPu' : ∀ o, (P o)ᴴ * P o = 1) (c : O → Fin m → ℂ)
    (hc : ∀ o α, K o α = c o α • (P o * C.proj (s o)))
    (H2 : ∀ (t : Fin C.r → ZMod 2) (ψ : (D → Fin 2) → ℂ), ∑ x, ‖ψ x‖ ^ 2 = 1 →
      C.proj t *ᵥ ψ = ψ →
      ∑ o ∈ Finset.univ.filter (fun o => s o = t), ∑ α,
        (P o)ᴴ * Matrix.vecMulVec (K o α *ᵥ ψ) (star (K o α *ᵥ ψ)) * P o =
        Matrix.vecMulVec ψ (star ψ))
    (t : Fin C.r → ZMod 2) :
    ∑ o ∈ Finset.univ.filter (fun o => s o = t), ∑ α, c o α * star (c o α) = 1 := by
  obtain ⟨ψ, hψ, hPψ⟩ := a2_code_vec C hC hI t
  have h2 := H2 t ψ hψ hPψ
  have hterm : ∀ o ∈ Finset.univ.filter (fun o => s o = t), ∀ α,
      (P o)ᴴ * Matrix.vecMulVec (K o α *ᵥ ψ) (star (K o α *ᵥ ψ)) * P o =
        (c o α * star (c o α)) • Matrix.vecMulVec ψ (star ψ) := by
    intro o ho α
    have hso : s o = t := (Finset.mem_filter.mp ho).2
    rw [a2_vecMulVec_conj, hc o α, hso, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hPψ,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, hPu', Matrix.one_mulVec, a2_vmv_smul]
  rw [Finset.sum_congr rfl (fun o ho => Finset.sum_congr rfl (fun α _ => hterm o ho α))] at h2
  simp only [← Finset.sum_smul] at h2
  obtain ⟨x, hx⟩ : ∃ x, ψ x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    simp [hcon] at hψ
  have he := congrFun (congrFun h2 x) x
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul] at he
  have hne : ψ x * star (ψ x) ≠ 0 := mul_ne_zero hx (star_ne_zero.mpr hx)
  exact mul_right_cancel₀ hne (by rw [one_mul]; exact he)

lemma a2_C2 (hPu' : ∀ o, (P o)ᴴ * P o = 1) (hC : C.Commuting) (c : O → Fin m → ℂ)
    (hc : ∀ o α, K o α = c o α • (P o * C.proj (s o))) (t : Fin C.r → ZMod 2)
    (hsum : ∑ o ∈ Finset.univ.filter (fun o => s o = t), ∑ α, c o α * star (c o α) = 1)
    (X : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    ∑ o ∈ Finset.univ.filter (fun o => s o = t), ∑ α,
      (P o)ᴴ * (K o α * X * (K o α)ᴴ) * P o = C.proj t * X * C.proj t := by
  have hterm : ∀ o ∈ Finset.univ.filter (fun o => s o = t), ∀ α,
      (P o)ᴴ * (K o α * X * (K o α)ᴴ) * P o = (c o α * star (c o α)) • (C.proj t * X * C.proj t) := by
    intro o ho α
    have hso : s o = t := (Finset.mem_filter.mp ho).2
    rw [hc o α, hso, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      t35_proj_herm C hC]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    · ring
    · simp only [← Matrix.mul_assoc, hPu', Matrix.one_mul]
      simp only [Matrix.mul_assoc, hPu', Matrix.mul_one]
  rw [Finset.sum_congr rfl (fun o ho => Finset.sum_congr rfl (fun α _ => hterm o ho α))]
  simp only [← Finset.sum_smul]
  rw [hsum, one_smul]

lemma a2_C3 (hPu' : ∀ o, (P o)ᴴ * P o = 1) (hC : C.Commuting) (c : O → Fin m → ℂ)
    (hc : ∀ o α, K o α = c o α • (P o * C.proj (s o))) (t : Fin C.r → ZMod 2)
    (hsum : ∑ o ∈ Finset.univ.filter (fun o => s o = t), ∑ α, c o α * star (c o α) = 1)
    (Rf : Type) [Fintype Rf] [DecidableEq Rf]
    (X : Matrix ((D → Fin 2) × Rf) ((D → Fin 2) × Rf) ℂ) :
    ∑ o ∈ Finset.univ.filter (fun o => s o = t), ∑ α,
      ((P o) ⊗ₖ (1 : Matrix Rf Rf ℂ))ᴴ * ((K o α) ⊗ₖ (1 : Matrix Rf Rf ℂ)) * X *
        ((K o α) ⊗ₖ (1 : Matrix Rf Rf ℂ))ᴴ * ((P o) ⊗ₖ (1 : Matrix Rf Rf ℂ)) =
      (C.proj t ⊗ₖ (1 : Matrix Rf Rf ℂ)) * X * (C.proj t ⊗ₖ (1 : Matrix Rf Rf ℂ)) := by
  have hterm : ∀ o ∈ Finset.univ.filter (fun o => s o = t), ∀ α,
      ((P o) ⊗ₖ (1 : Matrix Rf Rf ℂ))ᴴ * ((K o α) ⊗ₖ (1 : Matrix Rf Rf ℂ)) * X *
        ((K o α) ⊗ₖ (1 : Matrix Rf Rf ℂ))ᴴ * ((P o) ⊗ₖ (1 : Matrix Rf Rf ℂ)) =
      (c o α * star (c o α)) •
        ((C.proj t ⊗ₖ (1 : Matrix Rf Rf ℂ)) * X * (C.proj t ⊗ₖ (1 : Matrix Rf Rf ℂ))) := by
    intro o ho α
    have hso : s o = t := (Finset.mem_filter.mp ho).2
    rw [hc o α, hso, Matrix.smul_kronecker, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, t35_proj_herm C hC]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    · ring
    · rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc, hPu', Matrix.one_mul,
        Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
        Matrix.mul_assoc, hPu', Matrix.mul_one]
      simp only [Matrix.mul_assoc]
  rw [Finset.sum_congr rfl (fun o ho => Finset.sum_congr rfl (fun α _ => hterm o ho α))]
  simp only [← Finset.sum_smul]
  rw [hsum, one_smul]

end Rigid4


/-! ## Corollary 3.9: fidelity of block-orthogonal mixtures -/

section C39sqrt

open scoped MatrixOrder in
lemma c39_hsqrt_unique {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (hB : B.PosSemidef) (hBB : B * B = A) : hsqrt A = B := by
  have hA : A.PosSemidef := by
    rw [← hBB]
    have := hB.1
    nth_rewrite 1 [← this]
    exact Matrix.posSemidef_conjTranspose_mul_self B
  have hcfc : hsqrt A = cfc Real.sqrt A := by
    rw [hA.1.cfc_eq]
    unfold hsqrt
    rw [dif_pos hA.1]
    rfl
  rw [hcfc]
  have h0A : (0 : Matrix n n ℂ) ≤ A := by rwa [Matrix.nonneg_iff_posSemidef]
  have h0B : (0 : Matrix n n ℂ) ≤ B := by rwa [Matrix.nonneg_iff_posSemidef]
  rw [← cfcₙ_eq_cfc, ← CFC.sqrt_eq_real_sqrt A h0A]
  exact CFC.sqrt_unique hBB h0B

/-- squared norm of a vector -/
noncomputable def c39_n2 {X : Type} [Fintype X] (u : X → ℂ) : ℝ := ∑ x, ‖u x‖ ^ 2

lemma c39_n2_nonneg {X : Type} [Fintype X] (u : X → ℂ) : 0 ≤ c39_n2 u :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma c39_dot_self {X : Type} [Fintype X] (u : X → ℂ) : star u ⬝ᵥ u = (c39_n2 u : ℂ) := by
  unfold c39_n2 dotProduct
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; ring

lemma c39_n2_zero {X : Type} [Fintype X] (u : X → ℂ) (h : c39_n2 u = 0) : u = 0 := by
  funext x
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h x (Finset.mem_univ _)
  have h5 : ‖u x‖ = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  exact norm_eq_zero.mp h5

lemma c39_sqrt_orth {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    (u : ι → X → ℂ) (horth : ∀ i j, i ≠ j → star (u i) ⬝ᵥ u j = 0) (d : ι → ℝ)
    (hd : ∀ i, 0 ≤ d i) :
    hsqrt (∑ i, (d i : ℂ) • Matrix.vecMulVec (u i) (star (u i))) =
      ∑ i, ((Real.sqrt (d i) / Real.sqrt (c39_n2 (u i)) : ℝ) : ℂ) •
        Matrix.vecMulVec (u i) (star (u i)) := by
  apply c39_hsqrt_unique
  · apply Matrix.posSemidef_sum
    intro i _
    apply (Matrix.posSemidef_vecMulVec_self_star (u i)).smul
    exact Complex.zero_le_real.mpr (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.vecMulVec_mul_vecMulVec,
        c39_dot_self]
      by_cases h0 : c39_n2 (u i) = 0
      · rw [c39_n2_zero (u i) h0]
        ext x y
        simp
      · have hpos : 0 < c39_n2 (u i) := lt_of_le_of_ne (c39_n2_nonneg _) (Ne.symm h0)
        have : ((Real.sqrt (d i) / Real.sqrt (c39_n2 (u i)) : ℝ) : ℂ) *
            ((Real.sqrt (d i) / Real.sqrt (c39_n2 (u i)) : ℝ) : ℂ) * (c39_n2 (u i) : ℂ) =
            (d i : ℂ) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
          congr 1
          rw [div_mul_div_comm, Real.mul_self_sqrt (hd i), Real.mul_self_sqrt hpos.le,
            div_mul_cancel₀ _ hpos.ne']
        ext x y
        simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
        rw [← this]
        ring
    · intro j _ hji
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, horth i j (Ne.symm hji),
        zero_smul]
      ext x y; simp
    · intro h; exact absurd (Finset.mem_univ _) h

lemma c39_trace_orth {ι X : Type} [Fintype ι] [Fintype X] [DecidableEq X] (u : ι → X → ℂ)
    (e : ι → ℝ) :
    Matrix.trace (∑ i, (e i : ℂ) • Matrix.vecMulVec (u i) (star (u i))) =
      ∑ i, ((e i * c39_n2 (u i) : ℝ) : ℂ) := by
  rw [Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.trace_smul, Matrix.trace_vecMulVec, dotProduct_comm, c39_dot_self, smul_eq_mul]
  push_cast; ring

end C39sqrt

section C39sand

lemma c39_star_dot {X : Type} [Fintype X] (u k : X → ℂ) :
    star k ⬝ᵥ u = star (star u ⬝ᵥ k) := by
  unfold dotProduct
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Pi.star_apply, star_mul', star_star]
  ring

lemma c39_triple {X : Type} [Fintype X] [DecidableEq X] (u k u' : X → ℂ) :
    Matrix.vecMulVec u (star u) * Matrix.vecMulVec k (star k) * Matrix.vecMulVec u' (star u') =
      ((star u ⬝ᵥ k) * (star k ⬝ᵥ u')) • Matrix.vecMulVec u (star u') := by
  rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec]
  ext x y
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
    smul_dotProduct]
  ring

lemma c39_sandwich {ι κ X : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype X]
    [DecidableEq X] (u : ι → X → ℂ) (k : κ → X → ℂ) (e : ι → ℝ) (w : ℝ)
    (hcross : ∀ s s' β, s ≠ s' → (star (u s) ⬝ᵥ k β) * (star (k β) ⬝ᵥ u s') = 0) :
    (∑ s, (e s : ℂ) • Matrix.vecMulVec (u s) (star (u s))) *
      (∑ β, (w : ℂ) • Matrix.vecMulVec (k β) (star (k β))) *
      (∑ s, (e s : ℂ) • Matrix.vecMulVec (u s) (star (u s))) =
    ∑ s, ((e s * e s * w * ∑ β, ‖star (u s) ⬝ᵥ k β‖ ^ 2 : ℝ) : ℂ) •
      Matrix.vecMulVec (u s) (star (u s)) := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  have hterm : ∀ β i, (e i : ℂ) • Matrix.vecMulVec (u i) (star (u i)) *
      ((w : ℂ) • Matrix.vecMulVec (k β) (star (k β))) *
      ((e s : ℂ) • Matrix.vecMulVec (u s) (star (u s))) =
      ((e i : ℂ) * w * e s * ((star (u i) ⬝ᵥ k β) * (star (k β) ⬝ᵥ u s))) •
        Matrix.vecMulVec (u i) (star (u s)) := by
    intro β i
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [c39_triple, smul_smul]
    congr 1
    ring
  simp only [hterm]
  push_cast
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro β _
  rw [Finset.sum_eq_single s]
  · congr 1
    rw [c39_star_dot (u s) (k β), Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  · intro i _ hi
    rw [hcross i s β hi, mul_zero, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

end C39sand

section C39fid

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  {G : SimpleGraph V} {pos : D ↪ V}

noncomputable def c39_u (C : PauliList D) (s : Fin C.r → ZMod 2) :
    (Fin C.r → ZMod 2) × ((D → Fin 2) × (D → Fin 2)) → ℂ :=
  fun x => if x.1 = s then vecOp (C.proj s) x.2 else 0

noncomputable def c39_k (C : PauliList D) (c : HwCircuit G pos (Fin C.r → ZMod 2)) (β : c.FTraj) :
    (Fin C.r → ZMod 2) × ((D → Fin 2) × (D → Fin 2)) → ℂ :=
  fun x => if x.1 = c.report β then vecOp (c.K β) x.2 else 0

def c39_ip (A B : Matrix (D → Fin 2) (D → Fin 2) ℂ) : ℂ := ∑ p, star (vecOp A p) * vecOp B p

lemma c39_ideal (C : PauliList D) :
    idealOut C = ∑ s, ((((2 : ℝ) ^ Fintype.card D)⁻¹ : ℝ) : ℂ) •
      Matrix.vecMulVec (c39_u C s) (star (c39_u C s)) := by
  ext x y
  rw [Matrix.sum_apply, Finset.sum_eq_single x.1]
  · simp only [idealOut, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, c39_u,
      smul_eq_mul]
    push_cast
    by_cases h : x.1 = y.1
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
      simp
  · intro s _ hs
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, c39_u, smul_eq_mul]
    rw [if_neg (Ne.symm hs)]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma c39_approx (C : PauliList D) (c : HwCircuit G pos (Fin C.r → ZMod 2)) :
    approxOut C c = ∑ β, ((((2 : ℝ) ^ Fintype.card D)⁻¹ : ℝ) : ℂ) •
      Matrix.vecMulVec (c39_k C c β) (star (c39_k C c β)) := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [approxOut, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, c39_k,
    smul_eq_mul]
  push_cast
  by_cases h : x.1 = y.1
  · rw [if_pos h, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro β _
    by_cases hb : c.report β = x.1
    · rw [if_pos hb, if_pos hb.symm, if_pos (h.symm.trans hb.symm)]
    · rw [if_neg hb, if_neg (fun h' => hb h'.symm)]
      simp
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro β _
    by_cases hb : x.1 = c.report β
    · rw [if_pos hb, if_neg (fun h' => h (hb.trans h'.symm))]
      simp
    · rw [if_neg hb]
      simp

end C39fid

section C39fid2

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  {G : SimpleGraph V} {pos : D ↪ V}

lemma c39_dot_split (C : PauliList D) (f : (Fin C.r → ZMod 2) × ((D → Fin 2) × (D → Fin 2)) → ℂ)
    (s : Fin C.r → ZMod 2) (g : ((D → Fin 2) × (D → Fin 2)) → ℂ) :
    ∑ x : (Fin C.r → ZMod 2) × ((D → Fin 2) × (D → Fin 2)), (if x.1 = s then g x.2 else 0) * f x =
      ∑ p, g p * f (s, p) := by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro p _
    simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma c39_u_orth (C : PauliList D) (s s' : Fin C.r → ZMod 2) (h : s ≠ s') :
    star (c39_u C s) ⬝ᵥ c39_u C s' = 0 := by
  unfold dotProduct
  apply Finset.sum_eq_zero
  intro x _
  simp only [Pi.star_apply, c39_u]
  by_cases h1 : x.1 = s
  · rw [if_neg (fun h2 => h (h1.symm.trans h2))]
    simp
  · rw [if_neg h1]
    simp

lemma c39_uk (C : PauliList D) (c : HwCircuit G pos (Fin C.r → ZMod 2)) (s : Fin C.r → ZMod 2)
    (β : c.FTraj) :
    star (c39_u C s) ⬝ᵥ c39_k C c β =
      if c.report β = s then c39_ip (C.proj s) (c.K β) else 0 := by
  unfold dotProduct
  have : ∀ x : (Fin C.r → ZMod 2) × ((D → Fin 2) × (D → Fin 2)),
      (star (c39_u C s)) x * c39_k C c β x =
        (if x.1 = s then star (vecOp (C.proj s) x.2) else 0) * c39_k C c β x := by
    intro x
    simp only [Pi.star_apply, c39_u]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun x _ => this x),
    c39_dot_split C (c39_k C c β) s (fun p => star (vecOp (C.proj s) p))]
  unfold c39_ip
  by_cases hb : c.report β = s
  · rw [if_pos hb]
    apply Finset.sum_congr rfl
    intro p _
    simp only [c39_k]
    rw [if_pos hb.symm]
  · rw [if_neg hb]
    apply Finset.sum_eq_zero
    intro p _
    simp only [c39_k]
    rw [if_neg (fun h => hb h.symm)]
    simp

lemma c39_cross (C : PauliList D) (c : HwCircuit G pos (Fin C.r → ZMod 2))
    (s s' : Fin C.r → ZMod 2) (β : c.FTraj) (h : s ≠ s') :
    (star (c39_u C s) ⬝ᵥ c39_k C c β) * (star (c39_k C c β) ⬝ᵥ c39_u C s') = 0 := by
  rw [c39_star_dot (c39_u C s') (c39_k C c β), c39_uk, c39_uk]
  by_cases hb : c.report β = s
  · rw [if_neg (fun h' => h (hb.symm.trans h'))]
    simp
  · rw [if_neg hb]
    simp

lemma c39_n2_u (C : PauliList D) (s : Fin C.r → ZMod 2) :
    c39_n2 (c39_u C s) = c39_n2 (vecOp (C.proj s)) := by
  unfold c39_n2
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
  · simp [c39_u]
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro p _
    simp [c39_u, hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma c39_n2_pos (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (s : Fin C.r → ZMod 2) :
    0 < c39_n2 (c39_u C s) := by
  rw [c39_n2_u]
  rcases lt_or_eq_of_le (c39_n2_nonneg (vecOp (C.proj s))) with h | h
  · exact h
  · exfalso
    have h0 := c39_n2_zero _ h.symm
    apply a2_proj_ne C hC hI s
    ext x y
    exact congrFun h0 (x, y)

end C39fid2

section C39fid3

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  {G : SimpleGraph V} {pos : D ↪ V}

/-- `b_s = ∑_β |⟨u_s, k_β⟩|²`. -/
noncomputable def c39_b (C : PauliList D) (c : HwCircuit G pos (Fin C.r → ZMod 2))
    (s : Fin C.r → ZMod 2) : ℝ :=
  ∑ β, ‖star (c39_u C s) ⬝ᵥ c39_k C c β‖ ^ 2

lemma c39_fid (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) :
    fidelity (approxOut C c) (idealOut C) =
      (((2 : ℝ) ^ Fintype.card D)⁻¹ * ∑ s, Real.sqrt (c39_b C c s)) ^ 2 := by
  set w : ℝ := ((2 : ℝ) ^ Fintype.card D)⁻¹ with hwdef
  have hw : 0 ≤ w := by positivity
  set e : (Fin C.r → ZMod 2) → ℝ := fun s => Real.sqrt w / Real.sqrt (c39_n2 (c39_u C s)) with he
  have he0 : ∀ s, 0 ≤ e s := fun s => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h1 : hsqrt (idealOut C) = ∑ s, ((e s : ℝ) : ℂ) •
      Matrix.vecMulVec (c39_u C s) (star (c39_u C s)) := by
    rw [c39_ideal]
    exact c39_sqrt_orth (c39_u C) (c39_u_orth C) (fun _ => w) (fun _ => hw)
  set d' : (Fin C.r → ZMod 2) → ℝ := fun s => e s * e s * w * c39_b C c s with hd'
  have hd'0 : ∀ s, 0 ≤ d' s := fun s =>
    mul_nonneg (mul_nonneg (mul_nonneg (he0 s) (he0 s)) hw)
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have h2 : hsqrt (idealOut C) * approxOut C c * hsqrt (idealOut C) =
      ∑ s, ((d' s : ℝ) : ℂ) • Matrix.vecMulVec (c39_u C s) (star (c39_u C s)) := by
    rw [h1, c39_approx]
    exact c39_sandwich (c39_u C) (c39_k C c) e w (fun s s' β h => c39_cross C c s s' β h)
  have h3 : hsqrt (hsqrt (idealOut C) * approxOut C c * hsqrt (idealOut C)) =
      ∑ s, ((Real.sqrt (d' s) / Real.sqrt (c39_n2 (c39_u C s)) : ℝ) : ℂ) •
        Matrix.vecMulVec (c39_u C s) (star (c39_u C s)) := by
    rw [h2]
    exact c39_sqrt_orth (c39_u C) (c39_u_orth C) d' hd'0
  unfold fidelity
  rw [h3, c39_trace_orth, ← Complex.ofReal_sum, Complex.ofReal_re]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hn := c39_n2_pos C hC hI s
  have hsn : 0 < Real.sqrt (c39_n2 (c39_u C s)) := Real.sqrt_pos.mpr hn
  have hsq : Real.sqrt (d' s) = e s * Real.sqrt w * Real.sqrt (c39_b C c s) := by
    simp only [hd']
    rw [Real.sqrt_mul (mul_nonneg (mul_nonneg (he0 s) (he0 s)) hw),
      Real.sqrt_mul (mul_nonneg (he0 s) (he0 s)), Real.sqrt_mul_self (he0 s)]
  rw [hsq]
  simp only [he]
  have hww : Real.sqrt w * Real.sqrt w = w := Real.mul_self_sqrt hw
  have hnn : Real.sqrt (c39_n2 (c39_u C s)) * Real.sqrt (c39_n2 (c39_u C s)) =
      c39_n2 (c39_u C s) := Real.mul_self_sqrt hn.le
  field_simp
  simp only [Real.sq_sqrt hw, Real.sq_sqrt hn.le]
  ring

end C39fid3

section C39GS

open scoped ComplexOrder

lemma c39_quad {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] (M : Matrix ρ κ ℂ) (c : ℝ)
    (hc : 0 < c) (hR : (M * Mᴴ) * (M * Mᴴ) = (c : ℂ) • (M * Mᴴ)) (x : ρ → ℂ) :
    ∑ j, ‖∑ i, star (x i) * M i j‖ ^ 2 ≤ c * ∑ i, ‖x i‖ ^ 2 := by
  set R := M * Mᴴ with hRdef
  set A : Matrix ρ ρ ℂ := (c : ℂ) • 1 - R with hA
  have hRh : Rᴴ = R := by rw [hRdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hAh : Aᴴ = A := by
    rw [hA, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hRh]
    simp [Complex.conj_ofReal]
  have hAA : Aᴴ * A = (c : ℂ) • A := by
    rw [hAh, hA]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul, hR]
    rw [smul_sub]
    abel_nf
  have hpsd : A.PosSemidef := by
    have h1 := (Matrix.posSemidef_conjTranspose_mul_self A).smul
      (show (0 : ℂ) ≤ ((c⁻¹ : ℝ) : ℂ) from Complex.zero_le_real.mpr (inv_nonneg.mpr hc.le))
    rw [hAA, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one,
      one_smul] at h1
    exact h1
  have hq := hpsd.dotProduct_mulVec_nonneg x
  -- star x ⬝ᵥ (A *ᵥ x) = c ‖x‖² - ∑_j ‖w_j‖²
  have hexp : star x ⬝ᵥ (A *ᵥ x) =
      ((c * ∑ i, ‖x i‖ ^ 2 - ∑ j, ‖∑ i, star (x i) * M i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [hA, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, c39_dot_self]
    have : star x ⬝ᵥ (R *ᵥ x) = ((∑ j, ‖∑ i, star (x i) * M i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [hRdef, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have hw : Mᴴ *ᵥ x = star (star x ᵥ* M) := by
        rw [Matrix.star_vecMul, star_star]
      rw [hw, dotProduct_comm, c39_dot_self]
      rfl
    rw [this, smul_eq_mul, c39_n2]
    push_cast
    ring
  rw [hexp] at hq
  have := Complex.zero_le_real.mp hq
  linarith

end C39GS

section C39GS2

open scoped InnerProductSpace

lemma c39_cs {ι : Type} [Fintype ι] (a b : ι → ℂ) :
    ‖∑ i, a i * b i‖ ^ 2 ≤ (∑ i, ‖a i‖ ^ 2) * (∑ i, ‖b i‖ ^ 2) := by
  have h1 : ‖∑ i, a i * b i‖ ≤ ∑ i, ‖a i‖ * ‖b i‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun i _ => norm_mul _ _)))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun i => ‖b i‖)
  calc ‖∑ i, a i * b i‖ ^ 2 ≤ (∑ i, ‖a i‖ * ‖b i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

lemma c39_GS {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (M : Matrix ρ κ ℂ) (c : ℝ)
    (hc : 0 < c) (hR : (M * Mᴴ) * (M * Mᴴ) = (c : ℂ) • (M * Mᴴ)) (r : ℕ)
    (α : Fin r → ρ → ℂ) (γ : Fin r → κ → ℂ) :
    ‖∑ i, ∑ j, star (M i j) * (∑ k, α k i * γ k j)‖ ^ 2 ≤
      c * r * ∑ i, ∑ j, ‖∑ k, α k i * γ k j‖ ^ 2 := by
  classical
  let a : Fin r → EuclideanSpace ℂ ρ := fun k => WithLp.toLp 2 (α k)
  let K : Submodule ℂ (EuclideanSpace ℂ ρ) := Submodule.span ℂ (Set.range a)
  let B := stdOrthonormalBasis ℂ K
  have hd : Module.finrank ℂ K ≤ r := by
    have := finrank_range_le_card (R := ℂ) a
    simpa [Set.finrank] using this
  have hmem : ∀ j, WithLp.toLp 2 (fun i => ∑ k, α k i * γ k j) ∈ K := by
    intro j
    have : WithLp.toLp 2 (fun i => ∑ k, α k i * γ k j) = ∑ k, γ k j • a k := by
      ext i
      simp [a, Finset.sum_apply, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  let v : κ → K := fun j => ⟨WithLp.toLp 2 (fun i => ∑ k, α k i * γ k j), hmem j⟩
  let m : κ → EuclideanSpace ℂ ρ := fun j => WithLp.toLp 2 (fun i => M i j)
  have hinner : ∀ j, ⟪m j, (v j : EuclideanSpace ℂ ρ)⟫_ℂ =
      ∑ i, star (M i j) * (∑ k, α k i * γ k j) := by
    intro j
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, m, v]
    apply Finset.sum_congr rfl
    intro i _
    simp [mul_comm]
  have hexp : ∀ j, ⟪m j, (v j : EuclideanSpace ℂ ρ)⟫_ℂ =
      ∑ l, ⟪m j, (B l : EuclideanSpace ℂ ρ)⟫_ℂ * ⟪B l, v j⟫_ℂ := by
    intro j
    conv_lhs => rw [← B.sum_repr' (v j)]
    rw [Submodule.coe_sum, inner_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [Submodule.coe_smul, inner_smul_right, mul_comm]
  have hT : ∑ i, ∑ j, star (M i j) * (∑ k, α k i * γ k j) =
      ∑ p : κ × Fin (Module.finrank ℂ K),
        ⟪m p.1, (B p.2 : EuclideanSpace ℂ ρ)⟫_ℂ * ⟪B p.2, v p.1⟫_ℂ := by
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hinner j, hexp j]
  rw [hT]
  refine (c39_cs _ _).trans ?_
  have hA : ∑ p : κ × Fin (Module.finrank ℂ K), ‖⟪m p.1, (B p.2 : EuclideanSpace ℂ ρ)⟫_ℂ‖ ^ 2 ≤
      c * r := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hl : ∀ l, ∑ j, ‖⟪m j, (B l : EuclideanSpace ℂ ρ)⟫_ℂ‖ ^ 2 ≤ c := by
      intro l
      have hq := c39_quad M c hc hR (WithLp.ofLp (B l : EuclideanSpace ℂ ρ))
      have hn : ∑ i, ‖WithLp.ofLp (B l : EuclideanSpace ℂ ρ) i‖ ^ 2 = 1 := by
        have h1 : ‖(B l : EuclideanSpace ℂ ρ)‖ = 1 := B.orthonormal.1 l
        have h2 := EuclideanSpace.norm_sq_eq (B l : EuclideanSpace ℂ ρ)
        rw [h1] at h2
        rw [← h2]; simp
      rw [hn, mul_one] at hq
      refine le_trans (le_of_eq ?_) hq
      apply Finset.sum_congr rfl
      intro j _
      rw [← inner_conj_symm, Complex.norm_conj, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, m, Pi.star_apply]
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      ring
    calc ∑ l, ∑ j, ‖⟪m j, (B l : EuclideanSpace ℂ ρ)⟫_ℂ‖ ^ 2
        ≤ ∑ _l : Fin (Module.finrank ℂ K), c := Finset.sum_le_sum (fun l _ => hl l)
      _ = c * Module.finrank ℂ K := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ c * r := by
          apply mul_le_mul_of_nonneg_left _ hc.le
          exact_mod_cast hd
  have hB : ∑ p : κ × Fin (Module.finrank ℂ K), ‖⟪B p.2, v p.1⟫_ℂ‖ ^ 2 =
      ∑ i, ∑ j, ‖∑ k, α k i * γ k j‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j => ‖∑ k, α k i * γ k j‖ ^ 2)]
    apply Finset.sum_congr rfl
    intro j _
    have h1 : ∑ l, ‖⟪B l, v j⟫_ℂ‖ ^ 2 = ‖v j‖ ^ 2 := B.sum_sq_norm_inner_right (v j)
    rw [h1]
    show ‖(v j : EuclideanSpace ℂ ρ)‖ ^ 2 = _
    rw [EuclideanSpace.norm_sq_eq]
  rw [hB]
  exact mul_le_mul_of_nonneg_right hA (Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

end C39GS2

section C39Schmidt

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  {G : SimpleGraph V} {pos : D ↪ V}

lemma c39_sum_cut (U : Finset D) {M : Type} [AddCommMonoid M]
    (f : ((D → Fin 2) × (D → Fin 2)) → M) :
    ∑ p, f p = ∑ i : (↥U → Fin 2) × (↥U → Fin 2), ∑ j : ({x : D // x ∉ U} → Fin 2) ×
      ({x : D // x ∉ U} → Fin 2), f (glueCfg U i.1 j.1, glueCfg U i.2 j.2) := by
  rw [Fintype.sum_prod_type]
  simp only [t35_sum_split U]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]

lemma c39_ip_cut (U : Finset D) (A B : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    c39_ip A B = ∑ i, ∑ j, star (cutMatrix U (vecOp A) i j) * cutMatrix U (vecOp B) i j := by
  unfold c39_ip
  rw [c39_sum_cut U]
  rfl

lemma c39_n2_cut (U : Finset D) (B : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    c39_n2 (vecOp B) = ∑ i, ∑ j, ‖cutMatrix U (vecOp B) i j‖ ^ 2 := by
  unfold c39_n2
  rw [c39_sum_cut U]
  rfl

lemma c39_ip_cs (A B : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    ‖c39_ip A B‖ ^ 2 ≤ c39_n2 (vecOp A) * c39_n2 (vecOp B) := by
  unfold c39_ip c39_n2
  refine (c39_cs _ _).trans (le_of_eq ?_)
  simp [norm_star]

lemma c39_n2_proj (C : PauliList D) (hC : C.Commuting) (s : Fin C.r → ZMod 2) :
    c39_n2 (vecOp (C.proj s)) = (C.proj s).trace.re := by
  have hH := t35_proj_herm C hC s
  have hI := r36_proj_idem C hC s
  have : ((c39_n2 (vecOp (C.proj s)) : ℝ) : ℂ) = (C.proj s).trace := by
    unfold c39_n2
    push_cast
    rw [Fintype.sum_prod_type]
    conv_rhs => rw [← hI]
    unfold Matrix.trace
    apply Finset.sum_congr rfl
    intro x _
    rw [Matrix.diag_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro y _
    have hxy : C.proj s y x = star (C.proj s x y) := by
      conv_lhs => rw [← hH]
      rfl
    rw [hxy, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp [vecOp]
  rw [← this, Complex.ofReal_re]

end C39Schmidt

section C39Schmidt2

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  {G : SimpleGraph V} {pos : D ↪ V}

lemma c39_cutK_decomp {R : Type} (c : HwCircuit G pos R) (L : Finset V) (β : c.FTraj) :
    ∃ (α : Fin (4 ^ c.cross L β) → (↥(dataIn pos L) → Fin 2) × (↥(dataIn pos L) → Fin 2) → ℂ)
      (γ : Fin (4 ^ c.cross L β) → ({q : D // q ∉ dataIn pos L} → Fin 2) ×
        ({q : D // q ∉ dataIn pos L} → Fin 2) → ℂ),
      ∀ i j, cutMatrix (dataIn pos L) (vecOp (c.K β)) i j = ∑ k, α k i * γ k j := by
  obtain ⟨P, Q, hPQ⟩ := t35_SR_tree G L c.tree β.2.1
  have hK : c.K β = t35_Phi pos β.2.2 (fun a => ∏ w, c.ancVec w (β.1 w) (a w))
      (c.tree.op β.2.1) := rfl
  refine ⟨fun k p => ∑ a1 : {w : Anc pos // w.1 ∈ L} → Fin 2,
      P k (t35_cfgL pos L p.1 (fun w => β.2.2 w.1)) (t35_cfgL pos L p.2 a1) *
        ∏ w, c.ancVec w.1 (β.1 w.1) (a1 w),
    fun k p => ∑ a2 : {w : Anc pos // w.1 ∉ L} → Fin 2,
      Q k (t35_cfgLc pos L p.1 (fun w => β.2.2 w.1)) (t35_cfgLc pos L p.2 a2) *
        ∏ w, c.ancVec w.1 (β.1 w.1) (a2 w), ?_⟩
  intro i j
  rw [hK, hPQ, t35_Phi_sum, t35_cut_sum, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [t35_cut_Phi_tens pos L β.2.2 (fun w t => c.ancVec w (β.1 w) t)]
  rfl

lemma c39_schmidt (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (L : Finset V) (s : Fin C.r → ZMod 2)
    (β : c.FTraj) :
    ‖c39_ip (C.proj s) (c.K β)‖ ^ 2 ≤ c39_n2 (vecOp (C.proj s)) * c39_n2 (vecOp (c.K β)) *
      ((4 : ℝ) ^ c.cross L β / 2 ^ chi C.space (dataIn pos L : Set D)) := by
  set U := dataIn pos L
  obtain ⟨α, γ, hαγ⟩ := c39_cutK_decomp c L β
  have h34 := lemma_3_4 C hC hI s U
  simp only [] at h34
  obtain ⟨hRR, -, -⟩ := h34
  set t : ℝ := (C.proj s).trace.re with ht
  have htn : t = c39_n2 (vecOp (C.proj s)) := (c39_n2_proj C hC s).symm
  have htpos : 0 < t := by
    rw [htn, ← c39_n2_u]
    exact c39_n2_pos C hC hI s
  set σ : ℂ := ((Real.sqrt t : ℝ) : ℂ)⁻¹ with hσ
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr htpos
  set M := cutMatrix U (fun p => σ * vecOp (C.proj s) p) with hM
  have hRR' : (M * Mᴴ) * (M * Mᴴ) =
      ((((2 : ℝ) ^ chi C.space (U : Set D))⁻¹ : ℝ) : ℂ) • (M * Mᴴ) := by
    rw [hRR]; push_cast; rfl
  have hGS := c39_GS M (((2 : ℝ) ^ chi C.space (U : Set D))⁻¹) (by positivity) hRR'
    (4 ^ c.cross L β) α γ
  have hip : c39_ip (C.proj s) (c.K β) =
      ((Real.sqrt t : ℝ) : ℂ) * ∑ i, ∑ j, star (M i j) * (∑ k, α k i * γ k j) := by
    rw [c39_ip_cut U, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [← hαγ i j]
    simp only [hM, cutMatrix, star_mul', hσ, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    field_simp
    rfl
  rw [hip, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq,
    Real.sq_sqrt htpos.le, ← htn]
  have hn2 : c39_n2 (vecOp (c.K β)) = ∑ i, ∑ j, ‖∑ k, α k i * γ k j‖ ^ 2 := by
    rw [c39_n2_cut U]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [hαγ i j]
  rw [hn2]
  have h4 : ((4 ^ c.cross L β : ℕ) : ℝ) = (4 : ℝ) ^ c.cross L β := by push_cast; rfl
  rw [h4] at hGS
  calc t * ‖∑ i, ∑ j, star (M i j) * ∑ k, α k i * γ k j‖ ^ 2
      ≤ t * ((2 ^ chi C.space (U : Set D))⁻¹ * (4 : ℝ) ^ c.cross L β *
          ∑ i, ∑ j, ‖∑ k, α k i * γ k j‖ ^ 2) := mul_le_mul_of_nonneg_left hGS htpos.le
    _ = _ := by ring

end C39Schmidt2

section C39TP

variable {W : Type} [Fintype W] [DecidableEq W]

lemma c39_embed_tens (S : Finset W) (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) :
    embedOp S M = t35_tens S M 1 := by
  ext x y
  simp only [embedOp, t35_tens, Matrix.one_apply]
  by_cases h : ∀ w, w ∉ S → x w = y w
  · rw [if_pos h]
    have : t35_rV S x = t35_rV S y := by
      funext w
      exact h w.1 w.2
    rw [if_pos this, mul_one]
  · rw [if_neg h]
    push Not at h
    obtain ⟨w, hwS, hne⟩ := h
    have : t35_rV S x ≠ t35_rV S y := fun h' => hne (congrFun h' ⟨w, hwS⟩)
    rw [if_neg this, mul_zero]

lemma c39_tens_conj (S : Finset W) (A : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ)
    (B : Matrix ({w : W // w ∉ S} → Fin 2) ({w : W // w ∉ S} → Fin 2) ℂ) :
    (t35_tens S A B)ᴴ = t35_tens S Aᴴ Bᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, t35_tens, star_mul']

lemma c39_tens_sum (S : Finset W) {ι : Type} (s : Finset ι)
    (A : ι → Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ)
    (B : Matrix ({w : W // w ∉ S} → Fin 2) ({w : W // w ∉ S} → Fin 2) ℂ) :
    t35_tens S (∑ i ∈ s, A i) B = ∑ i ∈ s, t35_tens S (A i) B := by
  ext x y
  simp only [t35_tens, Matrix.sum_apply, Finset.sum_mul]

lemma c39_embed_tp (p : QOp W) :
    ∑ o, ∑ a, (embedOp p.sites (p.kraus o a))ᴴ * embedOp p.sites (p.kraus o a) = 1 := by
  simp only [c39_embed_tens, c39_tens_conj, t35_tens_mul, Matrix.conjTranspose_one,
    Matrix.one_mul]
  rw [show (∑ o, ∑ a, t35_tens p.sites ((p.kraus o a)ᴴ * p.kraus o a) 1) =
      t35_tens p.sites (∑ o, ∑ a, (p.kraus o a)ᴴ * p.kraus o a) 1 by
    rw [c39_tens_sum]; apply Finset.sum_congr rfl; intro o _; rw [c39_tens_sum]]
  rw [p.tp, ← t35_one_eq]

lemma c39_sum4 {α β γ δ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ d, ∑ a, ∑ c, f a b c d := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  have : ∀ a, ∑ c, ∑ d, f a b c d = ∑ d, ∑ c, f a b c d := fun a => Finset.sum_comm
  simp only [this]
  exact Finset.sum_comm

lemma c39_list_tp {n : Type} [Fintype n] [DecidableEq n] :
    ∀ (m : ℕ) (nO nK : Fin m → ℕ) (F : (i : Fin m) → Fin (nO i) → Fin (nK i) → Matrix n n ℂ),
      (∀ i, ∑ o, ∑ a, (F i o a)ᴴ * F i o a = 1) →
      ∑ o : (i : Fin m) → Fin (nO i), ∑ a : (i : Fin m) → Fin (nK i),
        ((List.ofFn fun i => F i (o i) (a i)).prod)ᴴ * (List.ofFn fun i => F i (o i) (a i)).prod = 1
  | 0, nO, nK, F, _ => by simp
  | m + 1, nO, nK, F, hF => by
    rw [← (Fin.consEquiv (fun i => Fin (nO i))).sum_comp, Fintype.sum_prod_type]
    simp only [← (Fin.consEquiv (fun i => Fin (nK i))).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ,
      Matrix.conjTranspose_mul]
    have ih := c39_list_tp m (fun i => nO i.succ) (fun i => nK i.succ) (fun i => F i.succ)
      (fun i => hF i.succ)
    rw [c39_sum4]
    calc ∑ o' : (i : Fin m) → Fin (nO i.succ), ∑ a' : (i : Fin m) → Fin (nK i.succ),
          ∑ o0 : Fin (nO 0), ∑ a0 : Fin (nK 0),
            (List.ofFn fun i => F i.succ (o' i) (a' i)).prodᴴ * (F 0 o0 a0)ᴴ *
              (F 0 o0 a0 * (List.ofFn fun i => F i.succ (o' i) (a' i)).prod)
        = ∑ o' : (i : Fin m) → Fin (nO i.succ), ∑ a' : (i : Fin m) → Fin (nK i.succ),
            (List.ofFn fun i => F i.succ (o' i) (a' i)).prodᴴ *
              (List.ofFn fun i => F i.succ (o' i) (a' i)).prod := by
          apply Finset.sum_congr rfl; intro o' _
          apply Finset.sum_congr rfl; intro a' _
          have h0 := hF 0
          calc ∑ o0, ∑ a0, (List.ofFn fun i => F i.succ (o' i) (a' i)).prodᴴ * (F 0 o0 a0)ᴴ *
                (F 0 o0 a0 * (List.ofFn fun i => F i.succ (o' i) (a' i)).prod)
              = (List.ofFn fun i => F i.succ (o' i) (a' i)).prodᴴ *
                  (∑ o0, ∑ a0, (F 0 o0 a0)ᴴ * F 0 o0 a0) *
                  (List.ofFn fun i => F i.succ (o' i) (a' i)).prod := by
                simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
            _ = _ := by rw [h0, Matrix.mul_one]
      _ = 1 := ih

end C39TP

section C39TP2

lemma c39_tree_tp {X : Type} [Fintype X] [DecidableEq X] {ok : QOp X → Prop} {R : Type} :
    ∀ t : GTree X ok R, ∑ β : t.Traj, (t.op β)ᴴ * t.op β = 1
  | GTree.stop _ => by
    show ∑ β : Unit, (1 : Matrix (X → Fin 2) (X → Fin 2) ℂ)ᴴ * 1 = 1
    simp
  | GTree.step Lr next => by
    have hL : ∑ o : Lr.Out, ∑ a : Lr.KIdx, (Lr.op o a)ᴴ * Lr.op o a = 1 :=
      c39_list_tp Lr.m (fun i => (Lr.prim i).nOut) (fun i => (Lr.prim i).nKr)
        (fun i o a => embedOp (Lr.prim i).sites ((Lr.prim i).kraus o a))
        (fun i => c39_embed_tp (Lr.prim i))
    have ih := fun o => c39_tree_tp (next o)
    show ∑ x : (Σ o : Lr.Out, Lr.KIdx × (next o).Traj),
      (GTree.op (GTree.step Lr next) x)ᴴ * GTree.op (GTree.step Lr next) x = 1
    rw [Fintype.sum_sigma]
    rw [← hL]
    apply Finset.sum_congr rfl
    intro o _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    simp only [GTree.op, Matrix.conjTranspose_mul]
    calc ∑ β : (next o).Traj, (Lr.op o a)ᴴ * ((next o).op β)ᴴ * ((next o).op β * Lr.op o a)
        = (Lr.op o a)ᴴ * (∑ β : (next o).Traj, ((next o).op β)ᴴ * (next o).op β) *
            Lr.op o a := by
          simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
      _ = _ := by rw [ih o, Matrix.mul_one]
  | GTree.coin n p hp next => by
    have ih := fun i => c39_tree_tp (next i)
    show ∑ x : (Σ i : Fin n, (next i).Traj),
      (GTree.op (GTree.coin n p hp next) x)ᴴ * GTree.op (GTree.coin n p hp next) x = 1
    rw [Fintype.sum_sigma]
    have : ∀ i, ∑ β : (next i).Traj,
        (GTree.op (GTree.coin n p hp next) ⟨i, β⟩)ᴴ * GTree.op (GTree.coin n p hp next) ⟨i, β⟩ =
        ((p i : ℝ) : ℂ) • 1 := by
      intro i
      simp only [GTree.op, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [← Finset.smul_sum, ih i]
      congr 1
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hp.1 i)]
    simp only [this]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hp.2]
    simp

end C39TP2

section C39KK

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  {G : SimpleGraph V} {pos : D ↪ V}

noncomputable def c39_fullEquiv (pos : D ↪ V) : (D → Fin 2) × (Anc pos → Fin 2) ≃ (V → Fin 2) where
  toFun p := fullCfg pos p.1 p.2
  invFun v := (fun q => v (pos q), fun w => v w.1)
  left_inv p := by
    obtain ⟨x, a⟩ := p
    refine Prod.ext ?_ ?_
    · funext q
      simp only [fullCfg]
      have h : ∃ q', pos q' = pos q := ⟨q, rfl⟩
      rw [dif_pos h]
      exact congrArg x (pos.injective h.choose_spec)
    · funext w
      simp only [fullCfg]
      have h : ¬ ∃ q, pos q = w.1 := fun ⟨q, hq⟩ => w.2 q hq
      rw [dif_neg h]
  right_inv v := by
    funext w
    simp only [fullCfg]
    by_cases h : ∃ q, pos q = w
    · rw [dif_pos h]
      exact congrArg v h.choose_spec
    · rw [dif_neg h]

lemma c39_full_inj (y y' : D → Fin 2) (a a' : Anc pos → Fin 2) :
    fullCfg pos y a = fullCfg pos y' a' ↔ (y, a) = (y', a') := by
  constructor
  · intro h
    exact (c39_fullEquiv pos).injective h
  · intro h
    rw [Prod.mk.injEq] at h
    rw [h.1, h.2]

/-- the projection onto the ancilla bra `b` -/
noncomputable def c39_P (pos : D ↪ V) (b : Anc pos → Fin 2) :
    Matrix (D → Fin 2) (V → Fin 2) ℂ := fun x v => if v = fullCfg pos x b then 1 else 0

/-- the ancilla preparation -/
noncomputable def c39_J {R : Type} (c : HwCircuit G pos R) (k : (w : Anc pos) → Fin (c.ancK w)) :
    Matrix (V → Fin 2) (D → Fin 2) ℂ :=
  fun v y => ∑ a : Anc pos → Fin 2, if v = fullCfg pos y a then ∏ w, c.ancVec w (k w) (a w) else 0

lemma c39_K_eq {R : Type} (c : HwCircuit G pos R) (β : c.FTraj) :
    c.K β = c39_P pos β.2.2 * c.tree.op β.2.1 * c39_J c β.1 := by
  ext x y
  simp only [HwCircuit.K, Matrix.mul_apply, c39_P, c39_J, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_ite_eq']
  simp

lemma c39_PP (pos : D ↪ V) :
    ∑ b : Anc pos → Fin 2, (c39_P pos b)ᴴ * c39_P pos b = 1 := by
  ext v v'
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, c39_P]
  rw [Finset.sum_comm]
  have : ∀ x b, star (if v = fullCfg pos x b then (1 : ℂ) else 0) *
      (if v' = fullCfg pos x b then 1 else 0) =
      if (x, b) = (c39_fullEquiv pos).symm v ∧ v' = v then 1 else 0 := by
    intro x b
    have e1 : v = fullCfg pos x b ↔ (x, b) = (c39_fullEquiv pos).symm v := by
      constructor
      · intro h; rw [h]; exact ((c39_fullEquiv pos).symm_apply_apply (x, b)).symm
      · intro h; rw [← (c39_fullEquiv pos).apply_symm_apply v, ← h]; rfl
    by_cases h1 : v = fullCfg pos x b
    · rw [if_pos h1]
      by_cases h2 : v' = v
      · rw [if_pos (h2.trans h1), if_pos ⟨e1.mp h1, h2⟩]; simp
      · rw [if_neg (fun h => h2 (h.trans h1.symm)), if_neg (fun h => h2 h.2)]; simp
    · rw [if_neg h1, if_neg (show ¬ ((x, b) = (c39_fullEquiv pos).symm v ∧ v' = v) from
        fun h => h1 (e1.mpr h.1))]
      simp
  simp only [this]
  rw [← Fintype.sum_prod_type' (f := fun x b => if (x, b) = (c39_fullEquiv pos).symm v ∧ v' = v
    then (1 : ℂ) else 0)]
  rw [Finset.sum_eq_single ((c39_fullEquiv pos).symm v)]
  · rw [Matrix.one_apply]
    by_cases h : v = v'
    · rw [if_pos ⟨rfl, h.symm⟩, if_pos h]
    · rw [if_neg (fun h' => h h'.2.symm), if_neg h]
  · intro p _ hp
    rw [if_neg (fun h => hp h.1)]
  · intro h; exact absurd (Finset.mem_univ _) h

end C39KK

section C39KK2

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  {G : SimpleGraph V} {pos : D ↪ V}

lemma c39_phi_sum {R : Type} (c : HwCircuit G pos R) :
    ∑ k : (w : Anc pos) → Fin (c.ancK w), ∑ a : Anc pos → Fin 2,
      ‖∏ w, c.ancVec w (k w) (a w)‖ ^ 2 = 1 := by
  classical
  simp only [norm_prod, ← Finset.prod_pow]
  have h1 : ∀ k : (w : Anc pos) → Fin (c.ancK w),
      ∑ a : Anc pos → Fin 2, ∏ w, ‖c.ancVec w (k w) (a w)‖ ^ 2 =
        ∏ w, ∑ t : Fin 2, ‖c.ancVec w (k w) t‖ ^ 2 := by
    intro k
    rw [Fintype.prod_sum (fun w t => ‖c.ancVec w (k w) t‖ ^ 2)]
  simp only [h1]
  rw [← Fintype.prod_sum (fun w i => ∑ t : Fin 2, ‖c.ancVec w i t‖ ^ 2)]
  simp only [c.anc_norm, Finset.prod_const_one]

lemma c39_J_apply {R : Type} (c : HwCircuit G pos R) (k : (w : Anc pos) → Fin (c.ancK w))
    (v : V → Fin 2) (y : D → Fin 2) :
    c39_J c k v y = if ((c39_fullEquiv pos).symm v).1 = y then
      ∏ w, c.ancVec w (k w) (((c39_fullEquiv pos).symm v).2 w) else 0 := by
  unfold c39_J
  have e1 : ∀ a, (v = fullCfg pos y a) ↔ (y, a) = (c39_fullEquiv pos).symm v := by
    intro a
    constructor
    · intro h; rw [h]; exact ((c39_fullEquiv pos).symm_apply_apply (y, a)).symm
    · intro h; rw [← (c39_fullEquiv pos).apply_symm_apply v, ← h]; rfl
  simp only [e1]
  by_cases hy : ((c39_fullEquiv pos).symm v).1 = y
  · rw [if_pos hy, Finset.sum_eq_single ((c39_fullEquiv pos).symm v).2]
    · rw [if_pos]
      exact Prod.ext hy.symm rfl
    · intro a _ ha
      rw [if_neg]
      intro h
      exact ha (by rw [← h])
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hy]
    apply Finset.sum_eq_zero
    intro a _
    rw [if_neg]
    intro h
    exact hy (by rw [← h])

lemma c39_JJ {R : Type} (c : HwCircuit G pos R) :
    ∑ k : (w : Anc pos) → Fin (c.ancK w), (c39_J c k)ᴴ * c39_J c k = 1 := by
  ext y y'
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, c39_J_apply]
  have hre : ∀ k : (w : Anc pos) → Fin (c.ancK w), ∑ v : V → Fin 2,
      star (if ((c39_fullEquiv pos).symm v).1 = y then
        ∏ w, c.ancVec w (k w) (((c39_fullEquiv pos).symm v).2 w) else 0) *
      (if ((c39_fullEquiv pos).symm v).1 = y' then
        ∏ w, c.ancVec w (k w) (((c39_fullEquiv pos).symm v).2 w) else 0) =
      ∑ p : (D → Fin 2) × (Anc pos → Fin 2),
        star (if p.1 = y then ∏ w, c.ancVec w (k w) (p.2 w) else 0) *
        (if p.1 = y' then ∏ w, c.ancVec w (k w) (p.2 w) else 0) := by
    intro k
    exact Equiv.sum_comp (c39_fullEquiv pos).symm
      (fun p => star (if p.1 = y then ∏ w, c.ancVec w (k w) (p.2 w) else 0) *
        (if p.1 = y' then ∏ w, c.ancVec w (k w) (p.2 w) else 0))
  simp only [hre, Fintype.sum_prod_type]
  rw [Matrix.one_apply]
  by_cases h : y = y'
  · subst h
    rw [if_pos rfl]
    have : ∀ k : (w : Anc pos) → Fin (c.ancK w), ∑ x : D → Fin 2, ∑ a : Anc pos → Fin 2,
        star (if x = y then ∏ w, c.ancVec w (k w) (a w) else 0) *
          (if x = y then ∏ w, c.ancVec w (k w) (a w) else 0) =
        ∑ a : Anc pos → Fin 2, ((‖∏ w, c.ancVec w (k w) (a w)‖ ^ 2 : ℝ) : ℂ) := by
      intro k
      rw [Finset.sum_eq_single y]
      · apply Finset.sum_congr rfl
        intro a _
        rw [if_pos rfl, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · intro x _ hx
        apply Finset.sum_eq_zero
        intro a _
        rw [if_neg hx]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [this]
    rw [← Complex.ofReal_one, ← c39_phi_sum c]
    push_cast
    rfl
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro a _
    by_cases hx : x = y
    · rw [if_neg (show ¬ x = y' from fun h' => h (hx.symm.trans h'))]; simp
    · rw [if_neg hx]; simp

lemma c39_KK {R : Type} (c : HwCircuit G pos R) : ∑ β : c.FTraj, (c.K β)ᴴ * c.K β = 1 := by
  have hT := c39_tree_tp c.tree
  have hP := c39_PP pos
  have hJ := c39_JJ c
  have hβ : ∀ β : c.FTraj, (c.K β)ᴴ * c.K β = (c39_J c β.1)ᴴ * ((c.tree.op β.2.1)ᴴ *
      ((c39_P pos β.2.2)ᴴ * c39_P pos β.2.2) * c.tree.op β.2.1) * c39_J c β.1 := by
    intro β
    rw [c39_K_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [Finset.sum_congr rfl (fun β _ => hβ β)]
  rw [Fintype.sum_prod_type]
  rw [← hJ]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.sum_prod_type]
  have hin : ∀ t : c.tree.Traj, ∑ b : Anc pos → Fin 2, (c39_J c k)ᴴ * ((c.tree.op t)ᴴ *
      ((c39_P pos b)ᴴ * c39_P pos b) * c.tree.op t) * c39_J c k =
      (c39_J c k)ᴴ * ((c.tree.op t)ᴴ * c.tree.op t) * c39_J c k := by
    intro t
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hP,
      Matrix.mul_one]
  simp only [hin]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hT, Matrix.mul_one]

lemma c39_q_sum {R : Type} (c : HwCircuit G pos R) : ∑ β : c.FTraj, trajProb c β = 1 := by
  have h := c39_KK c
  have htr := congrArg Matrix.trace h
  rw [Matrix.trace_sum, Matrix.trace_one] at htr
  have hβ : ∀ β : c.FTraj, ((c.K β)ᴴ * c.K β).trace =
      ((∑ p, ‖vecOp (c.K β) p‖ ^ 2 : ℝ) : ℂ) := by
    intro β
    unfold Matrix.trace
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    push_cast
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    apply Finset.sum_congr rfl; intro x _
    rw [Complex.star_def, Complex.conj_mul', vecOp]
  simp only [hβ] at htr
  unfold trajProb
  rw [← Finset.sum_div, div_eq_one_iff_eq (by positivity)]
  have := congrArg Complex.re htr
  rw [← Complex.ofReal_sum, Complex.ofReal_re] at this
  rw [this, Complex.natCast_re, Fintype.card_fun, Fintype.card_fin]
  push_cast
  ring

end C39KK2

section C39assemble

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  {G : SimpleGraph V} {pos : D ↪ V}

lemma c39_n2_sum (C : PauliList D) (hC : C.Commuting) :
    ∑ s, c39_n2 (vecOp (C.proj s)) = (2 : ℝ) ^ Fintype.card D := by
  simp only [c39_n2_proj C hC]
  rw [← Complex.re_sum, ← Matrix.trace_sum, r36_proj_sum C, Matrix.trace_one, Complex.natCast_re,
    Fintype.card_fun, Fintype.card_fin]
  push_cast; ring

lemma c39_n2_K {R : Type} (c : HwCircuit G pos R) (β : c.FTraj) :
    c39_n2 (vecOp (c.K β)) = (2 : ℝ) ^ Fintype.card D * trajProb c β := by
  unfold trajProb c39_n2
  field_simp

lemma c39_F_le (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (m : c.FTraj → ℝ) (hm0 : ∀ β, 0 ≤ m β)
    (hm : ∀ β, ‖c39_ip (C.proj (c.report β)) (c.K β)‖ ^ 2 ≤
      c39_n2 (vecOp (C.proj (c.report β))) * c39_n2 (vecOp (c.K β)) * m β) :
    fidelity (approxOut C c) (idealOut C) ≤ ∑ β, trajProb c β * m β := by
  rw [c39_fid C hC hI c]
  set N : ℝ := (2 : ℝ) ^ Fintype.card D with hN
  have hNpos : 0 < N := by positivity
  set π : (Fin C.r → ZMod 2) → ℝ := fun s => c39_n2 (vecOp (C.proj s)) with hπ
  set Q : (Fin C.r → ZMod 2) → ℝ := fun s =>
    ∑ β ∈ Finset.univ.filter (fun β => c.report β = s), trajProb c β * m β with hQ
  have hq0 : ∀ β, 0 ≤ trajProb c β := fun β => by
    unfold trajProb; positivity
  have hQ0 : ∀ s, 0 ≤ Q s := fun s =>
    Finset.sum_nonneg (fun β _ => mul_nonneg (hq0 β) (hm0 β))
  have hπ0 : ∀ s, 0 ≤ π s := fun s => c39_n2_nonneg _
  have hb : ∀ s, c39_b C c s ≤ π s * (N * Q s) := by
    intro s
    unfold c39_b
    simp only [c39_uk]
    calc ∑ β, ‖(if c.report β = s then c39_ip (C.proj s) (c.K β) else 0)‖ ^ 2
        = ∑ β ∈ Finset.univ.filter (fun β => c.report β = s), ‖c39_ip (C.proj s) (c.K β)‖ ^ 2 := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro β _
          split_ifs <;> simp
      _ ≤ ∑ β ∈ Finset.univ.filter (fun β => c.report β = s),
            π s * (N * (trajProb c β * m β)) := by
          apply Finset.sum_le_sum
          intro β hβ
          have hr : c.report β = s := (Finset.mem_filter.mp hβ).2
          have := hm β
          rw [hr, c39_n2_K] at this
          calc ‖c39_ip (C.proj s) (c.K β)‖ ^ 2
              ≤ c39_n2 (vecOp (C.proj s)) * (N * trajProb c β) * m β := this
            _ = π s * (N * (trajProb c β * m β)) := by simp only [hπ]; ring
      _ = π s * (N * Q s) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hS : (∑ s, Real.sqrt (c39_b C c s)) ^ 2 ≤ N * (N * ∑ β, trajProb c β * m β) := by
    have h1 : ∑ s, Real.sqrt (c39_b C c s) ≤ ∑ s, Real.sqrt (π s) * Real.sqrt (N * Q s) := by
      apply Finset.sum_le_sum
      intro s _
      rw [← Real.sqrt_mul (hπ0 s)]
      exact Real.sqrt_le_sqrt (hb s)
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s => Real.sqrt (π s))
      (fun s => Real.sqrt (N * Q s))
    simp only [Real.sq_sqrt (hπ0 _), Real.sq_sqrt (mul_nonneg hNpos.le (hQ0 _))] at h2
    have h3 : ∑ s, π s = N := c39_n2_sum C hC
    have h4 : ∑ s, N * Q s = N * ∑ β, trajProb c β * m β := by
      rw [← Finset.mul_sum]
      congr 1
      simp only [hQ]
      exact Finset.sum_fiberwise Finset.univ (fun β => c.report β) (fun β => trajProb c β * m β)
    rw [h3, h4] at h2
    have h0 : 0 ≤ ∑ s, Real.sqrt (c39_b C c s) :=
      Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
    calc (∑ s, Real.sqrt (c39_b C c s)) ^ 2
        ≤ (∑ s, Real.sqrt (π s) * Real.sqrt (N * Q s)) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ ≤ _ := h2
  rw [mul_pow, inv_pow]
  calc (N ^ 2)⁻¹ * (∑ s, Real.sqrt (c39_b C c s)) ^ 2
      ≤ (N ^ 2)⁻¹ * (N * (N * ∑ β, trajProb c β * m β)) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = ∑ β, trajProb c β * m β := by
        field_simp

end C39assemble

/-- Corollary 3.9 (arXiv:2609.39705v2, p. 19, eqs. (3.15)-(3.16)): approximate extraction.  For
any circuit with the resources of Definition 2.2 (exactness not required; its trajectories form
a trace-preserving instrument with the syndrome register as classical output), with
`F = F((E ⊗ id)(Φ), (M_S ⊗ id)(Φ))` the squared fidelity on the reference input, `U = Q ∩ L` and
`b_L = |∂L|`:
`depth(C) ≥ (χ_U(S) − log₂(1/F))/(2 b_L)` when `b_L > 0` and `F > 0`;
`Pr_Φ[g_L(β) ≥ a_F] ≥ F/2` with `a_F = (χ_U(S) − log₂(2/F))/2` when `F > 0`;
and `F ≤ 2^{−χ_U(S)}` when `b_L = 0`. -/
theorem solution {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (G : SimpleGraph V) (pos : D ↪ V) (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (L : Finset V) :
    let χ : ℝ := chi C.space (dataIn pos L : Set D)
    let F : ℝ := fidelity (approxOut C c) (idealOut C)
    let bL : ℝ := (edgeBoundary G L).card
    (0 < bL → 0 < F → (χ - Real.logb 2 (1 / F)) / (2 * bL) ≤ c.depth) ∧
    (0 < F → F / 2 ≤ ∑ β ∈ Finset.univ.filter
        (fun β => (χ - Real.logb 2 (2 / F)) / 2 ≤ (c.cross L β : ℝ)), trajProb c β) ∧
    (bL = 0 → F ≤ (2 : ℝ) ^ (-χ))
:= by
  intro χ F bL
  set n := chi C.space (dataIn pos L : Set D) with hn
  have hq0 : ∀ β, 0 ≤ trajProb c β := fun β => by unfold trajProb; positivity
  have hqs : ∑ β, trajProb c β = 1 := c39_q_sum c
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have hsch : ∀ β, ‖c39_ip (C.proj (c.report β)) (c.K β)‖ ^ 2 ≤
      c39_n2 (vecOp (C.proj (c.report β))) * c39_n2 (vecOp (c.K β)) *
        ((4 : ℝ) ^ c.cross L β / 2 ^ n) := fun β => c39_schmidt C hC hI c L (c.report β) β
  have hcs : ∀ β, ‖c39_ip (C.proj (c.report β)) (c.K β)‖ ^ 2 ≤
      c39_n2 (vecOp (C.proj (c.report β))) * c39_n2 (vecOp (c.K β)) * 1 := fun β => by
    rw [mul_one]; exact c39_ip_cs _ _
  have hF1 := c39_F_le C hC hI c (fun β => (4 : ℝ) ^ c.cross L β / 2 ^ n)
    (fun β => by positivity) hsch
  have hqK : ∀ β, c.K β = 0 → trajProb c β = 0 := by
    intro β h
    unfold trajProb
    rw [h]
    simp [vecOp]
  refine ⟨?_, ?_, ?_⟩
  · intro hb hFpos
    set k := c.depth * (edgeBoundary G L).card with hk
    have hF2 : F ≤ (4 : ℝ) ^ k / 2 ^ n := by
      refine hF1.trans ?_
      calc ∑ β, trajProb c β * ((4 : ℝ) ^ c.cross L β / 2 ^ n)
          ≤ ∑ β, trajProb c β * ((4 : ℝ) ^ k / 2 ^ n) := by
            apply Finset.sum_le_sum
            intro β _
            by_cases hK : c.K β = 0
            · rw [hqK β hK, zero_mul, zero_mul]
            · apply mul_le_mul_of_nonneg_left _ (hq0 β)
              apply div_le_div_of_nonneg_right _ hN.le
              apply pow_le_pow_right₀ (by norm_num)
              exact (t35_cross_le_layers G L c.tree β.2.1).trans
                (Nat.mul_le_mul_right _ (t35_layers_le_depth c β hK))
        _ = (4 : ℝ) ^ k / 2 ^ n := by rw [← Finset.sum_mul, hqs, one_mul]
    have h4k : (4 : ℝ) ^ k = 2 ^ (2 * k) := by
      rw [show (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ 2) ^ k from pow_mul 2 2 k]; norm_num
    have hX : (4 : ℝ) ^ k / 2 ^ n = (2 : ℝ) ^ ((2 * k : ℝ) - n) := by
      rw [Real.rpow_sub (by norm_num), show (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, Real.rpow_natCast, h4k]
    rw [hX] at hF2
    have hlog : Real.logb 2 F ≤ (2 * k : ℝ) - n :=
      (Real.logb_le_iff_le_rpow (by norm_num) hFpos).mpr hF2
    have hbpos : (0 : ℝ) < 2 * bL := by linarith
    rw [div_le_iff₀ hbpos, one_div, Real.logb_inv]
    have : (k : ℝ) = c.depth * bL := by simp only [hk, bL]; push_cast; ring
    simp only [χ]
    rw [← hn]
    nlinarith [this]
  · intro hFpos
    set good := Finset.univ.filter
      (fun β : c.FTraj => (χ - Real.logb 2 (2 / F)) / 2 ≤ (c.cross L β : ℝ)) with hgood
    have hmin : ∀ β, ‖c39_ip (C.proj (c.report β)) (c.K β)‖ ^ 2 ≤
        c39_n2 (vecOp (C.proj (c.report β))) * c39_n2 (vecOp (c.K β)) *
          min 1 ((4 : ℝ) ^ c.cross L β / 2 ^ n) := by
      intro β
      have h0 : 0 ≤ c39_n2 (vecOp (C.proj (c.report β))) * c39_n2 (vecOp (c.K β)) :=
        mul_nonneg (c39_n2_nonneg _) (c39_n2_nonneg _)
      rcases le_total 1 ((4 : ℝ) ^ c.cross L β / 2 ^ n) with h | h
      · rw [min_eq_left h]; exact hcs β
      · rw [min_eq_right h]; exact hsch β
    have hF3 := c39_F_le C hC hI c (fun β => min 1 ((4 : ℝ) ^ c.cross L β / 2 ^ n))
      (fun β => le_min (by norm_num) (by positivity)) hmin
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun β : c.FTraj => (χ - Real.logb 2 (2 / F)) / 2 ≤ (c.cross L β : ℝ))] at hF3
    have hgoodle : ∑ β ∈ good, trajProb c β * min 1 ((4 : ℝ) ^ c.cross L β / 2 ^ n) ≤
        ∑ β ∈ good, trajProb c β := by
      apply Finset.sum_le_sum
      intro β _
      calc trajProb c β * min 1 ((4 : ℝ) ^ c.cross L β / 2 ^ n) ≤ trajProb c β * 1 :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (hq0 β)
        _ = trajProb c β := mul_one _
    have hbadle : ∑ β ∈ Finset.univ.filter
        (fun β : c.FTraj => ¬ (χ - Real.logb 2 (2 / F)) / 2 ≤ (c.cross L β : ℝ)),
        trajProb c β * min 1 ((4 : ℝ) ^ c.cross L β / 2 ^ n) ≤ F / 2 := by
      calc _ ≤ ∑ β ∈ Finset.univ.filter
            (fun β : c.FTraj => ¬ (χ - Real.logb 2 (2 / F)) / 2 ≤ (c.cross L β : ℝ)),
            trajProb c β * (F / 2) := by
            apply Finset.sum_le_sum
            intro β hβ
            have hbad := (Finset.mem_filter.mp hβ).2
            push Not at hbad
            apply mul_le_mul_of_nonneg_left _ (hq0 β)
            refine (min_le_right _ _).trans ?_
            have h1 : Real.logb 2 (2 / F) < n - 2 * (c.cross L β : ℝ) := by
              simp only [χ] at hbad; rw [← hn] at hbad; linarith
            have h2 : 2 / F < (2 : ℝ) ^ ((n : ℝ) - 2 * (c.cross L β : ℝ)) :=
              (Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)).mp h1
            rw [Real.rpow_sub (by norm_num), show (2 * (c.cross L β : ℝ)) =
              ((2 * c.cross L β : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
              Real.rpow_natCast] at h2
            have h4 : (4 : ℝ) ^ c.cross L β = 2 ^ (2 * c.cross L β) := by
              rw [show (2 : ℝ) ^ (2 * c.cross L β) = ((2 : ℝ) ^ 2) ^ c.cross L β from
                pow_mul 2 2 _]; norm_num
            rw [h4, div_le_div_iff₀ hN (by norm_num)]
            have hpos2 : (0 : ℝ) < 2 ^ (2 * c.cross L β) := by positivity
            rw [div_lt_div_iff₀ hFpos hpos2] at h2
            nlinarith
        _ ≤ ∑ β, trajProb c β * (F / 2) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro β _ _
            exact mul_nonneg (hq0 β) (by positivity)
        _ = F / 2 := by rw [← Finset.sum_mul, hqs, one_mul]
    simp only [hgood] at hgoodle
    linarith
  · intro hb0
    have hcard : (edgeBoundary G L).card = 0 := by
      have : ((edgeBoundary G L).card : ℝ) = 0 := hb0
      exact_mod_cast this
    have hc0 : ∀ β : c.FTraj, c.cross L β = 0 := by
      intro β
      have := t35_cross_le_layers G L c.tree β.2.1
      rw [hcard, mul_zero] at this
      exact Nat.le_zero.mp this
    refine hF1.trans (le_of_eq ?_)
    simp only [hc0, pow_zero]
    rw [← Finset.sum_mul, hqs, one_mul, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
