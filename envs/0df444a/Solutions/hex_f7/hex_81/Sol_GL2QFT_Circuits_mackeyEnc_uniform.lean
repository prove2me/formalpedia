-- Prove2me | solution 1 for GL2QFT.Circuits.mackeyEnc_uniform
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T00:16:29.121853+00:00
-- url     : https://prove2.me/submissions/833d5631-95ce-4812-bc0b-8399f9c40a95
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_e1.hex_25.Thm_GL2QFT_Circuits_lemma_6_8_log_g
import Theorems.hex_db.hex_0e.Thm_GL2QFT_Circuits_uniformlyImplementsOn_seq
import Theorems.hex_0b.hex_5c.Thm_GL2QFT_Circuits_uniformlyImplementsOn_frame
import Theorems.hex_4a.hex_58.Thm_GL2QFT_Circuits_uniformlyImplementsOn_frame_right
import Theorems.hex_dd.hex_12.Thm_GL2QFT_Circuits_uniformlyImplementsOn_eq
import Theorems.hex_05.hex_4a.Thm_GL2QFT_Circuits_fieldWidths_poly
import Theorems.hex_89.hex_b4.Thm_GL2QFT_Circuits_bruhatFieldCoordinates_uniform
-- Portions adapted from Prove2Me contributor dmitry, Mackey encoder
-- submission b21c5de7-7614-4c40-845e-0dfba8fad98f. Apache-2.0.
-- This reduction isolates reversible Bruhat field arithmetic as a separate lemma.
set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA
  GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity
namespace MackeyBruhatReduction


lemma card_Fq (D : FieldData) : Fintype.card D.Fq = D.q := by
  have hdim : Module.finrank (ZMod D.p) D.Fq = D.r := by
    rw [(AdjoinRoot.powerBasis' D.f_monic).finrank, AdjoinRoot.powerBasis'_dim, D.f_deg]
  have hc := Module.card_eq_pow_finrank (K := ZMod D.p) (V := D.Fq)
  rw [ZMod.card, hdim] at hc
  exact hc

lemma card_Fq2 (D : FieldData) : Fintype.card D.Fq2 = D.q ^ 2 := by
  have hdim : Module.finrank D.Fq D.Fq2 = 2 := by
    rw [(AdjoinRoot.powerBasis' D.F_monic).finrank, AdjoinRoot.powerBasis'_dim, D.F_deg]
  have hc := Module.card_eq_pow_finrank (K := D.Fq) (V := D.Fq2)
  rw [card_Fq, hdim] at hc
  exact hc

lemma card_Fq_units (D : FieldData) : Fintype.card D.Fqˣ = D.q - 1 := by
  rw [Fintype.card_units, card_Fq]

lemma algebraMap_gen (D : FieldData) : algebraMap D.Fq D.Fq2 D.gen = D.h ^ (D.q + 1) := by
  unfold FieldData.gen
  have hnorm := @FiniteField.algebraMap_norm_eq_pow D.Fq D.Fq2 _ _ _ _ D.h
  rw [hnorm, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_Fq2, card_Fq]
  have hq : 1 < D.q := D.one_lt_q
  have hsq : D.q ^ 2 - 1 = (D.q + 1) * (D.q - 1) := by
    have hq2 : 1 ≤ D.q ^ 2 := Nat.one_le_pow 2 D.q (by omega)
    zify [Nat.le_of_lt hq, hq2]
    ring
  rw [hsq, Nat.mul_div_cancel _ (by omega)]

lemma orderOf_gen (D : FieldData) : orderOf D.gen = D.q - 1 := by
  let f : D.Fq →* D.Fq2 := (algebraMap D.Fq D.Fq2).toMonoidHom
  have hf : Function.Injective f := (algebraMap D.Fq D.Fq2).injective
  rw [← orderOf_injective f hf D.gen]
  change orderOf (algebraMap D.Fq D.Fq2 D.gen) = D.q - 1
  rw [algebraMap_gen, orderOf_pow' D.h (by omega), D.h_order]
  change (D.q ^ 2 - 1) / ((D.q ^ 2 - 1).gcd (D.q + 1)) = D.q - 1
  have hq : 1 < D.q := D.one_lt_q
  have hsq : D.q ^ 2 - 1 = (D.q - 1) * (D.q + 1) := by
    have hq2 : 1 ≤ D.q ^ 2 := Nat.one_le_pow 2 D.q (by omega)
    zify [Nat.le_of_lt hq, hq2]
    ring
  rw [hsq, Nat.gcd_eq_right (dvd_mul_left _ _), Nat.mul_div_cancel _ (by omega)]

lemma gen_ne_zero (D : FieldData) : D.gen ≠ 0 := by
  intro h
  have ho := orderOf_gen D
  rw [h, orderOf_zero] at ho
  have := D.one_lt_q
  omega

def uGen (D : FieldData) : D.Fqˣ := Units.mk0 D.gen (gen_ne_zero D)

lemma orderOf_uGen (D : FieldData) : orderOf (uGen D) = D.q - 1 := by
  rw [← orderOf_injective (Units.coeHom D.Fq) Units.val_injective (uGen D)]
  exact orderOf_gen D

lemma exists_pow_gen (D : FieldData) {x : D.Fq} (hx : x ≠ 0) : ∃ n : ℕ, D.gen ^ n = x := by
  let u := uGen D
  let φ : Fin (D.q - 1) → D.Fqˣ := fun k => u ^ k.val
  have hinj : Function.Injective φ := by
    intro i j hij
    have heq : u ^ i.val = u ^ j.val := hij
    rw [pow_eq_pow_iff_modEq, orderOf_uGen] at heq
    change i.val % (D.q - 1) = j.val % (D.q - 1) at heq
    ext
    rwa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at heq
  have hcard : Fintype.card (Fin (D.q - 1)) = Fintype.card D.Fqˣ := by
    rw [Fintype.card_fin, card_Fq_units]
  have hbij := (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩
  obtain ⟨k, hk⟩ := hbij.2 (Units.mk0 x hx)
  exact ⟨k.val, by simpa [φ, u, uGen] using congrArg Units.val hk⟩

lemma gen_pow_dlog (D : FieldData) {x : D.Fq} (hx : x ≠ 0) : D.gen ^ D.dlog x = x := by
  unfold FieldData.dlog
  rw [dif_pos (exists_pow_gen D hx)]
  exact Nat.find_spec (exists_pow_gen D hx)

lemma gen_pow_dlogLab (D : FieldData) {x : D.Fq} (hx : x ≠ 0) :
    D.gen ^ (D.dlogLab x).val = x := by
  have : NeZero (D.q - 1) := ⟨by have := D.one_lt_q; omega⟩
  have hval : (D.dlogLab x).val = D.dlog x % (D.q - 1) := by
    change ZMod.val (Nat.cast (D.dlog x) : ZMod (D.q - 1)) = _
    rw [ZMod.val_natCast]
  rw [hval, ← orderOf_gen D, pow_mod_orderOf]
  exact gen_pow_dlog D hx

lemma eq_dlogLab_of_pow (D : FieldData) {x : D.Fq} (hx : x ≠ 0) {d : D.Lab}
    (hd : D.gen ^ d.val = x) : d = D.dlogLab x := by
  have : NeZero (D.q - 1) := ⟨by have := D.one_lt_q; omega⟩
  have heq : D.gen ^ d.val = D.gen ^ (D.dlogLab x).val := hd.trans (gen_pow_dlogLab D hx).symm
  have hmod : d.val ≡ (D.dlogLab x).val [MOD orderOf D.gen] := by
    have h1 : (uGen D) ^ d.val = (uGen D) ^ (D.dlogLab x).val := by
      apply Units.ext
      simpa [Units.val_pow_eq_pow_val, uGen] using heq
    rw [pow_eq_pow_iff_modEq, orderOf_uGen] at h1
    rwa [orderOf_gen]
  rw [orderOf_gen] at hmod
  exact ZMod.val_injective _ (Nat.ModEq.eq_of_lt_of_lt hmod (ZMod.val_lt d) (ZMod.val_lt _))

lemma dlogLab_units_injective (D : FieldData) :
    Function.Injective (fun u : D.Fqˣ => D.dlogLab (u : D.Fq)) := by
  intro u v h
  dsimp only at h
  apply Units.ext
  have hu := gen_pow_dlogLab D u.ne_zero
  have hv := gen_pow_dlogLab D v.ne_zero
  rw [h] at hu
  exact hu.symm.trans hv

lemma norm_mulVec_le_of_iso {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (Φ : Matrix Y X ℂ) (hiso : Φ.conjTranspose * Φ = 1) (ψ : EuclideanSpace ℂ X) :
    ‖WithLp.toLp 2 (Φ.mulVec (WithLp.ofLp ψ))‖ ≤ ‖ψ‖ := by
  have hsq : ‖WithLp.toLp 2 (Φ.mulVec (WithLp.ofLp ψ))‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := by
      intro z
      rw [RCLike.star_def, mul_comm, Complex.mul_conj]
      norm_cast
      exact (Complex.normSq_eq_norm_sq z).symm
    have h_lhs : (∑ i : Y, ‖(WithLp.toLp 2 (Φ.mulVec (WithLp.ofLp ψ))) i‖ ^ 2) =
        ∑ i : Y, (star ((Φ.mulVec (WithLp.ofLp ψ)) i) * (Φ.mulVec (WithLp.ofLp ψ)) i).re :=
      Finset.sum_congr rfl fun i _ => hnorm _
    have h_rhs : (∑ j : X, ‖ψ j‖ ^ 2) = ∑ j : X, (star (ψ j) * ψ j).re :=
      Finset.sum_congr rfl fun j _ => hnorm _
    rw [h_lhs, h_rhs]
    have hsum : (∑ i : Y, star ((Φ.mulVec (WithLp.ofLp ψ)) i) * (Φ.mulVec (WithLp.ofLp ψ)) i) =
        ∑ j : X, star (ψ j) * ψ j := by
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ x : X, ∑ y : Y, ∑ z : X, star (ψ z) * star (Φ y z) * (Φ y x * ψ x)
          = ∑ x : X, ∑ z : X, (∑ y : Y, star (Φ y z) * Φ y x) * (star (ψ z) * ψ x) := by
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro z _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro y _
            ring
        _ = ∑ x : X, ∑ z : X, (if z = x then (1 : ℂ) else 0) * (star (ψ z) * ψ x) := by
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro z _
            have hm : (∑ y : Y, star (Φ y z) * Φ y x) = if z = x then 1 else 0 := by
              have h := congrFun (congrFun hiso z) x
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
            rw [hm]
        _ = ∑ x : X, star (ψ x) * ψ x := by
            apply Finset.sum_congr rfl; intro x _
            simp
    have hre := congrArg Complex.re hsum
    simpa [Complex.re_sum] using hre
  exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq.le

lemma permMat_iso {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (hf : Function.Injective f) :
    (permMat f).conjTranspose * permMat f = 1 := by
  ext x₁ x₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (f x₁)]
  · by_cases h : x₁ = x₂
    · subst h; simp
    · simp [h]; exact hf.ne h
  · intro y _ hy
    simp [hy]
  · intro hmem; exact absurd (Finset.mem_univ (f x₁)) hmem

lemma frameMat_iso {A X Y : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] [Fintype Y]
    (Φ : Matrix Y X ℂ) (hΦ : Φ.conjTranspose * Φ = 1) :
    (frameMat (A := A) Φ).conjTranspose * frameMat (A := A) Φ = 1 := by
  ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, frameMat,
    Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases ha : a₁ = a₂
  · subst ha
    rw [Finset.sum_eq_single a₁]
    · have hm := congrFun (congrFun hΦ x₁) x₂
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hm
    · intro a _ hne
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ a₁) h
  · simp [ha, Ne.symm ha]

lemma phiLog_iso (D : FieldData) : (phiLog D).conjTranspose * phiLog D = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_option, phiLog,
    Matrix.of_apply, Matrix.one_apply]
  by_cases hx : x = 0
  · subst hx
    have hs2 : ∀ d : D.Lab,
        star (if (0 : D.Fq) ≠ 0 ∧ D.gen ^ d.val = 0 then (1 : ℂ) else 0) *
          (if y ≠ 0 ∧ D.gen ^ d.val = y then 1 else 0) = 0 := fun _ => by simp
    rw [Finset.sum_eq_zero (fun d _ => hs2 d), add_zero]
    by_cases hy : y = 0 <;> simp [hy, Ne.symm]
  · have h0 : (if x = 0 then (1 : ℂ) else 0) = 0 := if_neg hx
    rw [h0, star_zero, zero_mul, zero_add]
    obtain ⟨d₀, hd₀, hd₀u⟩ : ∃ d₀ : D.Lab, D.gen ^ d₀.val = x ∧ ∀ d : D.Lab, D.gen ^ d.val = x → d = d₀ := by
      have huniq := fun d => eq_dlogLab_of_pow D hx (d := d)
      exact ⟨D.dlogLab x, gen_pow_dlogLab D hx, fun d hd => huniq d hd⟩
    rw [Finset.sum_eq_single d₀]
    · simp only [hx, ne_eq, not_false_eq_true, hd₀, and_self, ↓reduceIte, star_one, one_mul]
      by_cases hy : y = x
      · subst hy; simp [hx, hd₀]
      · have hne : ¬ (y ≠ 0 ∧ D.gen ^ d₀.val = y) := fun h => hy (hd₀.symm.trans h.2).symm
        simp [hy, Ne.symm hy, hne]
    · intro d _ hdd₀
      have hne : ¬ (x ≠ 0 ∧ D.gen ^ d.val = x) := fun h => hdd₀ (hd₀u d h.2)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ d₀) h

def encClassMap (D : FieldData) (g : D.G) : CosetT D × ((D.Fq × D.Fq) × D.Fq) :=
  let M : Matrix (Fin 2) (Fin 2) D.Fq := g
  let a := M 0 0
  let b := M 0 1
  let c := M 1 0
  let d := M 1 1
  if c = 0 then
    (.inl (), ((a, d), b * d⁻¹))
  else
    let x := a * c⁻¹
    let d' := b - x * d
    (.inr x, ((c, d'), d * d'⁻¹))

def decClassMap (D : FieldData) : CosetT D × ((D.Fq × D.Fq) × D.Fq) → Matrix (Fin 2) (Fin 2) D.Fq
  | (t, ((a, d), b)) => (cosetRep D t : Matrix (Fin 2) (Fin 2) D.Fq) * !![a, b * d; 0, d]

lemma g_det_ne_zero (D : FieldData) (g : D.G) : (g : Matrix (Fin 2) (Fin 2) D.Fq).det ≠ 0 := by
  intro hd
  have h1 : ((g : Matrix (Fin 2) (Fin 2) D.Fq) * ((g⁻¹ : D.G) : Matrix (Fin 2) (Fin 2) D.Fq)).det =
      (1 : Matrix (Fin 2) (Fin 2) D.Fq).det := by
    have hm : (g : Matrix (Fin 2) (Fin 2) D.Fq) * ((g⁻¹ : D.G) : Matrix (Fin 2) (Fin 2) D.Fq) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hm]
  rw [Matrix.det_mul, hd, zero_mul, Matrix.det_one] at h1
  exact one_ne_zero h1.symm

lemma encClassMap_a_ne_zero (D : FieldData) (g : D.G) : (encClassMap D g).2.1.1 ≠ 0 := by
  dsimp only [encClassMap]
  split_ifs with hc
  · have hd := g_det_ne_zero D g
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hd
    exact left_ne_zero_of_mul hd
  · exact hc

lemma encClassMap_d_ne_zero (D : FieldData) (g : D.G) : (encClassMap D g).2.1.2 ≠ 0 := by
  dsimp only [encClassMap]
  split_ifs with hc
  · have hd := g_det_ne_zero D g
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hd
    exact right_ne_zero_of_mul hd
  · intro hd'
    dsimp only at hd'
    have hmul : (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0 *
        ((g : Matrix (Fin 2) (Fin 2) D.Fq) 0 1 -
          (g : Matrix (Fin 2) (Fin 2) D.Fq) 0 0 * ((g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0)⁻¹ *
            (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 1) = 0 := by
      rw [hd', mul_zero]
    have hrew : (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0 *
        ((g : Matrix (Fin 2) (Fin 2) D.Fq) 0 1 -
          (g : Matrix (Fin 2) (Fin 2) D.Fq) 0 0 * ((g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0)⁻¹ *
            (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 1) =
        -((g : Matrix (Fin 2) (Fin 2) D.Fq).det) := by
      rw [Matrix.det_fin_two]
      calc (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0 *
            ((g : Matrix (Fin 2) (Fin 2) D.Fq) 0 1 -
              (g : Matrix (Fin 2) (Fin 2) D.Fq) 0 0 * ((g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0)⁻¹ *
                (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 1)
          = (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0 * (g : Matrix (Fin 2) (Fin 2) D.Fq) 0 1 -
              ((g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0 * ((g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0)⁻¹) *
                (g : Matrix (Fin 2) (Fin 2) D.Fq) 0 0 * (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 1 := by ring
        _ = (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0 * (g : Matrix (Fin 2) (Fin 2) D.Fq) 0 1 -
              1 * (g : Matrix (Fin 2) (Fin 2) D.Fq) 0 0 * (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 1 := by
            rw [mul_inv_cancel₀ hc]
        _ = -((g : Matrix (Fin 2) (Fin 2) D.Fq) 0 0 * (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 1 -
              (g : Matrix (Fin 2) (Fin 2) D.Fq) 0 1 * (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0) := by ring
    rw [hrew, neg_eq_zero] at hmul
    exact g_det_ne_zero D g hmul

lemma decClassMap_encClassMap (D : FieldData) (g : D.G) :
    decClassMap D (encClassMap D g) = (g : Matrix (Fin 2) (Fin 2) D.Fq) := by
  have hd_ne := encClassMap_d_ne_zero D g
  dsimp only [encClassMap] at hd_ne ⊢
  split_ifs with hc
  · rw [if_pos hc] at hd_ne
    dsimp only [decClassMap, cosetRep]
    change (1 : Matrix (Fin 2) (Fin 2) D.Fq) *
        !![(g : Matrix (Fin 2) (Fin 2) D.Fq) 0 0,
           (g : Matrix (Fin 2) (Fin 2) D.Fq) 0 1 * ((g : Matrix (Fin 2) (Fin 2) D.Fq) 1 1)⁻¹ *
             (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 1;
           0, (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 1] = _
    rw [one_mul]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hc, inv_mul_cancel_right₀ hd_ne]
  · rw [if_neg hc] at hd_ne
    dsimp only at hd_ne
    have hd_ne' : (g : Matrix (Fin 2) (Fin 2) D.Fq) 0 1 -
        (g : Matrix (Fin 2) (Fin 2) D.Fq) 0 0 *
          (((g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0)⁻¹ * (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 1) ≠ 0 := by
      rw [← mul_assoc]; exact hd_ne
    dsimp only [decClassMap, cosetRep]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_assoc, inv_mul_cancel₀ hc, inv_mul_cancel₀ hd_ne']

lemma decClassMap_inj_on (D : FieldData)
    {x₁ x₂ : CosetT D × ((D.Fq × D.Fq) × D.Fq)}
    (ha₁ : x₁.2.1.1 ≠ 0) (hd₁ : x₁.2.1.2 ≠ 0) (ha₂ : x₂.2.1.1 ≠ 0) (hd₂ : x₂.2.1.2 ≠ 0)
    (heq : decClassMap D x₁ = decClassMap D x₂) : x₁ = x₂ := by
  rcases x₁ with ⟨t₁, ⟨⟨a₁, d₁⟩, b₁⟩⟩
  rcases x₂ with ⟨t₂, ⟨⟨a₂, d₂⟩, b₂⟩⟩
  dsimp only at ha₁ hd₁ ha₂ hd₂
  rcases t₁ with ⟨⟩ | y₁ <;> rcases t₂ with ⟨⟩ | y₂
  · have h00 := congrFun (congrFun heq 0) 0
    have h01 := congrFun (congrFun heq 0) 1
    have h11 := congrFun (congrFun heq 1) 1
    simp only [decClassMap, cosetRep, Units.val_one, Matrix.one_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h00 h01 h11
    have hdd : d₁ = d₂ := h11
    subst hdd
    have hbb : b₁ = b₂ := mul_right_cancel₀ hd₁ h01
    rw [h00, hbb]
  · have h10 := congrFun (congrFun heq 1) 0
    simp [decClassMap, cosetRep, ha₂.symm] at h10
  · have h10 := congrFun (congrFun heq 1) 0
    simp [decClassMap, cosetRep, ha₁] at h10
  · have h00 := congrFun (congrFun heq 0) 0
    have h01 := congrFun (congrFun heq 0) 1
    have h10 := congrFun (congrFun heq 1) 0
    have h11 := congrFun (congrFun heq 1) 1
    simp [decClassMap, cosetRep, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
    have haa : a₁ = a₂ := h10
    subst haa
    have hyy : y₁ = y₂ := mul_right_cancel₀ ha₁ h00
    subst hyy
    have hbd : b₁ * d₁ = b₂ * d₂ := h11
    have hdd : d₁ = d₂ := by
      rw [hbd] at h01
      exact add_left_cancel h01
    subst hdd
    have hbb : b₁ = b₂ := mul_right_cancel₀ hd₁ hbd
    rw [hbb]

abbrev PreMid (D : FieldData) : Type := CosetT D × ((D.Fq × D.Fq) × D.Fq)

abbrev Mid (D : FieldData) : Type := CosetT D × ((Option D.Lab × Option D.Lab) × D.Fq)

def preMidInnerCode (D : FieldData) (y : (D.Fq × D.Fq) × D.Fq) :
    Qubits (((D.r + 1) * D.labW + (D.r + 1) * D.labW) + (D.r + 1) * D.labW) :=
  appendCode (appendCode (fun a : D.Fq => D.tagCode (.inl a)) (fun a : D.Fq => D.tagCode (.inl a)))
    (fun b : D.Fq => D.tagCode (.inl b)) y

def midInnerCode (D : FieldData) (y : (Option D.Lab × Option D.Lab) × D.Fq) :
    Qubits (((D.r + 1) * D.labW + (D.r + 1) * D.labW) + (D.r + 1) * D.labW) :=
  appendCode (appendCode (fun c : Option D.Lab => D.tagCode (D.xEmb c))
    (fun c : Option D.Lab => D.tagCode (D.xEmb c)))
    (fun b : D.Fq => D.tagCode (.inl b)) y

def preMidCode (D : FieldData) :
    PreMid D → Qubits ((1 + (D.r + 1) * D.labW) +
      (((D.r + 1) * D.labW + (D.r + 1) * D.labW) + (D.r + 1) * D.labW)) :=
  appendCode (cosetCode D) (preMidInnerCode D)

def midCode (D : FieldData) :
    Mid D → Qubits ((1 + (D.r + 1) * D.labW) +
      (((D.r + 1) * D.labW + (D.r + 1) * D.labW) + (D.r + 1) * D.labW)) :=
  appendCode (cosetCode D) (midInnerCode D)

def bInToMid (D : FieldData) (tb : CosetT D × D.BElt) : Mid D :=
  (tb.1, ((some (D.dlogLab (tb.2.1 : D.Fq)), some (D.dlogLab (tb.2.2.1 : D.Fq))), tb.2.2.2))

lemma midCode_bInToMid (D : FieldData) (tb : CosetT D × D.BElt) :
    midCode D (bInToMid D tb) = appendCode (cosetCode D) D.bInCode tb := rfl

lemma bInToMid_injective (D : FieldData) : Function.Injective (bInToMid D) := by
  intro ⟨t₁, ⟨a₁, d₁, b₁⟩⟩ ⟨t₂, ⟨a₂, d₂, b₂⟩⟩ h
  dsimp only [bInToMid] at h
  have ht : t₁ = t₂ := (Prod.mk.inj h).1
  have hb : b₁ = b₂ := (Prod.mk.inj (Prod.mk.inj h).2).2
  have had := (Prod.mk.inj (Prod.mk.inj h).2).1
  have ha : D.dlogLab (a₁ : D.Fq) = D.dlogLab (a₂ : D.Fq) := Option.some.inj (Prod.mk.inj had).1
  have hd : D.dlogLab (d₁ : D.Fq) = D.dlogLab (d₂ : D.Fq) := Option.some.inj (Prod.mk.inj had).2
  have ha' := dlogLab_units_injective D ha
  have hd' := dlogLab_units_injective D hd
  rw [ht, ha', hd', hb]

def phiLogPair (D : FieldData) : Matrix (Option D.Lab × Option D.Lab) (D.Fq × D.Fq) ℂ :=
  frameMat (phiLog D) * frameMatRight (phiLog D)

def phiLogFull (D : FieldData) : Matrix (Mid D) (PreMid D) ℂ :=
  frameMat (frameMatRight (phiLogPair D))

lemma phiLogPair_apply (D : FieldData) (ca cd : Option D.Lab) (a d : D.Fq)
    (ha : a ≠ 0) (hd : d ≠ 0) :
    phiLogPair D (ca, cd) (a, d) =
      if ca = some (D.dlogLab a) ∧ cd = some (D.dlogLab d) then 1 else 0 := by
  suffices h : (∑ k : Option D.Lab × D.Fq, frameMat (phiLog D) (ca, cd) k * frameMatRight (phiLog D) k (a, d)) =
      if ca = some (D.dlogLab a) ∧ cd = some (D.dlogLab d) then 1 else 0 by
    exact h
  rw [Finset.sum_eq_single (ca, d)]
  · simp only [frameMat, frameMatRight, Matrix.of_apply, ↓reduceIte]
    rcases ca with _ | α <;> rcases cd with _ | β
    · simp [phiLog, ha, hd]
    · simp [phiLog, ha, hd]
    · simp [phiLog, ha, hd]
    · simp only [phiLog, Matrix.of_apply, ha, hd, ne_eq, not_false_eq_true, true_and,
        ite_mul, one_mul, zero_mul, Option.some.injEq]
      by_cases hα : D.gen ^ α.val = a
      · have hα' := eq_dlogLab_of_pow D ha hα
        by_cases hβ : D.gen ^ β.val = d
        · have hβ' := eq_dlogLab_of_pow D hd hβ
          simp [hα', hβ', gen_pow_dlogLab D ha, gen_pow_dlogLab D hd]
        · have hβ' : β ≠ D.dlogLab d := fun h => hβ (h ▸ gen_pow_dlogLab D hd)
          simp [hα, hβ, hβ']
      · have hα' : α ≠ D.dlogLab a := fun h => hα (h ▸ gen_pow_dlogLab D ha)
        simp [hα, hα']
  · intro ⟨ca', d'⟩ _ hne
    simp only [frameMat, frameMatRight, Matrix.of_apply]
    by_cases h1 : ca = ca'
    · subst h1
      have h2 : d' ≠ d := fun heq => hne (by subst heq; rfl)
      simp [h2]
    · simp [h1]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

lemma phiLogFull_mul_permMat_eval (D : FieldData) (y : Mid D) (g : D.G) :
    (phiLogFull D * permMat (encClassMap D)) y g =
      let x := encClassMap D g
      if y = (x.1, ((some (D.dlogLab x.2.1.1), some (D.dlogLab x.2.1.2)), x.2.2)) then 1 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (encClassMap D g)]
  · simp only [permMat, Matrix.of_apply, ↓reduceIte, mul_one, phiLogFull, frameMat, frameMatRight]
    rcases y with ⟨yt, ⟨⟨yca, ycd⟩, yb⟩⟩
    rcases hx : encClassMap D g with ⟨xt, ⟨⟨xa, xd⟩, xb⟩⟩
    have ha : xa ≠ 0 := by have := encClassMap_a_ne_zero D g; rw [hx] at this; exact this
    have hd : xd ≠ 0 := by have := encClassMap_d_ne_zero D g; rw [hx] at this; exact this
    by_cases ht : yt = xt
    · subst ht
      by_cases hb : yb = xb
      · subst hb
        simp only [↓reduceIte, phiLogPair_apply D yca ycd xa xd ha hd]
        by_cases h1 : yca = some (D.dlogLab xa) ∧ ycd = some (D.dlogLab xd)
        · rw [if_pos h1, if_pos (by rcases h1 with ⟨rfl, rfl⟩; rfl)]
        · rw [if_neg h1, if_neg (by intro heq; simp only [Prod.mk.injEq] at heq; exact h1 heq.2.1)]
      · simp [hb]
    · simp [ht]
  · intro z _ hne
    simp [permMat, hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

lemma phiLogFull_mul_permMat_eq_mackeyEnc (D : FieldData) (tb : CosetT D × D.BElt) (g : D.G) :
    (phiLogFull D * permMat (encClassMap D)) (bInToMid D tb) g = mackeyEncMat D tb g := by
  rw [phiLogFull_mul_permMat_eval]
  dsimp only [mackeyEncMat, Matrix.of_apply]
  rcases hx : encClassMap D g with ⟨xt, ⟨⟨xa, xd⟩, xb⟩⟩
  have ha : xa ≠ 0 := by have := encClassMap_a_ne_zero D g; rw [hx] at this; exact this
  have hd : xd ≠ 0 := by have := encClassMap_d_ne_zero D g; rw [hx] at this; exact this
  dsimp only
  split_ifs with h1 hmat hmat2
  · rfl
  · exfalso; apply hmat
    dsimp only [bInToMid] at h1
    simp only [Prod.mk.injEq, Option.some.injEq] at h1
    rcases h1 with ⟨h_t, ⟨h_a, h_d⟩, h_b⟩
    have ha_eq : (tb.2.1 : D.Fq) = xa := by
      have := dlogLab_units_injective D (a₁ := tb.2.1) (a₂ := Units.mk0 xa ha) h_a
      exact congrArg Units.val this
    have hd_eq : (tb.2.2.1 : D.Fq) = xd := by
      have := dlogLab_units_injective D (a₁ := tb.2.2.1) (a₂ := Units.mk0 xd hd) h_d
      exact congrArg Units.val this
    have hdec : decClassMap D (xt, ((xa, xd), xb)) = (g : Matrix (Fin 2) (Fin 2) D.Fq) := by
      rw [← hx]; exact decClassMap_encClassMap D g
    rw [← hdec, ← h_t, ← ha_eq, ← hd_eq, ← h_b]; rfl
  · exfalso; apply h1
    dsimp only [bInToMid]
    have hdec_lhs : decClassMap D (encClassMap D g) =
        decClassMap D (tb.1, (((tb.2.1 : D.Fq), (tb.2.2.1 : D.Fq)), tb.2.2.2)) := by
      rw [decClassMap_encClassMap D g, hmat2]; rfl
    have hinj := decClassMap_inj_on D (encClassMap_a_ne_zero D g) (encClassMap_d_ne_zero D g)
      tb.2.1.ne_zero tb.2.2.1.ne_zero hdec_lhs
    rw [hx] at hinj
    simp only [Prod.mk.injEq] at hinj
    rcases hinj with ⟨ht', ⟨ha', hd'⟩, hb'⟩
    simp [ht', ha', hd', hb']
  · rfl

lemma phiLogFull_mul_permMat_outside (D : FieldData) (y : Mid D) (hy : y ∉ Set.range (bInToMid D))
    (g : D.G) : (phiLogFull D * permMat (encClassMap D)) y g = 0 := by
  rw [phiLogFull_mul_permMat_eval]
  dsimp only
  split_ifs with h
  · exfalso; apply hy
    let xa := (encClassMap D g).2.1.1
    let xd := (encClassMap D g).2.1.2
    refine ⟨((encClassMap D g).1, (Units.mk0 xa (encClassMap_a_ne_zero D g),
      Units.mk0 xd (encClassMap_d_ne_zero D g), (encClassMap D g).2.2)), ?_⟩
    exact h.symm
  · rfl

lemma embedVec_restrict_out {Y₁ Y₂ : Type} [Fintype Y₁] [Fintype Y₂] {W : ℕ}
    (ι : Y₁ → Y₂) (hι : Function.Injective ι)
    (c₁ : Y₁ → Qubits W) (c₂ : Y₂ → Qubits W)
    (hc : ∀ y₁, c₂ (ι y₁) = c₁ y₁)
    (v : Y₂ → ℂ) (hv : ∀ y₂, y₂ ∉ Set.range ι → v y₂ = 0) :
    embedVec c₂ (WithLp.toLp 2 v) = embedVec c₁ (WithLp.toLp 2 (fun y₁ => v (ι y₁))) := by
  apply WithLp.ofLp_injective
  funext q
  simp only [embedVec, WithLp.ofLp_toLp]
  have hsum : (∑ y₂ : Y₂, if c₂ y₂ = q then v y₂ else 0) =
      ∑ y₂ ∈ Finset.univ.image ι, if c₂ y₂ = q then v y₂ else 0 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun y₂ _ hy₂ => ?_
    have hnot : y₂ ∉ Set.range ι := by
      rintro ⟨y₁, rfl⟩
      exact hy₂ (Finset.mem_image_of_mem ι (Finset.mem_univ y₁))
    simp [hv y₂ hnot]
  rw [hsum, Finset.sum_image (fun a _ b _ hab => hι hab)]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [hc y₁]

lemma uniformlyImplementsOn_restrict_out {P : FieldData → Prop}
    {X Y₁ Y₂ : FieldData → Type} [∀ D, Fintype (X D)] [∀ D, Fintype (Y₁ D)] [∀ D, Fintype (Y₂ D)]
    {inW outW : FieldData → ℕ}
    {cin : ∀ D, X D → Qubits (inW D)}
    {cout₁ : ∀ D, Y₁ D → Qubits (outW D)}
    {cout₂ : ∀ D, Y₂ D → Qubits (outW D)}
    {Φ₁ : ∀ D, Matrix (Y₁ D) (X D) ℂ}
    {Φ₂ : ∀ D, Matrix (Y₂ D) (X D) ℂ}
    (h : UniformlyImplementsOn P cin cout₂ Φ₂)
    (ι : ∀ D, Y₁ D → Y₂ D) (hι : ∀ D, Function.Injective (ι D))
    (hc : ∀ D y₁, cout₂ D (ι D y₁) = cout₁ D y₁)
    (hΦ : ∀ D y₁ x, Φ₂ D (ι D y₁) x = Φ₁ D y₁ x)
    (hzero : ∀ D y₂, y₂ ∉ Set.range (ι D) → ∀ x, Φ₂ D y₂ x = 0) :
    UniformlyImplementsOn P cin cout₁ Φ₁ := by
  rcases h with ⟨wires, circ, builder, c, hb_poly, hb_eq, h_len, hspec⟩
  refine ⟨wires, circ, builder, c, hb_poly, hb_eq, h_len, fun D hP k => ?_⟩
  rcases hspec D hP k with ⟨h_in, h_out, h_imp⟩
  refine ⟨h_in, h_out, fun ψ => ?_⟩
  have himp := h_imp ψ
  have hemb : embedVec (fun y => padTo (wires D k) (cout₂ D y))
        (WithLp.toLp 2 ((Φ₂ D).mulVec (WithLp.ofLp ψ))) =
      embedVec (fun y => padTo (wires D k) (cout₁ D y))
        (WithLp.toLp 2 ((Φ₁ D).mulVec (WithLp.ofLp ψ))) := by
    have hres := embedVec_restrict_out (ι D) (hι D)
      (fun y => padTo (wires D k) (cout₁ D y))
      (fun y => padTo (wires D k) (cout₂ D y))
      (fun y₁ => by rw [hc D y₁])
      ((Φ₂ D).mulVec (WithLp.ofLp ψ))
      (fun y₂ hy₂ => by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun x _ => by rw [hzero D y₂ hy₂ x, zero_mul])
    rw [hres]
    congr 2
    ext y₁
    simp only [WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun x _ => by rw [hΦ D y₁ x]
  rwa [← hemb]

lemma tagCode_inl_bit (D : FieldData) (x : D.Fq) (k : ℕ) (hk : k < (D.r + 1) * D.labW) :
    D.tagCode (.inl x) ⟨k, hk⟩ =
      (if k < D.labW then false else (D.digit x (k / D.labW - 1)).testBit (k % D.labW)) := by
  have hq : 2 ≤ D.q := D.one_lt_q
  have hL : 0 < D.labW := by
    have : 4 ≤ D.q ^ 2 := by rw [sq]; exact Nat.mul_le_mul hq hq
    exact Nat.clog_pos (by decide) (by omega)
  dsimp only [FieldData.tagCode, packNat]
  by_cases h1 : k < D.labW
  · have hdiv0 : k / D.labW = 0 := Nat.div_eq_of_lt h1
    simp [h1, hdiv0]
  · have hdiv_pos : 1 ≤ k / D.labW := Nat.div_pos (not_lt.mp h1) hL
    have hdiv_ne : k / D.labW ≠ 0 := by omega
    simp [h1, hdiv_pos, hdiv_ne]

lemma cosetCode_bit (D : FieldData) (t : CosetT D) (k : ℕ) (hk : k < 1 + (D.r + 1) * D.labW) :
    cosetCode D t ⟨k, hk⟩ =
      if k = 0 then (match t with | .inl () => false | .inr _ => true)
      else let x : D.Fq := match t with | .inl () => 0 | .inr x => x
        if k - 1 < D.labW then false else (D.digit x ((k - 1) / D.labW - 1)).testBit ((k - 1) % D.labW) := by
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : (⟨0, hk⟩ : Fin (1 + (D.r + 1) * D.labW)) = Fin.castAdd _ ⟨0, by decide⟩ := rfl
    rcases t with ⟨⟩ | x <;> simp [cosetCode, boolAppCode, h0, Fin.append_left]
  · have hge : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hR : (⟨k, hk⟩ : Fin (1 + (D.r + 1) * D.labW)) = Fin.natAdd 1 ⟨k - 1, by omega⟩ := by
      ext; simp [hge]
    rw [if_neg hk0]
    rcases t with ⟨⟩ | x
    · simp only [cosetCode, boolAppCode, hR, Fin.append_right]
      exact tagCode_inl_bit D 0 (k - 1) (by omega)
    · simp only [cosetCode, boolAppCode, hR, Fin.append_right]
      exact tagCode_inl_bit D x (k - 1) (by omega)

def polyEvalFq (D : FieldData) (v : ℕ → ℕ) : D.Fq :=
  ∑ j ∈ Finset.range D.r, ((v j : ℕ) : D.Fq) * (AdjoinRoot.root D.f) ^ j

lemma polyEvalFq_congr (D : FieldData) {u v : ℕ → ℕ} (h : ∀ j < D.r, u j = v j) :
    polyEvalFq D u = polyEvalFq D v := by
  unfold polyEvalFq
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (Finset.mem_range.mp hj)]

lemma polyEvalFq_digits (D : FieldData) (x : D.Fq) :
    polyEvalFq D (fun j => D.digit x j) = x := by
  let P := AdjoinRoot.modByMonicHom D.f_monic x
  have hmk : AdjoinRoot.mk D.f P = x := by
    induction x using AdjoinRoot.induction_on with
    | ih q =>
      have hdiv := congrArg (AdjoinRoot.mk D.f) (Polynomial.modByMonic_add_div q D.f)
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at hdiv
      simpa [P, AdjoinRoot.modByMonicHom_mk D.f_monic q] using hdiv
  have hP_deg : P = ∑ j ∈ Finset.range D.r, Polynomial.C (P.coeff j) * Polynomial.X ^ j := by
    by_cases h0 : P = 0
    · simp [h0]
    · have hdeg_lt : P.degree < D.f.degree := by
        induction x using AdjoinRoot.induction_on with
        | ih q =>
          dsimp only [P]
          rw [AdjoinRoot.modByMonicHom_mk D.f_monic q]
          exact Polynomial.degree_modByMonic_lt q D.f_monic
      have hlt : P.natDegree < D.r := by
        rw [← D.f_deg]
        exact Polynomial.natDegree_lt_natDegree h0 hdeg_lt
      simpa [Polynomial.C_mul_X_pow_eq_monomial] using Polynomial.as_sum_range' P D.r hlt
  have hev := congrArg (AdjoinRoot.mk D.f) hP_deg
  rw [hmk, map_sum] at hev
  have hdigit : ∀ j, ((D.digit x j : ℕ) : D.Fq) = AdjoinRoot.of D.f (P.coeff j) := fun j => by
    dsimp only [FieldData.digit, P]
    rw [← map_natCast (AdjoinRoot.of D.f), ZMod.natCast_zmod_val]
  unfold polyEvalFq
  conv_rhs => rw [hev]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, hdigit]

lemma digitW_pos (D : FieldData) : 1 ≤ D.digitW :=
  Nat.clog_pos (by decide) D.hp.two_le

lemma digitW_le_labW (D : FieldData) : D.digitW ≤ D.labW := by
  unfold FieldData.digitW FieldData.labW
  have hpq : D.p ≤ D.q ^ 2 := by
    have hq2 : D.q ≤ D.q ^ 2 := Nat.le_self_pow (by decide) D.q
    have hp_q : D.p ≤ D.q := by
      change D.p ≤ D.p ^ D.r
      exact Nat.le_self_pow D.hr.ne' D.p
    exact le_trans hp_q hq2
  exact Nat.clog_mono_right 2 hpq

lemma digit_lt_p (D : FieldData) (x : D.Fq) (j : ℕ) : D.digit x j < D.p :=
  ZMod.val_lt _

lemma digit_testBit_of_ge (D : FieldData) (x : D.Fq) (j i : ℕ) (hi : D.digitW ≤ i) :
    (D.digit x j).testBit i = false := by
  have hlt : D.digit x j < 2 ^ D.digitW :=
    lt_of_lt_of_le (digit_lt_p D x j) (Nat.le_pow_clog (by decide : 1 < 2) D.p)
  have hlt_i : D.digit x j < 2 ^ i :=
    lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hi)
  exact Nat.testBit_eq_false_of_lt hlt_i

lemma hEncClass_uniform :
    UniformlyImplementsOn (fun _ => True)
      (fun D => D.inCode)
      (fun D => preMidCode D)
      (fun D => permMat (encClassMap D)) :=
  GL2QFT.Circuits.bruhatFieldCoordinates_uniform

lemma tagCode_inl_injective (D : FieldData) : Function.Injective (fun a : D.Fq => D.tagCode (.inl a)) := by
  intro a₁ a₂ h
  have hd : ∀ j < D.r, D.digit a₁ j = D.digit a₂ j := fun j hj => by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < D.digitW
    · have hk : (j + 1) * D.labW + i < (D.r + 1) * D.labW := by
        have h1 : i < D.labW := lt_of_lt_of_le hi (digitW_le_labW D)
        calc (j + 1) * D.labW + i < (j + 1) * D.labW + D.labW := by omega
          _ = (j + 2) * D.labW := by ring
          _ ≤ (D.r + 1) * D.labW := Nat.mul_le_mul_right _ (by omega)
      have hbit := congrArg (fun f : Qubits ((D.r + 1) * D.labW) => f ⟨(j + 1) * D.labW + i, hk⟩) h
      dsimp only at hbit
      rw [tagCode_inl_bit D a₁ _ hk, tagCode_inl_bit D a₂ _ hk] at hbit
      have hlab0 : 0 < D.labW := Nat.le_trans (digitW_pos D) (digitW_le_labW D)
      have hge : ¬ ((j + 1) * D.labW + i < D.labW) := by
        have : D.labW ≤ (j + 1) * D.labW := Nat.le_mul_of_pos_left _ (by omega); omega
      have hdiv : ((j + 1) * D.labW + i) / D.labW - 1 = j := by
        rw [add_comm ((j + 1) * D.labW) i, Nat.add_mul_div_right _ _ hlab0, Nat.div_eq_of_lt (lt_of_lt_of_le hi (digitW_le_labW D))]; omega
      have hmod : ((j + 1) * D.labW + i) % D.labW = i := by
        rw [add_comm ((j + 1) * D.labW) i, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (lt_of_lt_of_le hi (digitW_le_labW D))]
      simpa [hge, hdiv, hmod] using hbit
    · rw [digit_testBit_of_ge D a₁ j i (not_lt.mp hi), digit_testBit_of_ge D a₂ j i (not_lt.mp hi)]
  rw [← polyEvalFq_digits D a₁, ← polyEvalFq_digits D a₂]
  exact polyEvalFq_congr D hd

lemma tagCode_xEmb_injective (D : FieldData) : Function.Injective (fun c : Option D.Lab => D.tagCode (D.xEmb c)) := by
  intro c₁ c₂ h
  have hlab0 : 0 < D.labW := Nat.le_trans (digitW_pos D) (digitW_le_labW D)
  have h0_lt : 0 < (D.r + 1) * D.labW := Nat.mul_pos (by omega) hlab0
  have hbit0 := congrArg (fun f : Qubits ((D.r + 1) * D.labW) => f ⟨0, h0_lt⟩) h
  rcases c₁ with _ | d₁ <;> rcases c₂ with _ | d₂
  · rfl
  · exfalso
    have : false = true := by
      simpa [FieldData.xEmb, FieldData.tagCode, packNat, hlab0] using hbit0
    cases this
  · exfalso
    have : true = false := by
      simpa [FieldData.xEmb, FieldData.tagCode, packNat, hlab0] using hbit0
    cases this
  · congr 1
    apply ZMod.val_injective
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < D.labW
    · have hk : 1 * D.labW + i < (D.r + 1) * D.labW := by
        have h2 : 2 ≤ D.r + 1 := by have := D.hr; omega
        have : 2 * D.labW ≤ (D.r + 1) * D.labW := Nat.mul_le_mul_right _ h2
        omega
      have hbit := congrArg (fun f : Qubits ((D.r + 1) * D.labW) => f ⟨1 * D.labW + i, hk⟩) h
      have hdiv : (1 * D.labW + i) / D.labW = 1 := by
        rw [add_comm (1 * D.labW) i, Nat.add_mul_div_right _ _ hlab0, Nat.div_eq_of_lt hi, Nat.add_zero]
      have hmod : (1 * D.labW + i) % D.labW = i := by
        rw [add_comm (1 * D.labW) i, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
      rw [one_mul] at hdiv hmod
      simpa [FieldData.xEmb, FieldData.tagCode, packNat, hlab0.ne', hdiv, hmod] using hbit
    · have hpow : D.q - 1 < 2 ^ D.labW := by
        have h1 := Nat.le_pow_clog (by decide : 1 < 2) (D.q ^ 2)
        change D.q ^ 2 ≤ 2 ^ D.labW at h1
        have hq : 2 ≤ D.q := D.one_lt_q
        have hq2 : D.q ≤ D.q ^ 2 := Nat.le_self_pow (by decide) D.q
        omega
      have hd₁ : d₁.val < 2 ^ i := lt_of_lt_of_le (lt_trans (ZMod.val_lt d₁) hpow) (Nat.pow_le_pow_right (by decide) (not_lt.mp hi))
      have hd₂ : d₂.val < 2 ^ i := lt_of_lt_of_le (lt_trans (ZMod.val_lt d₂) hpow) (Nat.pow_le_pow_right (by decide) (not_lt.mp hi))
      rw [Nat.testBit_eq_false_of_lt hd₁, Nat.testBit_eq_false_of_lt hd₂]

lemma cosetCode_injective (D : FieldData) : Function.Injective (cosetCode D) := by
  intro t₁ t₂ h
  have hlab0 : 0 < D.labW := Nat.le_trans (digitW_pos D) (digitW_le_labW D)
  have h0_lt : 0 < 1 + (D.r + 1) * D.labW := by omega
  have hbit0 := congrArg (fun f : Qubits (1 + (D.r + 1) * D.labW) => f ⟨0, h0_lt⟩) h
  rw [cosetCode_bit D t₁ 0 h0_lt, cosetCode_bit D t₂ 0 h0_lt] at hbit0
  rcases t₁ with ⟨⟩ | x₁ <;> rcases t₂ with ⟨⟩ | x₂
  · rfl
  · simp at hbit0
  · simp at hbit0
  · congr 1
    apply tagCode_inl_injective D
    ext ⟨k, hk⟩
    have hbitk := congrArg (fun f : Qubits (1 + (D.r + 1) * D.labW) => f ⟨k + 1, by omega⟩) h
    rw [cosetCode_bit D (.inr x₁) (k + 1) (by omega), cosetCode_bit D (.inr x₂) (k + 1) (by omega)] at hbitk
    dsimp only
    rw [tagCode_inl_bit D x₁ k hk, tagCode_inl_bit D x₂ k hk]
    simpa using hbitk

lemma hLogFrame :
    UniformlyImplementsOn (fun _ => True)
      (fun D => preMidCode D)
      (fun D => midCode D)
      (fun D => phiLogFull D) := by
  have h1 :
      UniformlyImplementsOn (fun _ => True)
        (fun D (y : D.Fq × D.Fq) => appendCode (fun a : D.Fq => D.tagCode (.inl a)) (fun a : D.Fq => D.tagCode (.inl a)) y)
        (fun D (y : D.Fq × Option D.Lab) => appendCode (fun a : D.Fq => D.tagCode (.inl a)) (fun c : Option D.Lab => D.tagCode (D.xEmb c)) y)
        (fun D => frameMat (phiLog D)) :=
    uniformlyImplementsOn_frame (fun D (a : D.Fq) => D.tagCode (.inl a)) lemma_6_8_log_g
      (fun D _ => tagCode_inl_injective D)
      ⟨fieldWidths_poly.2.1.choose, fieldWidths_poly.2.1.choose_spec.1,
        fun D _ => fieldWidths_poly.2.1.choose_spec.2 D⟩
  have h2 :
      UniformlyImplementsOn (fun _ => True)
        (fun D (y : D.Fq × Option D.Lab) => appendCode (fun a : D.Fq => D.tagCode (.inl a)) (fun c : Option D.Lab => D.tagCode (D.xEmb c)) y)
        (fun D (y : Option D.Lab × Option D.Lab) => appendCode (fun c : Option D.Lab => D.tagCode (D.xEmb c)) (fun c : Option D.Lab => D.tagCode (D.xEmb c)) y)
        (fun D => frameMatRight (phiLog D)) :=
    uniformlyImplementsOn_frame_right (fun D (c : Option D.Lab) => D.tagCode (D.xEmb c)) lemma_6_8_log_g
      (fun D _ => tagCode_xEmb_injective D)
      ⟨fieldWidths_poly.2.1.choose, fieldWidths_poly.2.1.choose_spec.1,
        fun D _ => fieldWidths_poly.2.1.choose_spec.2 D⟩
      ⟨fieldWidths_poly.2.1.choose, fieldWidths_poly.2.1.choose_spec.1,
        fun D _ => fieldWidths_poly.2.1.choose_spec.2 D⟩
  have hPair_seq :
      UniformlyImplementsOn (fun _ => True)
        (fun D (y : D.Fq × D.Fq) => appendCode (fun a : D.Fq => D.tagCode (.inl a)) (fun a : D.Fq => D.tagCode (.inl a)) y)
        (fun D (y : Option D.Lab × Option D.Lab) => appendCode (fun c : Option D.Lab => D.tagCode (D.xEmb c)) (fun c : Option D.Lab => D.tagCode (D.xEmb c)) y)
        (fun D => frameMatRight (phiLog D) * frameMat (phiLog D)) :=
    uniformlyImplementsOn_seq h1 h2 fun D _ ψ =>
      norm_mulVec_le_of_iso (frameMat (phiLog D)) (frameMat_iso _ (phiLog_iso D)) ψ
  have hPair :
      UniformlyImplementsOn (fun _ => True)
        (fun D (y : D.Fq × D.Fq) => appendCode (fun a : D.Fq => D.tagCode (.inl a)) (fun a : D.Fq => D.tagCode (.inl a)) y)
        (fun D (y : Option D.Lab × Option D.Lab) => appendCode (fun c : Option D.Lab => D.tagCode (D.xEmb c)) (fun c : Option D.Lab => D.tagCode (D.xEmb c)) y)
        (fun D => phiLogPair D) := by
    refine uniformlyImplementsOn_eq hPair_seq fun D _ => ?_
    ext ⟨c₁, c₂⟩ ⟨a₁, a₂⟩
    have hm1 : (frameMatRight (B := Option D.Lab) (phiLog D) * frameMat (A := D.Fq) (phiLog D)) (c₁, c₂) (a₁, a₂) =
        ∑ x : D.Fq × Option D.Lab,
          frameMatRight (B := Option D.Lab) (phiLog D) (c₁, c₂) x * frameMat (A := D.Fq) (phiLog D) x (a₁, a₂) := rfl
    have hm2 : phiLogPair D (c₁, c₂) (a₁, a₂) =
        ∑ x : Option D.Lab × D.Fq,
          frameMat (A := Option D.Lab) (phiLog D) (c₁, c₂) x * frameMatRight (B := D.Fq) (phiLog D) x (a₁, a₂) := rfl
    erw [hm1, hm2]
    simp only [frameMat, frameMatRight, Matrix.of_apply]
    have hl : (∑ x : D.Fq × Option D.Lab,
        (if c₂ = x.2 then phiLog D c₁ x.1 else 0) *
          (if x.1 = a₁ then phiLog D x.2 a₂ else 0)) =
        phiLog D c₁ a₁ * phiLog D c₂ a₂ := by
      rw [Finset.sum_eq_single (a₁, c₂)]
      · simp
      · intro x _ hx
        by_cases h1x : c₂ = x.2 <;> by_cases h2x : x.1 = a₁
        · exfalso; exact hx (Prod.ext h2x h1x.symm)
        · simp [h2x]
        · simp [h1x]
        · simp [h1x, h2x]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hr : (∑ x : Option D.Lab × D.Fq,
        (if c₁ = x.1 then phiLog D c₂ x.2 else 0) *
          (if x.2 = a₂ then phiLog D x.1 a₁ else 0)) =
        phiLog D c₂ a₂ * phiLog D c₁ a₁ := by
      rw [Finset.sum_eq_single (c₁, a₂)]
      · simp
      · intro x _ hx
        by_cases h1x : c₁ = x.1 <;> by_cases h2x : x.2 = a₂
        · exfalso; exact hx (Prod.ext h1x.symm h2x)
        · simp [h2x]
        · simp [h1x]
        · simp [h1x, h2x]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hl, hr, mul_comm]
  have hInner :
      UniformlyImplementsOn (fun _ => True)
        (fun D => preMidInnerCode D)
        (fun D => midInnerCode D)
        (fun D => frameMatRight (phiLogPair D)) :=
    uniformlyImplementsOn_frame_right (fun D (b : D.Fq) => D.tagCode (.inl b)) hPair
      (fun D _ => tagCode_inl_injective D)
      ⟨fieldWidths_poly.2.2.1.choose, fieldWidths_poly.2.2.1.choose_spec.1,
        fun D _ => fieldWidths_poly.2.2.1.choose_spec.2 D⟩
      ⟨fieldWidths_poly.2.1.choose, fieldWidths_poly.2.1.choose_spec.1,
        fun D _ => fieldWidths_poly.2.1.choose_spec.2 D⟩
  exact uniformlyImplementsOn_frame cosetCode hInner
    (fun D _ => cosetCode_injective D)
    ⟨fieldWidths_poly.2.2.2.1.choose, fieldWidths_poly.2.2.2.1.choose_spec.1,
      fun D _ => fieldWidths_poly.2.2.2.1.choose_spec.2 D⟩

lemma encClassMap_injective (D : FieldData) : Function.Injective (encClassMap D) := by
  intro g₁ g₂ h
  apply Units.ext
  have := congrArg (decClassMap D) h
  rwa [decClassMap_encClassMap, decClassMap_encClassMap] at this

lemma mackeyEnc_sol :
    UniformlyImplementsOn (fun _ => True)
      (fun D => D.inCode)
      (fun D => appendCode (cosetCode D) D.bInCode)
      (fun D => mackeyEncMat D) := by
  have hFull := uniformlyImplementsOn_seq hEncClass_uniform hLogFrame fun D _ ψ =>
    norm_mulVec_le_of_iso (permMat (encClassMap D)) (permMat_iso (encClassMap D) (encClassMap_injective D)) ψ
  exact uniformlyImplementsOn_restrict_out hFull bInToMid bInToMid_injective
    midCode_bInToMid phiLogFull_mul_permMat_eq_mackeyEnc phiLogFull_mul_permMat_outside

end MackeyBruhatReduction

theorem solution :
    UniformlyImplementsOn (fun _ => True)
      (fun D => D.inCode)
      (fun D => appendCode (cosetCode D) D.bInCode)
      (fun D => mackeyEncMat D) :=
  MackeyBruhatReduction.mackeyEnc_sol
