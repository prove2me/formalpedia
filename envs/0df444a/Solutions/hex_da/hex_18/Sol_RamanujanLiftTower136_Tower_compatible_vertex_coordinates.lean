-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.compatible_vertex_coordinates
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:57:11.161956+00:00
-- url     : https://prove2.me/submissions/c8d315f8-c73c-48c4-a6ce-bde2065e8ff3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_2a.hex_5a.Def_RLT136_LibF
import Definitions.hex_99.hex_9a.Def_RamanujanLiftTower136_Tower_Adeles
import Theorems.hex_c7.hex_ee.Thm_RamanujanLiftTower136_Tower_level_zero_class_number_one
import Theorems.hex_7d.hex_7b.Thm_RamanujanLiftTower136_Tower_level_zero_units

namespace RamanujanLiftTower136.Tower.CV
open Classical

lemma f1_zmod_zero_iff (m : ℕ) (x : ℚ_[2]) (hx : ‖x‖ ≤ 1) :
    PadicInt.toZModPow m (toPadicInt x) = 0 ↔ ‖x‖ ≤ (1/2 : ℝ)^m := by
  have ex := LC.lc3_toPadicInt x hx
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow,
    PadicInt.norm_def, ex]
  have hp : (2:ℝ) ^ (-(m:ℤ)) = (1/2:ℝ)^m := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  push_cast; rw [hp]

lemma f1_zmod2 (z : ZMod (2^1)) : z = 0 ∨ z = 1 := by
  revert z; decide

lemma f1_det_unit {g h : Matrix (Fin 2) (Fin 2) ℚ_[2]} (hg : ∀ i j, ‖g i j‖ ≤ 1)
    (hh : ∀ i j, ‖h i j‖ ≤ 1) (hgh : g * h = 1) : ‖g.det‖ = 1 := by
  have e : g.det * h.det = 1 := by rw [← Matrix.det_mul, hgh, Matrix.det_one]
  have h1 := LC.det_norm_le hg
  have h2 := LC.det_norm_le hh
  have h3 : ‖g.det‖ * ‖h.det‖ = 1 := by rw [← norm_mul, e, norm_one]
  nlinarith [norm_nonneg g.det, norm_nonneg h.det]

lemma f1_inv_off {g h : Matrix (Fin 2) (Fin 2) ℚ_[2]} (hg : ∀ i j, ‖g i j‖ ≤ 1)
    (hh : ∀ i j, ‖h i j‖ ≤ 1) (hgh : g * h = 1) :
    ‖h 0 1‖ = ‖g 0 1‖ ∧ ‖h 1 0‖ = ‖g 1 0‖ := by
  have hd := f1_det_unit hg hh hgh
  have hd0 : g.det ≠ 0 := by
    intro e; rw [e, norm_zero] at hd; exact zero_ne_one hd
  have hv : h = g⁻¹ := (Matrix.inv_eq_right_inv hgh).symm
  rw [hv, Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
  simp [norm_neg, norm_mul, norm_inv, hd]

lemma f1_diag_unit {g h : Matrix (Fin 2) (Fin 2) ℚ_[2]} (hg : ∀ i j, ‖g i j‖ ≤ 1)
    (hh : ∀ i j, ‖h i j‖ ≤ 1) (hgh : g * h = 1) (h01 : ‖g 0 1‖ ≤ 1/2) :
    ‖g 0 0‖ = 1 ∧ ‖g 1 1‖ = 1 := by
  have hd := f1_det_unit hg hh hgh
  have h2 : ‖g 0 1 * g 1 0‖ ≤ 1/2 := LC.lc3_mul_le' h01 (hg 1 0)
  constructor
  · by_contra hne
    have hlt : ‖g 0 0‖ < 1 := lt_of_le_of_ne (hg 0 0) hne
    have h1 : ‖g 0 0 * g 1 1‖ ≤ 1/2 := LC.lc3_mul_le' (LC.lc3_norm_le_half _ hlt) (hg 1 1)
    have := LC.lc3_na_sub h1 h2
    rw [← Matrix.det_fin_two] at this
    linarith
  · by_contra hne
    have hlt : ‖g 1 1‖ < 1 := lt_of_le_of_ne (hg 1 1) hne
    have h1 : ‖g 0 0 * g 1 1‖ ≤ 1/2 := LC.lc3_mul_le (hg 0 0) (LC.lc3_norm_le_half _ hlt)
    have := LC.lc3_na_sub h1 h2
    rw [← Matrix.det_fin_two] at this
    linarith

theorem cv_Kmem (M : (Matrix (Fin 2) (Fin 2) ℚ_[2])ˣ) :
    M ∈ K ↔ ((M : Matrix (Fin 2) (Fin 2) ℚ_[2]) ∈ LamN 0 ∧
      ((M⁻¹ : (Matrix (Fin 2) (Fin 2) ℚ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℚ_[2]) ∈ LamN 0) := by
  set g : Matrix (Fin 2) (Fin 2) ℚ_[2] := (M : Matrix (Fin 2) (Fin 2) ℚ_[2]) with hgdef
  set h : Matrix (Fin 2) (Fin 2) ℚ_[2] :=
    ((M⁻¹ : (Matrix (Fin 2) (Fin 2) ℚ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℚ_[2]) with hhdef
  have hgh : g * h = 1 := M.mul_inv
  have hp1 : (1/2 : ℝ)^(0+1) = 1/2 := by norm_num
  constructor
  · rintro ⟨hint, hmod⟩
    have hg : ∀ i j, ‖g i j‖ ≤ 1 := fun i j => (hint i j).1
    have hh : ∀ i j, ‖h i j‖ ≤ 1 := fun i j => (hint i j).2
    have e01 := (f1_zmod_zero_iff 1 (g 0 1) (hg 0 1)).1 (by simpa using hmod 0 1)
    have e10 := (f1_zmod_zero_iff 1 (g 1 0) (hg 1 0)).1 (by simpa using hmod 1 0)
    obtain ⟨i01, i10⟩ := f1_inv_off hg hh hgh
    refine ⟨⟨hg, ?_, ?_⟩, ⟨hh, ?_, ?_⟩⟩
    · rw [hp1]; simpa using e01
    · simpa using e10
    · rw [hp1, i01]; simpa using e01
    · rw [i10]; simpa using e10
  · rintro ⟨hgL, hhL⟩
    have hg := hgL.1
    have hh := hhL.1
    have h01 : ‖g 0 1‖ ≤ 1/2 := by have := hgL.2.1; rwa [hp1] at this
    obtain ⟨u00, u11⟩ := f1_diag_unit hg hh hgh h01
    have one_of : ∀ x : ℚ_[2], ‖x‖ = 1 → PadicInt.toZModPow 1 (toPadicInt x) = 1 := by
      intro x hx
      rcases f1_zmod2 (PadicInt.toZModPow 1 (toPadicInt x)) with e | e
      · have := (f1_zmod_zero_iff 1 x hx.le).1 e
        rw [hx] at this; norm_num at this
      · exact e
    refine ⟨fun i j => ⟨hg i j, hh i j⟩, fun i j => ?_⟩
    fin_cases i <;> fin_cases j
    · simpa using one_of _ u00
    · simpa using (f1_zmod_zero_iff 1 (g 0 1) (hg 0 1)).2 (by simpa using h01)
    · simpa using (f1_zmod_zero_iff 1 (g 1 0) (hg 1 0)).2 (by simpa using hgL.2.2)
    · simpa using one_of _ u11

lemma f1_half_val (n : ℕ) (z : ℤ_[2]) :
    (PadicInt.toZModPow (n+1) (2 * z)).val / 2 = (PadicInt.toZModPow n z).val := by
  have hc : PadicInt.toZModPow n z =
      ((PadicInt.toZModPow (n+1) z).val : ZMod (2^n)) := by
    rw [← PadicInt.zmod_cast_comp_toZModPow n (n+1) (by omega), RingHom.comp_apply,
      ZMod.castHom_apply, ZMod.cast_eq_val]
  set w := (PadicInt.toZModPow (n+1) z).val
  have h2 : PadicInt.toZModPow (n+1) (2 * z) = ((2 * w : ℕ) : ZMod (2^(n+1))) := by
    rw [map_mul, show (2 : ℤ_[2]) = ((2:ℕ) : ℤ_[2]) by norm_num, map_natCast]
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [h2, hc, ZMod.val_natCast, ZMod.val_natCast, pow_succ, mul_comm (2^n) 2,
    Nat.mul_mod_mul_left]
  omega

theorem cv_cosetIdx_phi (n : ℕ) (a b : Matrix (Fin 2) (Fin 2) ℚ_[2]) (ha : a ∈ LamN 0)
    (hb : b ∈ LamN 0) (hab : a * b = 1) :
    LC.cosetIdx n a = (PadicInt.toZModPow n (phi a 0)).val := by
  have h11 := LC.u11_unit ha hb hab
  have hα := LC.u01_div a ha h11
  set α := a 0 1 / a 1 1 with hαdef
  have hβ : ‖α / 2‖ ≤ 1 := by
    rw [norm_div, norm_two_Q2]
    have : ‖α‖ / 2⁻¹ = 2 * ‖α‖ := by field_simp
    rw [this]; linarith
  have hphi : phi a 0 = toPadicInt (α / 2) := by
    unfold phi; congr 1; simp only [PadicInt.coe_zero, mul_zero, zero_add]
    rw [hαdef]; ring
  have h2 : toPadicInt α = 2 * toPadicInt (α / 2) := by
    apply Subtype.ext
    rw [LC.lc3_toPadicInt α (hα.trans (by norm_num))]
    rw [PadicInt.coe_mul, LC.lc3_toPadicInt _ hβ]
    have : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_num
    rw [this]; field_simp
  unfold LC.cosetIdx
  rw [← hαdef, hphi, h2, f1_half_val]

end RamanujanLiftTower136.Tower.CV

namespace RamanujanLiftTower136.Tower.CV
open Classical

noncomputable def f1_V (n : ℕ) (a : KElement) : Vertex n :=
  PadicInt.toZModPow n (phi (a.val : Matrix (Fin 2) (Fin 2) ℚ_[2]) 0)

lemma f1_mem (a : KElement) :
    ((a.val : (Matrix (Fin 2) (Fin 2) ℚ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℚ_[2]) ∈ LamN 0 ∧
    ((a.val⁻¹ : (Matrix (Fin 2) (Fin 2) ℚ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℚ_[2]) ∈ LamN 0 :=
  (cv_Kmem a.val).1 a.property

lemma f1_V_val (n : ℕ) (a : KElement) :
    (f1_V n a).val = LC.cosetIdx n (a.val : Matrix (Fin 2) (Fin 2) ℚ_[2]) :=
  (cv_cosetIdx_phi n _ _ (f1_mem a).1 (f1_mem a).2 a.val.mul_inv).symm

lemma f1_V_eq_iff (n : ℕ) (a b : KElement) :
    f1_V n a = f1_V n b ↔
      (fun x => (a.val : Matrix (Fin 2) (Fin 2) ℚ_[2]) * x) '' LamN n =
      (fun x => (b.val : Matrix (Fin 2) (Fin 2) ℚ_[2]) * x) '' LamN n := by
  rw [LC.coset_eq_iff n _ _ _ _ (f1_mem a).1 (f1_mem a).2 a.val.mul_inv
    (f1_mem b).1 (f1_mem b).2 b.val.mul_inv, ← f1_V_val, ← f1_V_val]
  exact ⟨fun h => by rw [h], fun h => ZMod.val_injective _ h⟩

lemma f1_resp (n : ℕ) (a b : KElement) (hr : kCosetRelation n a b) : f1_V n a = f1_V n b := by
  obtain ⟨u, hu, hb⟩ := hr
  rw [f1_V_eq_iff]
  have hu1 : ((u.val : (Matrix (Fin 2) (Fin 2) ℚ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℚ_[2]) ∈ LamN n := by
    rw [← LC.dyadicOrder_eq_LamN]; exact hu.1
  have hu2 : ((u.val⁻¹ : (Matrix (Fin 2) (Fin 2) ℚ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℚ_[2]) ∈ LamN n := by
    rw [← LC.dyadicOrder_eq_LamN]; exact hu.2
  have hbm : (b.val : Matrix (Fin 2) (Fin 2) ℚ_[2]) = (a.val : Matrix (Fin 2) (Fin 2) ℚ_[2]) * (u.val : Matrix (Fin 2) (Fin 2) ℚ_[2]) := by
    rw [hb]; rfl
  have ham : (a.val : Matrix (Fin 2) (Fin 2) ℚ_[2]) = (b.val : Matrix (Fin 2) (Fin 2) ℚ_[2]) * ((u.val⁻¹ : (Matrix (Fin 2) (Fin 2) ℚ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℚ_[2]) := by
    rw [hb, Units.val_mul, mul_assoc, Units.mul_inv, mul_one]
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_ * x, LC.lamN_mul n hu2 hx, by simp only; rw [ham, mul_assoc]⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_ * x, LC.lamN_mul n hu1 hx, by simp only; rw [hbm, mul_assoc]⟩

lemma f1_inj (n : ℕ) (a b : KElement) (h : f1_V n a = f1_V n b) :
    (Quot.mk (kCosetRelation n) a) = Quot.mk _ b := by
  rw [f1_V_eq_iff] at h
  have hbmem : (b.val : Matrix (Fin 2) (Fin 2) ℚ_[2]) ∈
      (fun x => (a.val : Matrix (Fin 2) (Fin 2) ℚ_[2]) * x) '' LamN n := by
    rw [h]; exact ⟨1, LC.one_mem_lamN n, mul_one _⟩
  have hamem : (a.val : Matrix (Fin 2) (Fin 2) ℚ_[2]) ∈
      (fun x => (b.val : Matrix (Fin 2) (Fin 2) ℚ_[2]) * x) '' LamN n := by
    rw [← h]; exact ⟨1, LC.one_mem_lamN n, mul_one _⟩
  obtain ⟨x, hx, hbx⟩ := hbmem
  obtain ⟨y, hy, hay⟩ := hamem
  set w : (Matrix (Fin 2) (Fin 2) ℚ_[2])ˣ := a.val⁻¹ * b.val with hw
  have hw1 : (w : Matrix (Fin 2) (Fin 2) ℚ_[2]) = x := by
    rw [hw, Units.val_mul]; simp only at hbx
    rw [← hbx, ← mul_assoc, Units.inv_mul, one_mul]
  have hw2 : ((w⁻¹ : (Matrix (Fin 2) (Fin 2) ℚ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℚ_[2]) = y := by
    rw [hw, mul_inv_rev, inv_inv, Units.val_mul]; simp only at hay
    rw [← hay, ← mul_assoc, Units.inv_mul, one_mul]
  have hwK : w ∈ K := (cv_Kmem w).2 ⟨by rw [hw1]; exact LC.lamN_mono n hx,
    by rw [hw2]; exact LC.lamN_mono n hy⟩
  apply Quot.sound
  refine ⟨⟨w, hwK⟩, ⟨?_, ?_⟩, ?_⟩
  · show (w : Matrix (Fin 2) (Fin 2) ℚ_[2]) ∈ dyadicOrder n
    rw [LC.dyadicOrder_eq_LamN, hw1]; exact hx
  · show ((w⁻¹ : (Matrix (Fin 2) (Fin 2) ℚ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℚ_[2]) ∈ dyadicOrder n
    rw [LC.dyadicOrder_eq_LamN, hw2]; exact hy
  · show b.val = a.val * w
    rw [hw, mul_inv_cancel_left]

lemma f1_surj (n : ℕ) (t : Vertex n) : ∃ a : KElement, f1_V n a = t := by
  obtain ⟨h1, h2, h3⟩ := LC.translation_mem t.val
  let U : (Matrix (Fin 2) (Fin 2) ℚ_[2])ˣ :=
    ⟨translation t.val, LC.translationInv t.val, h3, mul_eq_one_comm.1 h3⟩
  have hUK : U ∈ K := (cv_Kmem U).2 ⟨h1, h2⟩
  refine ⟨⟨U, hUK⟩, ?_⟩
  apply ZMod.val_injective
  rw [f1_V_val]
  exact LC.cosetIdx_translation n t.val (ZMod.val_lt t)

theorem cv_v (n : ℕ) : ∃ v : KCoset n ≃ Vertex n, ∀ a : KElement,
    v (Quot.mk _ a) = PadicInt.toZModPow n (phi (a.val : Matrix (Fin 2) (Fin 2) ℚ_[2]) 0) := by
  let F : KCoset n → Vertex n := Quot.lift (f1_V n) (f1_resp n)
  have hF : Function.Bijective F := by
    constructor
    · intro p q
      induction p using Quot.ind with
      | mk a =>
        induction q using Quot.ind with
        | mk b => exact f1_inj n a b
    · intro t
      obtain ⟨a, ha⟩ := f1_surj n t
      exact ⟨Quot.mk _ a, ha⟩
  exact ⟨Equiv.ofBijective F hF, fun a => rfl⟩

end RamanujanLiftTower136.Tower.CV

namespace RamanujanLiftTower136.Tower.CV
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

lemma f3_unit_image (A : Set D) (hA : isOrder A) (R : Place) (u : (LocalD R)ˣ)
    (hu : localOrderUnit A R u) :
    (fun a => (u : LocalD R) * a) '' completed A R = completed A R := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a, ha, rfl⟩
    exact LC.completed_order_mul A hA R _ hu.1 a ha
  · intro y hy
    refine ⟨((u⁻¹ : (LocalD R)ˣ) : LocalD R) * y, LC.completed_order_mul A hA R _ hu.2 y hy, ?_⟩
    simp [← mul_assoc]

lemma f3_unit_of_images (n : ℕ) (R : Place) (a b : (LocalD R)ˣ)
    (h : (fun c => (a : LocalD R) * c) '' completed (levelOrder n) R =
      (fun c => (b : LocalD R) * c) '' completed (levelOrder n) R) :
    localOrderUnit (levelOrder n) R (a⁻¹ * b) := by
  have h1 := LC.one_mem_completed _ (levelOrder_isOrder n) R
  have hb : (b : LocalD R) ∈ (fun c => (a : LocalD R) * c) '' completed (levelOrder n) R := by
    rw [h]; exact ⟨1, h1, mul_one _⟩
  have ha : (a : LocalD R) ∈ (fun c => (b : LocalD R) * c) '' completed (levelOrder n) R := by
    rw [← h]; exact ⟨1, h1, mul_one _⟩
  obtain ⟨c, hc, hcb⟩ := hb
  obtain ⟨d, hd, hda⟩ := ha
  constructor
  · have : (((a⁻¹ * b : (LocalD R)ˣ)) : LocalD R) = c := by
      simp only [Units.val_mul, ← hcb, ← mul_assoc, Units.inv_mul, one_mul]
    rw [this]; exact hc
  · have : ((((a⁻¹ * b)⁻¹ : (LocalD R)ˣ)) : LocalD R) = d := by
      simp only [mul_inv_rev, inv_inv, Units.val_mul, ← hda, ← mul_assoc, Units.inv_mul, one_mul]
    rw [this]; exact hd

noncomputable def f3_L (n : ℕ) (g : Idele) (R : Place) : Set (LocalD R) :=
  (fun a => (g.val R : LocalD R) * a) '' completed (levelOrder n) R

lemma f3_L_full (n : ℕ) (g : Idele) (R : Place) : localFullLattice R (f3_L n g R) :=
  LC.localFull_mulLeft R (g.val R) _ (LC.completed_full _ (levelOrder_isOrder n).1 R)

lemma f3_L_finite (n : ℕ) (g : Idele) :
    {R : Place | f3_L n g R ≠ completed (orderLattice : Set D) R}.Finite := by
  have hQ : {R : Place | R.asIdeal = Q}.Finite := by
    apply Set.Subsingleton.finite
    intro R hR R' hR'
    exact HeightOneSpectrum.ext ((show R.asIdeal = Q from hR).trans (show R'.asIdeal = Q from hR').symm)
  refine (g.property.union hQ).subset ?_
  intro R hR
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  apply hR
  simp only [f3_L, completed_level_eq n R hc.2]
  exact f3_unit_image _ O_isOrder R _ hc.1

lemma f3_ideleIdeal_eq (n : ℕ) (g : Idele) :
    ideleIdeal n g = {x | ∀ R, localize R x ∈ f3_L n g R} := by
  ext x
  simp only [ideleIdeal, f3_L, Set.mem_ofPred_eq, Set.mem_image]
  refine forall_congr' fun R => ?_
  constructor
  · rintro ⟨a, ha, h⟩; exact ⟨a, ha, h.symm⟩
  · rintro ⟨a, ha, h⟩; exact ⟨a, ha, h.symm⟩

lemma f3_ideleIdeal_props (n : ℕ) (g : Idele) :
    fullLattice (ideleIdeal n g) ∧ (∀ R, completed (ideleIdeal n g) R = f3_L n g R) ∧
    (∀ B : Set D, fullLattice B → (∀ R, completed B R = f3_L n g R) → B = ideleIdeal n g) ∧
    rightIdeal (levelOrder n) (ideleIdeal n g) := by
  obtain ⟨hfull, hcomp, huniq, hright⟩ :=
    local_to_global_lattices_P (f3_L n g) (f3_L_full n g) (f3_L_finite n g)
  have hA := levelOrder_isOrder n
  rw [f3_ideleIdeal_eq]
  refine ⟨hfull, hcomp, huniq, hright _ hA fun R => ⟨f3_L_full n g R, ?_⟩⟩
  rintro y ⟨c, hc, rfl⟩ a ha
  exact ⟨c * a, LC.completed_order_mul _ hA R c hc a ha, by simp [mul_assoc]⟩

theorem cv_idele_completed (n : ℕ) (g : Idele) :
    locallyPrincipal (levelOrder n) (ideleIdeal n g) ∧
    ∀ R : Place, completed (ideleIdeal n g) R =
      (fun a => (g.val R : LocalD R) * a) '' completed (levelOrder n) R := by
  obtain ⟨-, hcomp, -, hright⟩ := f3_ideleIdeal_props n g
  exact ⟨⟨hright, fun R => ⟨g.val R, hcomp R⟩⟩, hcomp⟩

end RamanujanLiftTower136.Tower.CV

namespace RamanujanLiftTower136.Tower.CV
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

lemma f3_ideleIdeal_mem_classSet (n : ℕ) (g : Idele) :
    idealClass (ideleIdeal n g) ∈ classSet (levelOrder n) :=
  ⟨_, (cv_idele_completed n g).1, rfl⟩

lemma f3_ideleIdeal_rel (n : ℕ) (g h : Idele) (hgh : doubleRelation n g h) :
    ∃ x : Dˣ, ideleIdeal n h = (fun a => (x : D) * a) '' ideleIdeal n g := by
  obtain ⟨x, u, hu, hrel⟩ := hgh
  obtain ⟨hfg, hcg, -, -⟩ := f3_ideleIdeal_props n g
  obtain ⟨-, -, huniq, -⟩ := f3_ideleIdeal_props n h
  refine ⟨x, (huniq _ (LC.lc1_fullLattice_mulLeft x _ hfg) fun R => ?_).symm⟩
  rw [LC.completed_mulLeft, hcg R]
  simp only [f3_L]
  rw [Set.image_image, hrel R]
  conv_lhs => rw [← f3_unit_image _ (levelOrder_isOrder n) R (u.val R) (hu R)]
  rw [Set.image_image]
  exact Set.image_congr fun a _ => by simp only [mul_assoc]

noncomputable def f3_E (n : ℕ) : DoubleClass n → ClassSet (levelOrder n) :=
  Quot.lift (fun g => ⟨idealClass (ideleIdeal n g), f3_ideleIdeal_mem_classSet n g⟩)
    (fun g h hgh => by
      obtain ⟨x, hx⟩ := f3_ideleIdeal_rel n g h hgh
      apply Subtype.ext
      exact Quot.sound ⟨x, hx⟩)

lemma f3_E_mk (n : ℕ) (g : Idele) :
    f3_E n (Quot.mk _ g) = ⟨idealClass (ideleIdeal n g), f3_ideleIdeal_mem_classSet n g⟩ := rfl

lemma f3_E_injective (n : ℕ) : Function.Injective (f3_E n) := by
  intro p q hpq
  induction p using Quot.ind with | mk g => ?_
  induction q using Quot.ind with | mk h => ?_
  rw [f3_E_mk, f3_E_mk] at hpq
  have h1 : idealClass (ideleIdeal n g) = idealClass (ideleIdeal n h) := congrArg Subtype.val hpq
  have h2 : idealEquivalent (ideleIdeal n g) (ideleIdeal n h) :=
    (LC.lc_idealEquivalent_equivalence.eqvGen_iff).1 (Quot.eqvGen_exact h1)
  obtain ⟨z, hz⟩ := h2
  obtain ⟨-, hcg, -, -⟩ := f3_ideleIdeal_props n g
  obtain ⟨-, hch, -, -⟩ := f3_ideleIdeal_props n h

  have hloc : ∀ R, (fun c => ((LC.locU R z * g.val R : (LocalD R)ˣ) : LocalD R) * c) ''
      completed (levelOrder n) R =
      (fun c => (h.val R : LocalD R) * c) '' completed (levelOrder n) R := by
    intro R
    have := hch R
    rw [hz, LC.completed_mulLeft, hcg R] at this
    simp only [f3_L] at this
    rw [← this, Set.image_image]
    exact Set.image_congr fun a _ => by simp [LC.locU, mul_assoc]
  let uT : LocalUnitTuple := fun R => (LC.locU R z * g.val R)⁻¹ * h.val R
  have huU : ∀ R, localOrderUnit (levelOrder n) R (uT R) := fun R =>
    f3_unit_of_images n R _ _ (hloc R)
  have huO : ∀ R, localOrderUnit (orderLattice : Set D) R (uT R) := by
    intro R
    have hsub : completed (levelOrder n) R ⊆ completed (orderLattice : Set D) R :=
      closure_mono (Set.image_mono (levelOrder_sub_O n))
    exact ⟨hsub (huU R).1, hsub (huU R).2⟩
  let u : Idele := ⟨uT, by
    convert Set.finite_empty
    ext R
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact huO R⟩
  apply Quot.sound
  refine ⟨z, u, huU, fun R => ?_⟩
  show (h.val R : LocalD R) = localize R (z : D) * (g.val R : LocalD R) *
    (((LC.locU R z * g.val R)⁻¹ * h.val R : (LocalD R)ˣ) : LocalD R)
  have : localize R (z : D) * (g.val R : LocalD R) =
      ((LC.locU R z * g.val R : (LocalD R)ˣ) : LocalD R) := rfl
  rw [this, ← Units.val_mul, mul_inv_cancel_left]

lemma f3_E_surjective (n : ℕ) : Function.Surjective (f3_E n) := by
  rintro ⟨c, I, hI, rfl⟩
  choose x hx using hI.2
  let gT : LocalUnitTuple := fun R =>
    if completed I R = completed (levelOrder n) R then 1 else x R
  have hLg : ∀ R, (fun a => (gT R : LocalD R) * a) '' completed (levelOrder n) R = completed I R := by
    intro R
    simp only [gT]
    split_ifs with h
    · simp [h]
    · exact (hx R).symm
  have hfin : {R : Place | ¬ localOrderUnit (orderLattice : Set D) R (gT R)}.Finite := by
    have hQ : {R : Place | R.asIdeal = Q}.Finite := by
      apply Set.Subsingleton.finite
      intro R hR R' hR'
      exact HeightOneSpectrum.ext
        ((show R.asIdeal = Q from hR).trans (show R'.asIdeal = Q from hR').symm)
    refine ((LC.completed_finite I hI.1.1).union hQ).subset ?_
    intro R hR
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
    apply hR
    have hcl := completed_level_eq n R hc.2
    have : gT R = 1 := by
      simp only [gT]; rw [if_pos (hc.1.trans hcl.symm)]
    rw [this]
    exact ⟨by simpa using LC.one_mem_completed _ O_isOrder R,
      by simpa using LC.one_mem_completed _ O_isOrder R⟩
  let g : Idele := ⟨gT, hfin⟩
  refine ⟨Quot.mk _ g, ?_⟩
  rw [f3_E_mk]
  apply Subtype.ext
  show idealClass (ideleIdeal n g) = idealClass I
  obtain ⟨-, -, huniq, -⟩ := f3_ideleIdeal_props n g
  rw [huniq I hI.1.1 fun R => (hLg R).symm]

theorem cv_e (n : ℕ) : ∃ e : ClassSet (levelOrder n) ≃ DoubleClass n,
    ∀ (g : Idele) (c : ClassSet (levelOrder n)),
      c.val = idealClass (ideleIdeal n g) → e c = Quot.mk _ g := by
  refine ⟨(Equiv.ofBijective (f3_E n) ⟨f3_E_injective n, f3_E_surjective n⟩).symm, ?_⟩
  intro g c hc
  rw [Equiv.symm_apply_eq]
  show c = f3_E n (Quot.mk _ g)
  rw [f3_E_mk]
  exact Subtype.ext hc

end RamanujanLiftTower136.Tower.CV

namespace RamanujanLiftTower136.Tower.CV
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

lemma f3_localSplitting_eq {R : Place} (hR : R.asIdeal = Q) (x : LocalD R) :
    localSplitting R x = e1 hR x := by
  have h : ∃ e : LocalD R ≃+* Matrix (Fin 2) (Fin 2) ℚ_[2], ∀ x, e (localize R x) = psi x :=
    ⟨e1 hR, e1_localize hR⟩
  unfold localSplitting
  rw [dif_pos h]
  exact splitting_unique hR h.choose h.choose_spec x

lemma f3_localSplitting_tUnit {R : Place} (hR : R.asIdeal = Q) (k : ℕ) :
    localSplitting R ((LC.tUnit hR k : (LocalD R)ˣ) : LocalD R) = translation k := by
  rw [f3_localSplitting_eq hR]
  show e1 hR ((e1 hR).symm (translation k)) = translation k
  exact (e1 hR).apply_symm_apply _

noncomputable def f3_vertexTuple (n : ℕ) (t : Vertex n) : LocalUnitTuple := fun R =>
  if hR : R.asIdeal = Q then LC.tUnit hR t.val else 1

noncomputable def f3_vertexIdele (n : ℕ) (t : Vertex n) : Idele :=
  ⟨f3_vertexTuple n t, by
    have key : ∀ S : Place, S ∈ {R : Place | ¬localOrderUnit (orderLattice : Set D) R
        (f3_vertexTuple n t R)} → S.asIdeal = Q := by
      intro S hS
      by_contra hne
      apply hS
      simp only [f3_vertexTuple, dif_neg hne]
      exact ⟨by simpa using LC.one_mem_completed _ O_isOrder S,
        by simpa using LC.one_mem_completed _ O_isOrder S⟩
    apply Set.Subsingleton.finite
    intro R hR R' hR'
    exact HeightOneSpectrum.ext ((key R hR).trans (key R' hR').symm)⟩

theorem cv_rep (n : ℕ) (t : Vertex n) :
    ∃ g : Idele, representsVertex n t g ∧ idealClass (ideleIdeal n g) = vertexClass n t := by
  refine ⟨f3_vertexIdele n t, ⟨fun R hR => ?_, fun R hR => ?_⟩, ?_⟩
  · show f3_vertexTuple n t R = 1
    simp only [f3_vertexTuple, dif_neg hR]
  · show localSplitting R (f3_vertexTuple n t R : LocalD R) = translation t.val
    simp only [f3_vertexTuple, dif_pos hR]
    exact f3_localSplitting_tUnit hR t.val
  · unfold vertexClass
    congr 1
    rw [f3_ideleIdeal_eq, LC.coord_eq]
    ext x
    simp only [Set.mem_ofPred_eq]
    refine forall_congr' fun R => ?_
    have : f3_L n (f3_vertexIdele n t) R = LC.Lrel n t.val R := by
      unfold f3_L LC.Lrel
      show (fun a => (f3_vertexTuple n t R : LocalD R) * a) '' completed (levelOrder n) R = _
      unfold f3_vertexTuple
      split_ifs with hR
      · rfl
      · simp
    rw [this]

end RamanujanLiftTower136.Tower.CV



namespace RamanujanLiftTower136.Tower.CV
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

lemma f2_localSplitting_eq {R : Place} (hR : R.asIdeal = Q) (x : LocalD R) :
    localSplitting R x = e1 hR x := by
  have h : ∃ e : LocalD R ≃+* Matrix (Fin 2) (Fin 2) ℚ_[2], ∀ x, e (localize R x) = psi x :=
    ⟨e1 hR, e1_localize hR⟩
  unfold localSplitting
  rw [dif_pos h]
  exact splitting_unique hR h.choose h.choose_spec x

lemma f2_place_eq {R R' : Place} (hR : R.asIdeal = Q) (hR' : R'.asIdeal = Q) : R = R' :=
  HeightOneSpectrum.ext (hR.trans hR'.symm)

lemma f2_mem_completed_iff {R : Place} (hR : R.asIdeal = Q) (n : ℕ) (x : LocalD R) :
    x ∈ completed (levelOrder n) R ↔ e1 hR x ∈ LamN n := by
  rw [← e1_image_level hR n]
  constructor
  · intro hx; exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩; rwa [← (e1 hR).injective hyx]

lemma f2_completed_off {R : Place} (hR : R.asIdeal ≠ Q) (n : ℕ) :
    completed (levelOrder n) R = completed (levelOrder 0) R := by
  rw [completed_level_eq n R hR, completed_level_eq 0 R hR]

def f2_mkIdele (n : ℕ) (u : LocalUnitTuple) (hu : ∀ R, localOrderUnit (levelOrder n) R (u R)) :
    Idele :=
  ⟨u, by
    have : {R | ¬localOrderUnit (orderLattice : Set D) R (u R)} = ∅ := by
      ext R
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      have hm : completed (levelOrder n) R ⊆ completed (orderLattice : Set D) R :=
        closure_mono (Set.image_mono (levelOrder_sub_O n))
      exact ⟨hm (hu R).1, hm (hu R).2⟩
    rw [this]; exact Set.finite_empty⟩

lemma f2_mkIdele_mem (n : ℕ) (u : LocalUnitTuple) (hu : ∀ R, localOrderUnit (levelOrder n) R (u R)) :
    f2_mkIdele n u hu ∈ U n := hu

lemma f2_unitK {R : Place} (hR : R.asIdeal = Q) (x : (LocalD R)ˣ)
    (hx : localOrderUnit (levelOrder 0) R x) :
    Units.map (e1 hR).toMonoidHom x ∈ K := by
  rw [cv_Kmem]
  constructor
  · exact (f2_mem_completed_iff hR 0 _).1 hx.1
  · rw [← map_inv]
    exact (f2_mem_completed_iff hR 0 _).1 hx.2

noncomputable def f2_kOf (R0 : Place) (hR0 : R0.asIdeal = Q) (g : UZero) : KElement :=
  ⟨Units.map (e1 hR0).toMonoidHom (g.val.val R0), f2_unitK hR0 _ (g.2 R0)⟩

lemma f2_kOf_coe (R0 : Place) (hR0 : R0.asIdeal = Q) (g : UZero) :
    ((f2_kOf R0 hR0 g).val : Matrix (Fin 2) (Fin 2) ℚ_[2]) = e1 hR0 (g.val.val R0 : LocalD R0) := by
  simp [f2_kOf]

theorem cv_ksplit (g : UZero) : ∃ a : KElement, ∀ R : Place, R.asIdeal = Q →
    localSplitting R (g.val.val R : LocalD R) = (a.val : Matrix (Fin 2) (Fin 2) ℚ_[2]) := by
  obtain ⟨R0, hR0⟩ := exists_placeQ
  refine ⟨f2_kOf R0 hR0 g, fun R hR => ?_⟩
  obtain rfl := f2_place_eq hR hR0
  rw [f2_kOf_coe, f2_localSplitting_eq hR]

end RamanujanLiftTower136.Tower.CV

namespace RamanujanLiftTower136.Tower.CV
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

lemma f2_K_one : (1 : (Matrix (Fin 2) (Fin 2) ℚ_[2])ˣ) ∈ K := by
  rw [cv_Kmem]; simp only [inv_one, Units.val_one]; exact ⟨LC.one_mem_lamN 0, LC.one_mem_lamN 0⟩

lemma f2_K_inv {a : (Matrix (Fin 2) (Fin 2) ℚ_[2])ˣ} (ha : a ∈ K) : a⁻¹ ∈ K := by
  rw [cv_Kmem] at ha ⊢; rw [inv_inv]; exact ⟨ha.2, ha.1⟩

lemma f2_K_mul {a b : (Matrix (Fin 2) (Fin 2) ℚ_[2])ˣ} (ha : a ∈ K) (hb : b ∈ K) : a * b ∈ K := by
  rw [cv_Kmem] at ha hb ⊢
  rw [mul_inv_rev, Units.val_mul, Units.val_mul]
  exact ⟨LC.lamN_mul 0 ha.1 hb.1, LC.lamN_mul 0 hb.2 ha.2⟩

lemma f2_KLevel_iff (n : ℕ) (u : KElement) : u ∈ KLevel n ↔
    ((u.val : (Matrix (Fin 2) (Fin 2) ℚ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℚ_[2]) ∈ LamN n ∧
    ((u.val⁻¹ : (Matrix (Fin 2) (Fin 2) ℚ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℚ_[2]) ∈ LamN n := by
  unfold KLevel; rw [Set.mem_ofPred_eq, LC.dyadicOrder_eq_LamN]

lemma f2_kCoset_equiv (n : ℕ) : Equivalence (kCosetRelation n) where
  refl g := ⟨⟨1, f2_K_one⟩, (f2_KLevel_iff n _).2 (by
    simp only [inv_one, Units.val_one]; exact ⟨LC.one_mem_lamN n, LC.one_mem_lamN n⟩), by simp⟩
  symm := by
    rintro g h ⟨u, hu, huv⟩
    rw [f2_KLevel_iff] at hu
    refine ⟨⟨u.val⁻¹, f2_K_inv u.2⟩, (f2_KLevel_iff n _).2 ?_, ?_⟩
    · simp only [inv_inv]; exact ⟨hu.2, hu.1⟩
    · simp only; rw [huv, mul_assoc, mul_inv_cancel, mul_one]
  trans := by
    rintro g h k ⟨u, hu, huv⟩ ⟨v, hv, hvw⟩
    rw [f2_KLevel_iff] at hu hv
    refine ⟨⟨u.val * v.val, f2_K_mul u.2 v.2⟩, (f2_KLevel_iff n _).2 ?_, ?_⟩
    · simp only [mul_inv_rev, Units.val_mul]
      exact ⟨LC.lamN_mul n hu.1 hv.1, LC.lamN_mul n hv.2 hu.2⟩
    · simp only; rw [hvw, huv, mul_assoc]

lemma f2_localOrderUnit_Q {R : Place} (hR : R.asIdeal = Q) (n : ℕ) (x : (LocalD R)ˣ) :
    localOrderUnit (levelOrder n) R x ↔
      e1 hR (x : LocalD R) ∈ LamN n ∧ e1 hR ((x⁻¹ : (LocalD R)ˣ) : LocalD R) ∈ LamN n := by
  unfold localOrderUnit
  rw [f2_mem_completed_iff hR, f2_mem_completed_iff hR]

lemma f2_wd (n : ℕ) (R0 : Place) (hR0 : R0.asIdeal = Q) (g h : UZero)
    (hgh : uCosetRelation n g h) :
    (Quot.mk _ (f2_kOf R0 hR0 g) : KCoset n) = Quot.mk _ (f2_kOf R0 hR0 h) := by
  obtain ⟨u, huU, hrel⟩ := hgh
  have hu := (f2_localOrderUnit_Q hR0 n _).1 (huU R0)
  have hu0 : localOrderUnit (levelOrder 0) R0 (u.val R0) :=
    (f2_localOrderUnit_Q hR0 0 _).2 ⟨LC.lamN_mono n hu.1, LC.lamN_mono n hu.2⟩
  apply Quot.sound
  refine ⟨⟨Units.map (e1 hR0).toMonoidHom (u.val R0), f2_unitK hR0 _ hu0⟩, ?_, ?_⟩
  · rw [f2_KLevel_iff]
    refine ⟨hu.1, ?_⟩
    rw [← map_inv]; exact hu.2
  · apply Units.ext
    show e1 hR0 (h.val.val R0 : LocalD R0) = e1 hR0 (g.val.val R0 : LocalD R0) * e1 hR0 _
    rw [hrel R0, map_mul]

lemma f2_inj (n : ℕ) (R0 : Place) (hR0 : R0.asIdeal = Q) (g h : UZero)
    (hgh : (Quot.mk _ (f2_kOf R0 hR0 g) : KCoset n) = Quot.mk _ (f2_kOf R0 hR0 h)) :
    (Quot.mk _ g : UCoset n) = Quot.mk _ h := by
  have hr := ((f2_kCoset_equiv n).eqvGen_iff).1 (Quot.eqvGen_exact hgh)
  obtain ⟨w, hw, hwe⟩ := hr
  let u : LocalUnitTuple := fun R => (g.val.val R)⁻¹ * h.val.val R
  have hwu : w.val = Units.map (e1 hR0).toMonoidHom (u R0) := by
    rw [eq_inv_mul_of_mul_eq hwe.symm]
    simp only [u, map_mul, map_inv]; rfl
  have hu : ∀ R, localOrderUnit (levelOrder n) R (u R) := by
    intro R
    by_cases hR : R.asIdeal = Q
    · obtain rfl := f2_place_eq hR hR0
      rw [f2_KLevel_iff, hwu, ← map_inv] at hw
      exact (f2_localOrderUnit_Q hR n _).2 hw
    · unfold localOrderUnit
      rw [f2_completed_off hR]
      have hA := levelOrder_isOrder 0
      refine ⟨?_, ?_⟩
      · simp only [u, Units.val_mul]
        exact LC.completed_order_mul _ hA R _ (g.2 R).2 _ (h.2 R).1
      · simp only [u, mul_inv_rev, inv_inv, Units.val_mul]
        exact LC.completed_order_mul _ hA R _ (h.2 R).2 _ (g.2 R).1
  apply Quot.sound
  refine ⟨f2_mkIdele n u hu, f2_mkIdele_mem n u hu, fun R => ?_⟩
  show (h.val.val R : LocalD R) = (g.val.val R : LocalD R) * ((u R : (LocalD R)ˣ) : LocalD R)
  simp only [u, ← Units.val_mul, mul_inv_cancel_left]

noncomputable def f2_liftK (a : KElement) : LocalUnitTuple := fun R =>
  if hR : R.asIdeal = Q then Units.map (e1 hR).symm.toMonoidHom a.val else 1

lemma f2_liftK_mem (a : KElement) : ∀ R, localOrderUnit (levelOrder 0) R (f2_liftK a R) := by
  intro R
  have hK := (cv_Kmem _).1 a.2
  by_cases hR : R.asIdeal = Q
  · rw [f2_localOrderUnit_Q hR]
    simp only [f2_liftK, dif_pos hR]
    rw [← map_inv]
    exact ⟨(e1 hR).apply_symm_apply _ ▸ hK.1, (e1 hR).apply_symm_apply _ ▸ hK.2⟩
  · simp only [f2_liftK, dif_neg hR]
    unfold localOrderUnit
    rw [inv_one, Units.val_one]
    exact ⟨LC.one_mem_completed _ (levelOrder_isOrder 0) R,
      LC.one_mem_completed _ (levelOrder_isOrder 0) R⟩

lemma f2_surj (R0 : Place) (hR0 : R0.asIdeal = Q) (a : KElement) :
    ∃ g : UZero, f2_kOf R0 hR0 g = a := by
  refine ⟨⟨f2_mkIdele 0 (f2_liftK a) (f2_liftK_mem a), f2_mkIdele_mem 0 _ _⟩, ?_⟩
  apply Subtype.ext; apply Units.ext
  rw [f2_kOf_coe]
  show e1 hR0 ((f2_liftK a R0 : (LocalD R0)ˣ) : LocalD R0) = _
  simp only [f2_liftK, dif_pos hR0]
  exact (e1 hR0).apply_symm_apply _

theorem cv_k (n : ℕ) : ∃ k : UCoset n ≃ KCoset n, ∀ (g : UZero) (a : KElement),
    (∀ R : Place, R.asIdeal = Q →
      localSplitting R (g.val.val R : LocalD R) = (a.val : Matrix (Fin 2) (Fin 2) ℚ_[2])) →
    k (Quot.mk _ g) = Quot.mk _ a := by
  obtain ⟨R0, hR0⟩ := exists_placeQ
  let f : UCoset n → KCoset n :=
    Quot.lift (fun g => Quot.mk _ (f2_kOf R0 hR0 g)) (f2_wd n R0 hR0)
  have hinj : Function.Injective f := by
    intro x y
    induction x using Quot.ind with | mk g => ?_
    induction y using Quot.ind with | mk h => ?_
    exact f2_inj n R0 hR0 g h
  have hsurj : Function.Surjective f := by
    intro y
    induction y using Quot.ind with | mk a => ?_
    obtain ⟨g, hg⟩ := f2_surj R0 hR0 a
    exact ⟨Quot.mk _ g, by rw [← hg]⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun g a hga => ?_⟩
  show Quot.mk _ (f2_kOf R0 hR0 g) = Quot.mk _ a
  congr 1
  apply Subtype.ext; apply Units.ext
  rw [f2_kOf_coe, ← f2_localSplitting_eq hR0]
  exact hga R0 hR0

end RamanujanLiftTower136.Tower.CV

namespace RamanujanLiftTower136.Tower.CV
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

theorem cv_vertex (n : ℕ) (g : UZero) (a : KElement)
    (ha : ∀ R : Place, R.asIdeal = Q →
      localSplitting R (g.val.val R : LocalD R) = (a.val : Matrix (Fin 2) (Fin 2) ℚ_[2])) :
    idealClass (ideleIdeal n g.val) =
      vertexClass n (PadicInt.toZModPow n (phi (a.val : Matrix (Fin 2) (Fin 2) ℚ_[2]) 0)) := by
  obtain ⟨R0, hR0⟩ := exists_placeQ
  set t : Vertex n := PadicInt.toZModPow n (phi (a.val : Matrix (Fin 2) (Fin 2) ℚ_[2]) 0) with ht
  have hK := (cv_Kmem _).1 a.2
  obtain ⟨hlp, hcomp⟩ := cv_idele_completed n g.val
  have hea : ∀ R (hR : R.asIdeal = Q),
      e1 hR (g.val.val R : LocalD R) = (a.val : Matrix (Fin 2) (Fin 2) ℚ_[2]) := fun R hR => by
    rw [← f2_localSplitting_eq hR]; exact ha R hR
  have himgQ : ∀ R (hR : R.asIdeal = Q), e1 hR '' completed (ideleIdeal n g.val) R =
      (fun b => (a.val : Matrix (Fin 2) (Fin 2) ℚ_[2]) * b) '' LamN n := by
    intro R hR
    rw [hcomp R, Set.image_image, ← e1_image_level hR n, Set.image_image]
    apply Set.image_congr
    intro b _
    simp only [map_mul, hea R hR]
  have hnorm : LC.normalized n (ideleIdeal n g.val) := by
    refine ⟨hlp, fun R hR => ?_, fun R hR => ⟨_, hK.1, _, hK.2, Units.mul_inv _, himgQ R hR⟩⟩
    rw [hcomp R, f2_completed_off hR n]
    have hA := levelOrder_isOrder 0
    apply Set.Subset.antisymm
    · rintro _ ⟨b, hb, rfl⟩
      exact LC.completed_order_mul _ hA R _ (g.2 R).1 _ hb
    · intro c hc
      refine ⟨(((g.val.val R)⁻¹ : (LocalD R)ˣ) : LocalD R) * c,
        LC.completed_order_mul _ hA R _ (g.2 R).2 _ hc, ?_⟩
      simp only
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  obtain ⟨hJn, hJimg⟩ := LC.coord_normalized n t
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  have heq : ideleIdeal n g.val = coordinateIdeal n t := by
    apply LC.unique_of_Q n _ _ hnorm hJn R0 hR0
    rw [himgQ R0 hR0, hJimg R0 hR0]
    obtain ⟨h1, h2, h3⟩ := LC.translation_mem t.val
    rw [LC.coset_eq_iff n _ _ _ _ hK.1 hK.2 (Units.mul_inv _) h1 h2 h3,
      LC.cosetIdx_translation n t.val (ZMod.val_lt t),
      cv_cosetIdx_phi n _ _ hK.1 hK.2 (Units.mul_inv _)]
  rw [heq]; rfl

end RamanujanLiftTower136.Tower.CV

namespace RamanujanLiftTower136.Tower.CV
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

lemma f4_translation_add (a b : ℕ) : translation a * translation b = translation (a + b) := by
  unfold translation
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma f4_translationInv (k : ℕ) : LC.translationInv k * translation k = 1 :=
  mul_eq_one_comm.1 (LC.translation_mem k).2.2

lemma f4_translation_pow_mem (n q : ℕ) :
    translation (2^n * q) ∈ LamN n ∧ LC.translationInv (2^n * q) ∈ LamN n := by
  have hq := LC.norm_natCast_le q
  have h2 : ‖(2 : ℚ_[2])‖ = 1/2 := norm_two_Q2K
  have hkey : ‖2 * ((2^n * q : ℕ) : ℚ_[2])‖ ≤ (1/2 : ℝ)^(n+1) := by
    push_cast
    rw [norm_mul, norm_mul, norm_pow, h2]
    calc (1/2 : ℝ) * ((1/2)^n * ‖(q : ℚ_[2])‖) ≤ (1/2) * ((1/2)^n * 1) := by gcongr
      _ = (1/2)^(n+1) := by ring
  have hle : (1/2 : ℝ)^(n+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hk0 : ‖(2 : ℚ_[2])‖ * (‖(2 : ℚ_[2])‖ ^ n * ‖(q : ℚ_[2])‖) ≤ (1/2 : ℝ)^(n+1) := by
    simpa [norm_mul, norm_pow] using hkey
  refine ⟨⟨fun i j => ?_, ?_, ?_⟩, ⟨fun i j => ?_, ?_, ?_⟩⟩
  all_goals (try fin_cases i) <;> (try fin_cases j) <;>
    simp [translation, LC.translationInv, norm_mul, norm_pow, _root_.norm_neg] <;>
    first | exact hk0 | exact hk0.trans hle | (rw [one_div, inv_pow] at hk0; exact hk0) | norm_num

lemma f4_lamN_succ (n : ℕ) {a : Matrix (Fin 2) (Fin 2) ℚ_[2]} (ha : a ∈ LamN (n+1)) : a ∈ LamN n := by
  obtain ⟨h1, h2, h3⟩ := ha
  refine ⟨h1, h2.trans ?_, h3⟩
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

lemma f4_red_val (n : ℕ) (t : Vertex (n+1)) :
    t.val = (reduction n t).val + 2^n * (t.val / 2^n) := by
  unfold reduction
  rw [ZMod.val_natCast]
  exact (Nat.mod_add_div _ _).symm

lemma f4_translation_split (n : ℕ) (t : Vertex (n+1)) :
    translation t.val = translation (reduction n t).val * translation (2^n * (t.val / 2^n)) := by
  rw [f4_translation_add, ← f4_red_val]

lemma f4_prod_mem (C A : Set D) (R : Place) :
    ∀ x ∈ completed C R, ∀ y ∈ completed A R, x * y ∈ completed (idealProduct C A) R := by
  intro x hx y hy
  refine map_mem_closure₂ (f := fun a b : LocalD R => a * b) (LC.lch_mul2 R) hx hy ?_
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact ⟨a * b, Submodule.subset_span ⟨a, ha, b, hb, rfl⟩, localize_mul R a b⟩

lemma f4_prod_sub (n : ℕ) (t : Vertex (n+1)) :
    idealProduct (coordinateIdeal (n+1) t) (levelOrder n) ⊆ coordinateIdeal n (reduction n t) := by
  obtain ⟨LJ, hLJ, -, -⟩ := (LC.coord_normalized n (reduction n t)).1.1.1.1
  unfold idealProduct
  rw [← hLJ]
  apply Submodule.span_le.2
  rintro _ ⟨c, hc, a, ha, rfl⟩
  rw [SetLike.mem_coe, ← SetLike.mem_coe, hLJ]
  obtain ⟨hc1, b, hb, hpsi⟩ := hc
  refine ⟨fun R hR => ?_, ?_⟩
  · rw [localize_mul]
    have h1 := hc1 R hR
    have h2 : localize R a ∈ completed (levelOrder n) R := subset_closure ⟨a, ha, rfl⟩
    rw [← completed_level_eq n R hR] at h1 ⊢
    exact LC.completed_order_mul _ (levelOrder_isOrder n) R _ h1 _ h2
  · have hpa : psi a ∈ LamN n := (mem_level_iff n a ha.1).1 ha
    have hbn : b ∈ LamN n := f4_lamN_succ n (LC.dyadicOrder_eq_LamN (n+1) ▸ hb)
    refine ⟨translation (2^n * (t.val / 2^n)) * b * psi a, ?_, ?_⟩
    · rw [LC.dyadicOrder_eq_LamN]
      exact LC.lamN_mul n (LC.lamN_mul n (f4_translation_pow_mem n _).1 hbn) hpa
    · rw [psi_mul, hpsi, f4_translation_split n t]
      simp only [mul_assoc]

lemma f4_prod_full (n : ℕ) (t : Vertex (n+1)) :
    fullLattice (idealProduct (coordinateIdeal (n+1) t) (levelOrder n)) := by
  obtain ⟨LJ, hLJ, hfg, -⟩ := (LC.coord_normalized n (reduction n t)).1.1.1.1
  obtain ⟨-, -, -, hspanC⟩ := (LC.coord_normalized (n+1) t).1.1.1.1
  refine ⟨Submodule.span OF {z | ∃ x ∈ coordinateIdeal (n+1) t, ∃ a ∈ levelOrder n, z = x*a},
    rfl, Submodule.FG.of_le hfg ?_, ?_⟩
  · intro x hx
    have := f4_prod_sub n t hx
    rw [← hLJ] at this; exact this
  · rw [eq_top_iff, ← hspanC]
    apply Submodule.span_mono
    intro x hx
    exact Submodule.subset_span ⟨x, hx, 1, (levelOrder_isOrder n).2.1, (mul_one x).symm⟩

lemma f4_prod_eq (n : ℕ) (t : Vertex (n+1)) :
    idealProduct (coordinateIdeal (n+1) t) (levelOrder n) = coordinateIdeal n (reduction n t) := by
  apply Set.Subset.antisymm (f4_prod_sub n t)
  intro y hy
  apply LC.mem_of_local _ (f4_prod_full n t)
  intro R
  have hyR : localize R y ∈ completed (coordinateIdeal n (reduction n t)) R :=
    subset_closure ⟨y, hy, rfl⟩
  by_cases hR : R.asIdeal = Q
  · have hJ := (LC.coord_normalized n (reduction n t)).2 R hR
    have hC := (LC.coord_normalized (n+1) t).2 R hR
    have h1 : e1 hR (localize R y) ∈ (fun a => translation (reduction n t).val * a) '' LamN n := by
      rw [← hJ]; exact ⟨_, hyR, rfl⟩
    obtain ⟨a, ha, hea⟩ := h1
    set k := 2^n * (t.val / 2^n)
    have hb : LC.translationInv k * a ∈ LamN n :=
      LC.lamN_mul n (f4_translation_pow_mem n _).2 ha
    have htC : translation t.val ∈ e1 hR '' completed (coordinateIdeal (n+1) t) R := by
      rw [hC]; exact ⟨1, LC.one_mem_lamN (n+1), mul_one _⟩
    obtain ⟨c, hc, hce⟩ := htC
    rw [← e1_image_level hR n] at hb
    obtain ⟨d, hd, hde⟩ := hb
    have : localize R y = c * d := by
      apply (e1 hR).injective
      rw [map_mul, hce, hde, ← hea, f4_translation_split n t, mul_assoc,
        ← mul_assoc (translation k), (LC.translation_mem k).2.2, one_mul]
    rw [this]
    exact f4_prod_mem _ _ R c hc d hd
  · have hJ := (LC.coord_normalized n (reduction n t)).1.2.1 R hR
    have hC := (LC.coord_normalized (n+1) t).1.2.1 R hR
    rw [hJ] at hyR
    have h1 : (1 : LocalD R) ∈ completed (coordinateIdeal (n+1) t) R := by
      rw [hC]; exact LC.one_mem_completed _ (levelOrder_isOrder (n+1)) R
    have := f4_prod_mem _ _ R 1 h1 _ hyR
    rwa [one_mul] at this

theorem cv_prod (n : ℕ) (t : Vertex (n+1)) :
    idealClass (idealProduct (coordinateIdeal (n+1) t) (levelOrder n)) =
      vertexClass n (reduction n t) := by
  rw [f4_prod_eq]; rfl

end RamanujanLiftTower136.Tower.CV

namespace RamanujanLiftTower136.Tower.CV
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

lemma f4_level_sub (n : ℕ) : levelOrder n ⊆ levelOrder 0 := fun x hx =>
  (mem_level_iff 0 x hx.1).2 (LC.lamN_mono n ((mem_level_iff n x hx.1).1 hx))

lemma f4_completed_level_sub (n : ℕ) (R : Place) :
    completed (levelOrder n) R ⊆ completed (levelOrder 0) R :=
  closure_mono (Set.image_mono (f4_level_sub n))

lemma f4_completed_O (n : ℕ) (R : Place) :
    completed (levelOrder n) R ⊆ completed (orderLattice : Set D) R :=
  closure_mono (Set.image_mono (levelOrder_sub_O n))

noncomputable def f4_mk (n : ℕ) (w : LocalUnitTuple) (hw : ∀ R, localOrderUnit (levelOrder n) R (w R)) :
    Idele :=
  ⟨w, by
    convert Set.finite_empty
    ext R
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact ⟨f4_completed_O n R (hw R).1, f4_completed_O n R (hw R).2⟩⟩

@[simp] lemma f4_mk_val (n : ℕ) (w : LocalUnitTuple) (hw : ∀ R, localOrderUnit (levelOrder n) R (w R)) :
    (f4_mk n w hw).val = w := rfl

lemma f4_mk_mem (n : ℕ) (w : LocalUnitTuple) (hw : ∀ R, localOrderUnit (levelOrder n) R (w R)) :
    f4_mk n w hw ∈ U n := fun R => hw R

lemma f4_lou_mul (n : ℕ) (R : Place) (x y : (LocalD R)ˣ) (hx : localOrderUnit (levelOrder n) R x)
    (hy : localOrderUnit (levelOrder n) R y) : localOrderUnit (levelOrder n) R (x * y) := by
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul]; exact LC.completed_order_mul _ (levelOrder_isOrder n) R _ hx.1 _ hy.1
  · rw [mul_inv_rev, Units.val_mul]; exact LC.completed_order_mul _ (levelOrder_isOrder n) R _ hy.2 _ hx.2

lemma f4_lou_inv (n : ℕ) (R : Place) (x : (LocalD R)ˣ) (hx : localOrderUnit (levelOrder n) R x) :
    localOrderUnit (levelOrder n) R x⁻¹ := ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

lemma f4_lou_one (n : ℕ) (R : Place) : localOrderUnit (levelOrder n) R 1 := by
  have h1 := LC.one_mem_completed _ (levelOrder_isOrder n) R
  exact ⟨by simpa using h1, by simpa using h1⟩

noncomputable def f4_one (n : ℕ) : Idele := f4_mk n (fun _ => 1) (fun R => f4_lou_one n R)

lemma f4_equiv (n : ℕ) : Equivalence (doubleRelation n) where
  refl g := ⟨1, f4_one n, f4_mk_mem _ _ _, fun R => by simp [f4_one, localize_one]⟩
  symm := by
    rintro g h ⟨x, u, hu, hR⟩
    refine ⟨x⁻¹, f4_mk n (fun R => (u.val R)⁻¹) (fun R => f4_lou_inv n R _ (hu R)),
      f4_mk_mem _ _ _, fun R => ?_⟩
    have h1 : localize R ((x⁻¹ : Dˣ) : D) * localize R (x : D) = 1 := by
      rw [← localize_mul, Units.inv_mul, localize_one]
    simp only [f4_mk_val]
    rw [hR R]
    simp only [← mul_assoc, h1, one_mul, Units.mul_inv_cancel_right]
  trans := by
    rintro g h k ⟨x, u, hu, hR⟩ ⟨y, v, hv, hR'⟩
    refine ⟨y * x, f4_mk n (fun R => u.val R * v.val R) (fun R => f4_lou_mul n R _ _ (hu R) (hv R)),
      f4_mk_mem _ _ _, fun R => ?_⟩
    simp only [f4_mk_val]
    rw [hR' R, hR R, Units.val_mul, localize_mul, Units.val_mul]
    simp only [mul_assoc]

noncomputable def f4_iota (n : ℕ) : UCoset n → DoubleClass n :=
  Quot.lift (fun g : UZero => (Quot.mk _ g.val : DoubleClass n)) (by
    rintro g h ⟨u, hu, hR⟩
    exact Quot.sound ⟨1, u, hu, fun R => by rw [hR R]; simp [localize_one]⟩)

lemma f4_iota_surj (n : ℕ) (hcl : Nat.card (ClassSet (levelOrder 0)) = 1) :
    Function.Surjective (f4_iota n) := by
  rintro ⟨g⟩
  obtain ⟨hlp, hcomp⟩ := cv_idele_completed 0 g
  obtain ⟨z, hz⟩ := LC.lc_class_one_principal _ (levelOrder_isOrder 0) hcl _ hlp
  have key : ∀ R, (fun a => (g.val R : LocalD R) * a) '' completed (levelOrder 0) R =
      (fun a => localize R (z : D) * a) '' completed (levelOrder 0) R := by
    intro R; rw [← hcomp R, hz, LC.completed_mulLeft]
  have hzi : ∀ R : Place, localize R ((z⁻¹ : Dˣ) : D) * localize R (z : D) = 1 := fun R => by
    rw [← localize_mul, Units.inv_mul, localize_one]
  have hw : ∀ R, localOrderUnit (levelOrder 0) R ((LC.locU R z)⁻¹ * g.val R) := by
    intro R
    have h1 := LC.one_mem_completed _ (levelOrder_isOrder 0) R
    have hg : (g.val R : LocalD R) * 1 ∈
        (fun a => localize R (z : D) * a) '' completed (levelOrder 0) R := by
      rw [← key]; exact ⟨1, h1, rfl⟩
    obtain ⟨c, hc, hce⟩ := hg
    have hzm : localize R (z : D) * 1 ∈
        (fun a => (g.val R : LocalD R) * a) '' completed (levelOrder 0) R := by
      rw [key]; exact ⟨1, h1, rfl⟩
    obtain ⟨d, hd, hde⟩ := hzm
    simp only [mul_one] at hce hde
    constructor
    · have : (((LC.locU R z)⁻¹ * g.val R : (LocalD R)ˣ) : LocalD R) = c := by
        rw [Units.val_mul]
        show localize R ((z⁻¹ : Dˣ) : D) * (g.val R : LocalD R) = c
        rw [← hce, ← mul_assoc, hzi R, one_mul]
      rw [this]; exact hc
    · have : ((((LC.locU R z)⁻¹ * g.val R)⁻¹ : (LocalD R)ˣ) : LocalD R) = d := by
        rw [mul_inv_rev, inv_inv, Units.val_mul]
        show (((g.val R)⁻¹ : (LocalD R)ˣ) : LocalD R) * localize R (z : D) = d
        rw [← hde, ← mul_assoc, Units.inv_mul, one_mul]
      rw [this]; exact hd
  let g0 : UZero := ⟨f4_mk 0 _ hw, f4_mk_mem _ _ hw⟩
  refine ⟨Quot.mk _ g0, ?_⟩
  show (Quot.mk _ g0.val : DoubleClass n) = Quot.mk _ g
  apply Quot.sound
  refine ⟨z, f4_one n, f4_mk_mem _ _ _, fun R => ?_⟩
  simp only [g0, f4_one, f4_mk_val, Units.val_one, mul_one, Units.val_mul]
  show (g.val R : LocalD R) = localize R (z : D) * (localize R ((z⁻¹ : Dˣ) : D) * (g.val R : LocalD R))
  rw [← mul_assoc, ← localize_mul, Units.mul_inv, localize_one, one_mul]

lemma f4_scalar_mem (n : ℕ) (a : OF) : scalar (algebraMap OF F a) ∈ levelOrder n := by
  obtain ⟨L, hL, -, -⟩ := (levelOrder_isOrder n).1
  have h1 : (1 : D) ∈ L := by rw [← SetLike.mem_coe, hL]; exact (levelOrder_isOrder n).2.1
  have : scalar (algebraMap OF F a) = a • (1 : D) := by
    rw [smul_OF_D'', scalar, Algebra.algebraMap_eq_smul_one]
  rw [this, ← hL]; exact L.smul_mem a h1

lemma f4_localize_scalar_comm (R : Place) (c : F) (y : LocalD R) :
    localize R (scalar c) * y = y * localize R (scalar c) := by
  have : localize R (scalar c) = algebraMap (LocalField R) (LocalD R) (algebraMap F (LocalField R) c) := by
    ext <;> simp [localize, scalar]
  rw [this, Algebra.commutes]

lemma f4_iota_inj (n : ℕ) (honly : onlyScalarUnits (levelOrder 0)) :
    Function.Injective (f4_iota n) := by
  rintro ⟨g0⟩ ⟨h0⟩ heq
  change (Quot.mk _ g0.val : DoubleClass n) = Quot.mk _ h0.val at heq
  obtain ⟨x, u, hu, hR⟩ := (Equivalence.eqvGen_iff (f4_equiv n)).1 (Quot.eqvGen_exact heq)
  have hxi : ∀ R : Place, localize R ((x⁻¹ : Dˣ) : D) * localize R (x : D) = 1 := fun R => by
    rw [← localize_mul, Units.inv_mul, localize_one]
  have hlx : ∀ R, localize R (x : D) = (h0.val.val R : LocalD R) *
      (((u.val R)⁻¹ : (LocalD R)ˣ) : LocalD R) * (((g0.val.val R)⁻¹ : (LocalD R)ˣ) : LocalD R) := by
    intro R; rw [hR R]; simp only [Units.mul_inv_cancel_right]
  have hlxi : ∀ R, localize R ((x⁻¹ : Dˣ) : D) = (g0.val.val R : LocalD R) * (u.val R : LocalD R) *
      (((h0.val.val R)⁻¹ : (LocalD R)ˣ) : LocalD R) := by
    intro R
    calc localize R ((x⁻¹ : Dˣ) : D) = localize R ((x⁻¹ : Dˣ) : D) * (h0.val.val R : LocalD R) *
          (((h0.val.val R)⁻¹ : (LocalD R)ˣ) : LocalD R) := by simp only [Units.mul_inv_cancel_right]
      _ = _ := by rw [hR R, ← mul_assoc, ← mul_assoc, hxi R, one_mul]
  have hE0 := levelOrder_isOrder 0
  have hx : (x : D) ∈ levelOrder 0 := by
    apply LC.mem_of_local _ hE0.1
    intro R
    rw [hlx R]
    exact LC.completed_order_mul _ hE0 R _ (LC.completed_order_mul _ hE0 R _ (h0.2 R).1 _
      (f4_completed_level_sub n R (hu R).2)) _ (g0.2 R).2
  have hx' : ((x⁻¹ : Dˣ) : D) ∈ levelOrder 0 := by
    apply LC.mem_of_local _ hE0.1
    intro R
    rw [hlxi R]
    exact LC.completed_order_mul _ hE0 R _ (LC.completed_order_mul _ hE0 R _ (g0.2 R).1 _
      (f4_completed_level_sub n R (hu R).1)) _ (h0.2 R).2
  obtain ⟨a, ha⟩ := (honly x).1 ⟨hx, hx'⟩
  obtain ⟨b, hb⟩ := (honly x⁻¹).1 ⟨hx', by rw [inv_inv]; exact hx⟩
  have hloc : ∀ R, localOrderUnit (levelOrder n) R (LC.locU R x) := by
    intro R
    refine ⟨?_, ?_⟩
    · show localize R (x : D) ∈ _
      rw [ha]; exact subset_closure ⟨_, f4_scalar_mem n a, rfl⟩
    · show localize R ((x⁻¹ : Dˣ) : D) ∈ _
      rw [hb]; exact subset_closure ⟨_, f4_scalar_mem n b, rfl⟩
  apply Quot.sound
  refine ⟨f4_mk n (fun R => LC.locU R x * u.val R) (fun R => f4_lou_mul n R _ _ (hloc R) (hu R)),
    f4_mk_mem _ _ _, fun R => ?_⟩
  simp only [f4_mk_val, Units.val_mul]
  show (h0.val.val R : LocalD R) = (g0.val.val R : LocalD R) * (localize R (x : D) * (u.val R : LocalD R))
  rw [hR R, ha, f4_localize_scalar_comm, mul_assoc]

theorem cv_u (n : ℕ) (hcl : Nat.card (ClassSet (levelOrder 0)) = 1)
    (honly : onlyScalarUnits (levelOrder 0)) :
    ∃ u : DoubleClass n ≃ UCoset n, ∀ g : UZero, u (Quot.mk _ g.val) = Quot.mk _ g := by
  let e := Equiv.ofBijective (f4_iota n) ⟨f4_iota_inj n honly, f4_iota_surj n hcl⟩
  refine ⟨e.symm, fun g => ?_⟩
  show e.symm (e (Quot.mk _ g)) = _
  exact e.symm_apply_apply _

end RamanujanLiftTower136.Tower.CV

namespace RamanujanLiftTower136.Tower.CV
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

theorem coordinate_chain_CV (hcl : Nat.card (ClassSet (levelOrder 0)) = 1)
    (honly : onlyScalarUnits (levelOrder 0)) : coordinateChain := by
  choose e he using fun n => cv_e n
  choose u hu using fun n => cv_u n hcl honly
  choose k hk using fun n => cv_k n
  choose v hv using fun n => cv_v n
  refine ⟨e, u, k, v, fun n t => (LC.coord_normalized n t).1.1, ?_,
    fun n g => ⟨(cv_idele_completed n g).1, fun c hc => he n g c hc⟩,
    fun n g => hu n g, fun n g a ha => hk n g a ha, fun n a => hv n a,
    fun n t => cv_rep n t, fun n t => cv_prod n t⟩
  intro n c
  obtain ⟨g0, hg0⟩ := Quot.exists_rep (u n (e n c))
  have hw : e n c = Quot.mk _ g0.val := by
    apply (u n).injective; rw [hu n g0, hg0]
  have hcv : c.val = idealClass (ideleIdeal n g0.val) := by
    have h1 := he n g0.val ⟨_, _, (cv_idele_completed n g0.val).1, rfl⟩ rfl
    have h2 := (e n).injective (h1.trans hw.symm)
    rw [← h2]
  obtain ⟨a, ha⟩ := cv_ksplit g0
  rw [← hg0, hk n g0 a ha, hv n a, ← cv_vertex n g0 a ha, hcv]

end RamanujanLiftTower136.Tower.CV

open RamanujanLiftTower136.Tower in
theorem solution : coordinateChain :=
  CV.coordinate_chain_CV level_zero_class_number_one level_zero_units
