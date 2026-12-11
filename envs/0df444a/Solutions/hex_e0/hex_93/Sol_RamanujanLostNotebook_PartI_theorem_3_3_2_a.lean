-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_3_3_2_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T20:21:15.921291+00:00
-- url     : https://prove2.me/submissions/d5f71fba-f747-48f9-aafd-caa32f3cf0b4

import Theorems.hex_c1.hex_6d.Thm_RamanujanLostNotebook_PartI_entry_3_3_1_d1
import Definitions.hex_4b.hex_d0.Def_RNotes_P2M_PartI_entry_1_7_1_aux
import Definitions.hex_97.hex_47.Def_RNotes_P2M_PartI_theorem_3_4_1_e_aux
import Definitions.hex_b1.hex_48.Def_RNotes_PartII_Chapter08_Entry_8_2_1_Proof
import Definitions.hex_2e.hex_45.Def_RNotes_PartIII_Chapter09_Entry_9_4_2_CircularThreePsiLink
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_8d.hex_82.Def_RNotes_PartI_Chapter03_RRDegreeThreeTheta
import Definitions.hex_12.hex_63.Def_RNotes_PartIII_Chapter06_EtaSTTransform
import Definitions.hex_73.hex_4c.Def_RNotes_P2M_PartI_cubic_cf_theta_r3
import Definitions.hex_0a.hex_af.Def_RNotes_P2M_PartI_entry_1_3_1_p02_aux
import Definitions.hex_c5.hex_a6.Def_RNotes_PartIII_Chapter06_EtaCubeActual
import Mathlib.NumberTheory.ModularForms.DedekindEta
import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_5f.hex_18.Def_RamanujanLostNotebook_PartI_ch03_ch03Cubic
import Definitions.hex_70.hex_7f.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicConverges
import Definitions.hex_aa.hex_c2.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicReal
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_cd.hex_87.Def_RamanujanLostNotebook_PartI_ch03_ch03SignedRoot
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_3_3_2_a`

Title: Cubic reciprocity a.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Theorem 3.3.2, p. 98, eq. (3.3.24).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter03.RRThetaBridge (qPochR_cast)
open RNotes.PartI.Chapter02 (qPochR)

set_option maxHeartbeats 1000000

/-- Dedekind eta at a purely imaginary argument, in terms of the Euler product. -/
lemma eta_eq_exp_mul_eulerF (t : ℝ) (ht : 0 < t) :
    ModularForm.eta (Complex.I * t) =
      Complex.exp ((-Real.pi * t / 12 : ℝ) : ℂ) *
        eulerF (Real.exp (-2*Real.pi*t) : ℂ) := by
  have hII : Complex.I * Complex.I = (-1:ℂ) := by rw [← pow_two, Complex.I_sq]
  rw [ModularForm.eta]
  have hq : Function.Periodic.qParam 24 (Complex.I * t) =
      Complex.exp ((-Real.pi * t / 12 : ℝ) : ℂ) := by
    rw [Function.Periodic.qParam]
    congr 1
    push_cast
    linear_combination ((Real.pi : ℂ) * (t : ℂ) / 12) * hII
  rw [hq]
  congr 1
  rw [eulerF, qPochInf]
  apply tprod_congr
  intro n
  rw [ModularForm.eta_q_eq_pow]
  have hbase : Complex.exp (2 * ↑Real.pi * Complex.I * (Complex.I * ↑t)) =
      (Real.exp (-2*Real.pi*t) : ℂ) := by
    rw [show (2:ℂ) * ↑Real.pi * Complex.I * (Complex.I * ↑t) = ↑(-2*Real.pi*t) by
      rw [show (2:ℂ) * ↑Real.pi * Complex.I * (Complex.I * ↑t) =
          2 * ↑Real.pi * (Complex.I * Complex.I) * ↑t by ring, hII]
      norm_num]
    exact (Complex.ofReal_exp _).symm
  rw [hbase]
  congr 1
  push_cast
  ring

/-- The eta inversion formula on the imaginary axis. -/
lemma eta_imaginary_inversion (t : ℝ) (ht : 0 < t) :
    ModularForm.eta (Complex.I / t) =
      (Real.sqrt t : ℂ) * ModularForm.eta (Complex.I * t) := by
  have ht0 : 0 < t := ht
  have hz : Complex.I * t ∈ UpperHalfPlane.upperHalfPlaneSet := by
    simp [UpperHalfPlane.upperHalfPlaneSet, Complex.mul_im, ht0]
  have hS := RNotes.PartIII.Chapter06.EtaCubeActual.modularEta_S hz
  have hinv : -1 / (Complex.I * t) = Complex.I / t := by
    field_simp
    rw [Complex.I_sq]
    ring
  rw [hinv] at hS
  have hII : Complex.I * Complex.I = (-1:ℂ) := by rw [← pow_two, Complex.I_sq]
  have hphase : (-Complex.I * (Complex.I * t)) ^ (1/2 : ℂ) = (Real.sqrt t : ℂ) := by
    rw [show -Complex.I * (Complex.I * t) = (t : ℂ) by
      rw [show -Complex.I * (Complex.I * t) = (-Complex.I * Complex.I) * t by ring,
        show -Complex.I * Complex.I = (1:ℂ) by
          rw [show -Complex.I * Complex.I = -(Complex.I * Complex.I) by ring, hII]
          ring]
      ring]
    rw [show ((1/2:ℂ)) = ((1/2:ℝ):ℂ) by norm_num,
      ← Complex.ofReal_cpow ht0.le (1/2), ← Real.sqrt_eq_rpow]
  rw [hphase] at hS
  exact hS

/-- The Euler product of a real argument is real. -/
private lemma eulerF_real (x : ℝ) (hx : |x| < 1) :
    eulerF (x : ℂ) = (eulerF (x : ℂ)).re := by
  rw [eulerF, qPochInf_eq_qPochhammerInfinity]
  rw [show RNotes.qPochhammerInfinity (x:ℂ) (x:ℂ) = (qPochR x x : ℂ) from
    (qPochR_cast x x hx).symm]
  simp

/-- The Dedekind eta at a purely imaginary argument is real. -/
private lemma eta_imag_real (t : ℝ) (ht : 0 < t) :
    ModularForm.eta (Complex.I * t) = (ModularForm.eta (Complex.I * t)).re := by
  rw [eta_eq_exp_mul_eulerF t ht]
  have hx : |Real.exp (-2*Real.pi*t)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, Complex.exp ((-Real.pi * t / 12 : ℝ) : ℂ) = (a : ℂ) :=
    ⟨_, (Complex.ofReal_exp _).symm⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, eulerF (Real.exp (-2*Real.pi*t) : ℂ) = (b : ℂ) :=
    ⟨_, eulerF_real _ hx⟩
  rw [ha, hb, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The Euler-product quotient as a cube of an eta quotient. -/
private lemma cubic_X_eta (a : ℝ) (ha : 0 < a) :
    let r : ℂ := (Real.exp (-2*Real.pi*a/3) : ℂ)
    eulerF r ^ 3 / (r * eulerF (r ^ 9) ^ 3) =
      (ModularForm.eta (Complex.I * ((a/3 : ℝ) : ℂ)) /
        ModularForm.eta (Complex.I * ((3*a : ℝ) : ℂ))) ^ 3 := by
  dsimp only
  set r : ℂ := ((Real.exp (-2*Real.pi*a/3) : ℝ) : ℂ) with hrdef
  have heta1 := eta_eq_exp_mul_eulerF (a/3) (by positivity)
  have heta2 := eta_eq_exp_mul_eulerF (3*a) (by positivity)
  have hr_eq : (Real.exp (-2*Real.pi*(a/3)) : ℂ) = r := by
    rw [hrdef]
    congr 1
    ring
  have hr9 : (Real.exp (-2*Real.pi*(3*a)) : ℂ) = r^9 := by
    rw [hrdef, ← Complex.ofReal_pow]
    congr 1
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hr_eq] at heta1
  rw [hr9] at heta2
  set c1 : ℂ := Complex.exp ((-Real.pi * (a/3) / 12 : ℝ) : ℂ) with hc1def
  set c2 : ℂ := Complex.exp ((-Real.pi * (3*a) / 12 : ℝ) : ℂ) with hc2def
  have hc1 : c1 ≠ 0 := by rw [hc1def]; exact Complex.exp_ne_zero _
  have hc2 : c2 ≠ 0 := by rw [hc2def]; exact Complex.exp_ne_zero _
  have hr0 : r ≠ 0 := by
    rw [hrdef]
    exact_mod_cast Real.exp_ne_zero (-2*Real.pi*a/3)
  have hE1 : eulerF r = c1⁻¹ * ModularForm.eta (Complex.I * ((a/3 : ℝ) : ℂ)) := by
    rw [heta1]
    field_simp [hc1]
  have hE2 : eulerF (r^9) = c2⁻¹ * ModularForm.eta (Complex.I * ((3*a : ℝ) : ℂ)) := by
    rw [heta2]
    field_simp [hc2]
  have hcc : (c2/c1)^3 = r := by
    rw [hc1def, hc2def, ← Complex.exp_sub, ← Complex.exp_nat_mul, hrdef]
    congr 1
    push_cast
    ring
  rw [hE1, hE2]
  rw [div_pow, mul_pow]
  field_simp [hc1, hc2, hr0]
  have hcc' : c2^3 = c1^3 * r := by
    rw [← hcc]
    field_simp [hc1]
  rw [hcc']
  ring

/-- The eta-quotient cubes are reciprocal up to the factor 27. -/
private lemma cubic_X_reciprocity (a : ℝ) (ha : 0 < a) :
    (ModularForm.eta (Complex.I * ((a/3 : ℝ) : ℂ)) /
        ModularForm.eta (Complex.I * ((3*a : ℝ) : ℂ))) ^ 3 *
    (ModularForm.eta (Complex.I * (((1/a)/3 : ℝ) : ℂ)) /
        ModularForm.eta (Complex.I * ((3*(1/a) : ℝ) : ℂ))) ^ 3 = 27 := by
  have h1 := eta_imaginary_inversion (3*a) (by positivity)
  have h2 := eta_imaginary_inversion (a/3) (by positivity)
  have harg1 : Complex.I * (((1/a)/3 : ℝ) : ℂ) = Complex.I / ((3*a : ℝ) : ℂ) := by
    push_cast
    field_simp [ha.ne']
  have harg2 : Complex.I * ((3*(1/a) : ℝ) : ℂ) = Complex.I / ((a/3 : ℝ) : ℂ) := by
    push_cast
    field_simp [ha.ne']
  rw [harg1, harg2, h1, h2]
  have hs : Real.sqrt (3*a) = 3 * Real.sqrt (a/3) := by
    rw [show 3*a = 3^2 * (a/3) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hη1 : ModularForm.eta (Complex.I * ((a/3 : ℝ) : ℂ)) ≠ 0 := by
    apply ModularForm.eta_ne_zero
    simp [UpperHalfPlane.upperHalfPlaneSet, Complex.mul_im]
    positivity
  have hη3 : ModularForm.eta (Complex.I * ((3*a : ℝ) : ℂ)) ≠ 0 := by
    apply ModularForm.eta_ne_zero
    simp [UpperHalfPlane.upperHalfPlaneSet, Complex.mul_im]
    positivity
  have hsq : (Real.sqrt (a/3) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
  have hcast : (((3 * Real.sqrt (a/3) : ℝ)) : ℂ) = 3 * ((Real.sqrt (a/3) : ℝ) : ℂ) := by
    push_cast
    ring
  have key : ∀ E1 E3 s : ℂ, E1 ≠ 0 → E3 ≠ 0 → s ≠ 0 →
      (E1 / E3) ^ 3 * ((3 * s) * E3 / (s * E1)) ^ 3 = 27 := by
    intro E1 E3 s hE1 hE3 hs0
    field_simp <;> ring
  rw [hs, hcast]
  exact key _ _ _ hη1 hη3 hsq

/-- The cubic continued fraction is real at a real point of `(0,1)`. -/
private lemma ch03Cubic_im_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (ch03Cubic (s : ℂ)).im = 0 := by
  have hn : ‖(s : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    exact hs1
  have h3 : (s : ℂ) ^ 3 = ((s ^ 3 : ℝ) : ℂ) := by push_cast; ring
  rw [ch03Cubic_eq (s : ℂ) hn, h3,
    H_eq_real_of_pos (pow_pos hs0 3) (pow_lt_one₀ hs0.le hs1 (by norm_num)),
    ← Complex.ofReal_mul, Complex.ofReal_im]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter03.RRThetaBridge (qPochR_cast)
open RNotes.PartI.Chapter02 (qPochR)
set_option maxHeartbeats 1000000
theorem solution (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (h : α * β = 1) :
  let u : ℝ := ch03CubicReal (Real.exp (-2 * Real.pi * α))
  let v : ℝ := ch03CubicReal (Real.exp (-2 * Real.pi * β))
  (ch03CubicConverges ((ch03SignedRoot (Real.exp (((-2) * Real.pi) * α))) : ℂ)) ∧
  (ch03CubicConverges ((ch03SignedRoot (Real.exp (((-2) * Real.pi) * β))) : ℂ)) ∧
  (u ≠ 0) ∧
  (v ≠ 0) ∧
  ((4 * u ^ 2 + 1 / u - 3) * (4 * v ^ 2 + 1 / v - 3) = 27) := by
  dsimp only
  -- set up the cube roots
  set r : ℂ := ((Real.exp (-2*Real.pi*α/3) : ℝ) : ℂ) with hrdef
  set r' : ℂ := ((Real.exp (-2*Real.pi*β/3) : ℝ) : ℂ) with hr'def
  -- convergence
  have hconvα : ch03CubicConverges ((ch03SignedRoot (Real.exp (((-2) * Real.pi) * α))) : ℂ) := by
    have hroot : ch03SignedRoot (Real.exp (((-2) * Real.pi) * α)) = Real.exp (-2*Real.pi*α/3) := by
      have h := (signed_root_exp (c := 2 * Real.pi * α) (by positivity)).1
      convert h using 2 <;> ring
    rw [hroot]
    have hnorm : ‖((Real.exp (-2*Real.pi*α/3) : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [Real.exp_lt_one_iff]
      nlinarith [Real.pi_pos]
    exact (entry_3_3_1_a _ hnorm).1
  have hconvβ : ch03CubicConverges ((ch03SignedRoot (Real.exp (((-2) * Real.pi) * β))) : ℂ) := by
    have hroot : ch03SignedRoot (Real.exp (((-2) * Real.pi) * β)) = Real.exp (-2*Real.pi*β/3) := by
      have h := (signed_root_exp (c := 2 * Real.pi * β) (by positivity)).1
      convert h using 2 <;> ring
    rw [hroot]
    have hnorm : ‖((Real.exp (-2*Real.pi*β/3) : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [Real.exp_lt_one_iff]
      nlinarith [Real.pi_pos]
    exact (entry_3_3_1_a _ hnorm).1
  -- nonzero
  have hu_ne : ch03CubicReal (Real.exp (-2 * Real.pi * α)) ≠ 0 := by
    have ht0 : 0 < Real.exp (-2 * Real.pi * α) := Real.exp_pos _
    have ht1 : Real.exp (-2 * Real.pi * α) < 1 := by
      rw [Real.exp_lt_one_iff]
      nlinarith [Real.pi_pos]
    exact (cubic_product_real_signs ht0 ht1).1.ne'
  have hv_ne : ch03CubicReal (Real.exp (-2 * Real.pi * β)) ≠ 0 := by
    have ht0 : 0 < Real.exp (-2 * Real.pi * β) := Real.exp_pos _
    have ht1 : Real.exp (-2 * Real.pi * β) < 1 := by
      rw [Real.exp_lt_one_iff]
      nlinarith [Real.pi_pos]
    exact (cubic_product_real_signs ht0 ht1).1.ne'
  -- realness
  have hu_eq : ch03CubicReal (Real.exp (-2 * Real.pi * α)) = (ch03Cubic r).re := by
    unfold ch03CubicReal
    rw [show ch03SignedRoot (Real.exp (-2 * Real.pi * α)) = Real.exp (-2*Real.pi*α/3) by
      have h := (signed_root_exp (c := 2 * Real.pi * α) (by positivity)).1
      convert h using 2 <;> ring]
  have hv_eq : ch03CubicReal (Real.exp (-2 * Real.pi * β)) = (ch03Cubic r').re := by
    unfold ch03CubicReal
    rw [show ch03SignedRoot (Real.exp (-2 * Real.pi * β)) = Real.exp (-2*Real.pi*β/3) by
      have h := (signed_root_exp (c := 2 * Real.pi * β) (by positivity)).1
      convert h using 2 <;> ring]
  have hr0R : 0 < Real.exp (-2*Real.pi*α/3) := Real.exp_pos _
  have hr1R : Real.exp (-2*Real.pi*α/3) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  have hr0R' : 0 < Real.exp (-2*Real.pi*β/3) := Real.exp_pos _
  have hr1R' : Real.exp (-2*Real.pi*β/3) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  have huC : ch03Cubic r = (ch03CubicReal (Real.exp (-2 * Real.pi * α)) : ℂ) := by
    rw [hu_eq]
    apply Complex.ext
    · simp
    · rw [Complex.ofReal_im]
      exact ch03Cubic_im_zero hr0R hr1R
  have hvC : ch03Cubic r' = (ch03CubicReal (Real.exp (-2 * Real.pi * β)) : ℂ) := by
    rw [hv_eq]
    apply Complex.ext
    · simp
    · rw [Complex.ofReal_im]
      exact ch03Cubic_im_zero hr0R' hr1R'
  -- norms / nonvanishing of the cube roots
  have hrn : ‖r‖ < 1 := by
    rw [hrdef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0R]; exact hr1R
  have hrn' : ‖r'‖ < 1 := by
    rw [hr'def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0R']; exact hr1R'
  have hrne : r ≠ 0 := by rw [hrdef]; exact_mod_cast hr0R.ne'
  have hrne' : r' ≠ 0 := by rw [hr'def]; exact_mod_cast hr0R'.ne'
  -- the identity, in ℂ
  have hWαC : 4 * (ch03CubicReal (Real.exp (-2 * Real.pi * α)) : ℂ)^2 +
      1 / (ch03CubicReal (Real.exp (-2 * Real.pi * α)) : ℂ) - 3 =
      (ModularForm.eta (Complex.I * ((α/3 : ℝ) : ℂ)) /
        ModularForm.eta (Complex.I * ((3*α : ℝ) : ℂ)))^3 := by
    have hd := (entry_3_3_1_d1 r hrn hrne).2.2.2.2.2
    have hX : eulerF r ^ 3 / (r * eulerF (r ^ 9) ^ 3) =
        (ModularForm.eta (Complex.I * ((α/3 : ℝ) : ℂ)) /
          ModularForm.eta (Complex.I * ((3*α : ℝ) : ℂ))) ^ 3 := cubic_X_eta α hα
    rw [← huC]
    linear_combination hd + hX
  have hWβC : 4 * (ch03CubicReal (Real.exp (-2 * Real.pi * β)) : ℂ)^2 +
      1 / (ch03CubicReal (Real.exp (-2 * Real.pi * β)) : ℂ) - 3 =
      (ModularForm.eta (Complex.I * ((β/3 : ℝ) : ℂ)) /
        ModularForm.eta (Complex.I * ((3*β : ℝ) : ℂ)))^3 := by
    have hd := (entry_3_3_1_d1 r' hrn' hrne').2.2.2.2.2
    have hX : eulerF r' ^ 3 / (r' * eulerF (r' ^ 9) ^ 3) =
        (ModularForm.eta (Complex.I * ((β/3 : ℝ) : ℂ)) /
          ModularForm.eta (Complex.I * ((3*β : ℝ) : ℂ))) ^ 3 := cubic_X_eta β hβ
    rw [← hvC]
    linear_combination hd + hX
  have hb : β = 1 / α := by
    rw [eq_div_iff hα.ne', mul_comm]; exact h
  have hmainC : (4 * (ch03CubicReal (Real.exp (-2 * Real.pi * α)) : ℂ)^2 +
      1 / (ch03CubicReal (Real.exp (-2 * Real.pi * α)) : ℂ) - 3) *
      (4 * (ch03CubicReal (Real.exp (-2 * Real.pi * β)) : ℂ)^2 +
      1 / (ch03CubicReal (Real.exp (-2 * Real.pi * β)) : ℂ) - 3) = 27 := by
    rw [hWαC, hWβC, hb]
    exact cubic_X_reciprocity α hα
  have hmain : (4 * ch03CubicReal (Real.exp (-2 * Real.pi * α))^2 +
      1 / ch03CubicReal (Real.exp (-2 * Real.pi * α)) - 3) *
      (4 * ch03CubicReal (Real.exp (-2 * Real.pi * β))^2 +
      1 / ch03CubicReal (Real.exp (-2 * Real.pi * β)) - 3) = 27 := by
    exact_mod_cast hmainC
  exact ⟨hconvα, hconvβ, hu_ne, hv_ne, hmain⟩
