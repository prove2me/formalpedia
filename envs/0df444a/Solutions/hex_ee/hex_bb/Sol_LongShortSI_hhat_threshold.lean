-- Prove2me | solution 1 for LongShortSI.hhat_threshold
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-13T20:39:03.864225+00:00
-- url     : https://prove2.me/submissions/9240d3d3-dbfd-4cd5-af13-3cc6f81e6f93

import Mathlib
import Definitions.hex_26.hex_77.Def_LongShortSI_Model
import Definitions.hex_ec.hex_97.Def_LongShortSI_ClosedForms
import Theorems.hex_c3.hex_e1.Thm_LongShortSI_ssi_threshold

open scoped NNReal
open Filter Topology
open LongShortSI

namespace LongShortSI.HhatAux

def AY (d : ℝ) : ℝ :=
  1224 - d * (1224 - d * (162 + d * (246 - d * (78 + d * (12 - 5 * d)))))

def BY (d : ℝ) : ℝ :=
  306 - d * (459 - d * (54 + d * (93 - d * (18 + (5 - d) * d))))

def C0red (d : ℝ) : ℝ :=
  1224 - 3672 * d + 2106 * d ^ 2 - 228 * d ^ 3 + 154 * d ^ 4 - 136 * d ^ 5 - 12 * d ^ 6
    + 24 * d ^ 7 - 4 * d ^ 8

def radH (d : ℝ) : ℝ :=
  72 + d * (30 - d * (4 - d) * (8 + 3 * d))

def mb (d : ℝ) : ℝ := 30 - d * (9 + d * (3 - d))
def nb (d : ℝ) : ℝ := 30 - d * (9 + d)

lemma D_pos {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) : 0 < D d := by
  have h1 : 0 < 1 - d := by linarith
  have hB : D d = 102 * (1 - d) ^ 4 + 327 * d * (1 - d) ^ 3 + 378 * d ^ 2 * (1 - d) ^ 2 +
      191 * d ^ 3 * (1 - d) + 36 * d ^ 4 := by unfold D; ring
  rw [hB]; positivity

lemma AY_pos {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) : 0 < AY d := by
  have h1 : 0 < 1 - d := by linarith
  have hB : AY d = 1224 * (1 - d) ^ 6 + 6120 * d * (1 - d) ^ 5 + 12402 * d ^ 2 * (1 - d) ^ 4 +
      13134 * d ^ 3 * (1 - d) ^ 3 + 7752 * d ^ 4 * (1 - d) ^ 2 + 2442 * d ^ 5 * (1 - d) +
      323 * d ^ 6 := by unfold AY; ring
  rw [hB]; positivity

lemma radH_pos {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) : 0 < radH d := by
  have h1 : 0 < 1 - d := by linarith
  have hB : radH d = 72 * (1 - d) ^ 4 + 318 * d * (1 - d) ^ 3 + 490 * d ^ 2 * (1 - d) ^ 2 +
      310 * d ^ 3 * (1 - d) + 69 * d ^ 4 := by unfold radH; ring
  rw [hB]; positivity

lemma mb_pos {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) : 0 < mb d := by
  have h1 : 0 < 1 - d := by linarith
  have hB : mb d = 30 * (1 - d) ^ 3 + 81 * d * (1 - d) ^ 2 + 69 * d ^ 2 * (1 - d) +
      19 * d ^ 3 := by unfold mb; ring
  rw [hB]; positivity

lemma BY_pos_half {d : ℝ} (hd0 : 0 ≤ d) (hdh : d ≤ 1 / 2) : 0 < BY d := by
  have h1 : 0 ≤ 1 - 2 * d := by linarith
  have h2 : 0 ≤ 2 * d := by linarith
  have hB : 64 * BY d = 19584 * (1 - 2 * d) ^ 6 + 102816 * (2 * d) * (1 - 2 * d) ^ 5 +
      221184 * (2 * d) ^ 2 * (1 - 2 * d) ^ 4 + 249000 * (2 * d) ^ 3 * (1 - 2 * d) ^ 3 +
      154224 * (2 * d) ^ 4 * (1 - 2 * d) ^ 2 + 49598 * (2 * d) ^ 5 * (1 - 2 * d) +
      6423 * (2 * d) ^ 6 := by unfold BY; ring
  have hpos : 0 < (1 - 2 * d) ^ 6 + (2 * d) ^ 6 := by
    by_cases h : d = 0
    · subst h; norm_num
    · have : 0 < 2 * d := by linarith [lt_of_le_of_ne hd0 (Ne.symm h)]
      positivity
  nlinarith [sq_nonneg ((1 - 2 * d) ^ 2), mul_nonneg h2 (pow_nonneg h1 5),
    mul_nonneg (pow_nonneg h2 2) (pow_nonneg h1 4),
    mul_nonneg (pow_nonneg h2 3) (pow_nonneg h1 3),
    mul_nonneg (pow_nonneg h2 4) (pow_nonneg h1 2),
    mul_nonneg (pow_nonneg h2 5) h1]

lemma C0red_strictAnti : StrictAntiOn C0red (Set.Icc 0 1) := by
  have hderiv : ∀ d : ℝ, HasDerivAt C0red
      (-3672 + 4212 * d - 684 * d ^ 2 + 616 * d ^ 3 - 680 * d ^ 4 - 72 * d ^ 5 +
        168 * d ^ 6 - 32 * d ^ 7) d := by
    intro d
    have h1 : HasDerivAt (fun x : ℝ => 1224 - 3672 * x + 2106 * x ^ 2 - 228 * x ^ 3 +
        154 * x ^ 4 - 136 * x ^ 5 - 12 * x ^ 6 + 24 * x ^ 7 - 4 * x ^ 8)
        ((((((((0 - 3672 * 1) + 2106 * (2 * d ^ 1)) - 228 * (3 * d ^ 2)) + 154 * (4 * d ^ 3)) -
          136 * (5 * d ^ 4)) - 12 * (6 * d ^ 5)) + 24 * (7 * d ^ 6)) - 4 * (8 * d ^ 7)) d := by
      exact ((((((((hasDerivAt_const d (1224 : ℝ)).sub
        ((hasDerivAt_id d).const_mul 3672)).add
        ((hasDerivAt_pow 2 d).const_mul 2106)).sub
        ((hasDerivAt_pow 3 d).const_mul 228)).add
        ((hasDerivAt_pow 4 d).const_mul 154)).sub
        ((hasDerivAt_pow 5 d).const_mul 136)).sub
        ((hasDerivAt_pow 6 d).const_mul 12)).add
        ((hasDerivAt_pow 7 d).const_mul 24)).sub
        ((hasDerivAt_pow 8 d).const_mul 4)
    exact h1.congr_deriv (by ring)
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
  · exact (fun d _ => (hderiv d).continuousAt.continuousWithinAt)
  · intro d hd
    rw [interior_Icc] at hd
    rw [(hderiv d).deriv]
    have hd0 : 0 < d := hd.1
    have h1 : 0 < 1 - d := by linarith [hd.2]
    have hB : -(-3672 + 4212 * d - 684 * d ^ 2 + 616 * d ^ 3 - 680 * d ^ 4 - 72 * d ^ 5 +
        168 * d ^ 6 - 32 * d ^ 7) =
        3672 * (1 - d) ^ 7 + 21492 * d * (1 - d) ^ 6 + 52524 * d ^ 2 * (1 - d) ^ 5 +
        68144 * d ^ 3 * (1 - d) ^ 4 + 49336 * d ^ 4 * (1 - d) ^ 3 +
        19188 * d ^ 5 * (1 - d) ^ 2 + 3404 * d ^ 6 * (1 - d) + 144 * d ^ 7 := by ring
    linarith [show 0 < 3672 * (1 - d) ^ 7 + 21492 * d * (1 - d) ^ 6 +
        52524 * d ^ 2 * (1 - d) ^ 5 + 68144 * d ^ 3 * (1 - d) ^ 4 +
        49336 * d ^ 4 * (1 - d) ^ 3 + 19188 * d ^ 5 * (1 - d) ^ 2 +
        3404 * d ^ 6 * (1 - d) + 144 * d ^ 7 by positivity]

lemma exists_dhat : ∃ dhat : ℝ, 0 < dhat ∧ dhat < 1 / 2 ∧ C0red dhat = 0 := by
  have hcont : ContinuousOn C0red (Set.Icc 0 (1 / 2)) := by
    unfold C0red; fun_prop
  have h0 : (0 : ℝ) < C0red 0 := by unfold C0red; norm_num
  have hhalf : C0red (1 / 2) < 0 := by unfold C0red; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (C0red (1 / 2)) (C0red 0) := ⟨hhalf.le, h0.le⟩
  have hivt := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont hmem
  rcases hivt with ⟨dhat, hdhat_mem, hdhat_eq⟩
  refine ⟨dhat, ?_, ?_, hdhat_eq⟩
  · by_contra hle; push Not at hle
    have : dhat = 0 := le_antisymm hle hdhat_mem.1
    rw [this] at hdhat_eq; linarith
  · by_contra hle; push Not at hle
    have : dhat = 1 / 2 := le_antisymm hdhat_mem.2 hle
    rw [this] at hdhat_eq; linarith

/-- Quadratic form of `PiSSI a d h - PiLL a d`. -/
def fQuad (a d h : ℝ) : ℝ :=
  AY d * (2 - d) ^ 4 * h ^ 2 - 4 * a * (1 - d) * (2 - d) ^ 3 * BY d * h +
    a ^ 2 * (1 - d) ^ 2 * C0red d

lemma PiSSI_sub_PiLL_eq (a d h : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    PiSSI a d h - PiLL a d =
      fQuad a d h / (2 * (1 - d) * (1 + d) * D d ^ 2 * (2 - d) ^ 2) := by
  have hD : D d ≠ 0 := (D_pos hd0 hd1).ne'
  have h1m : 1 - d ≠ 0 := by linarith
  have h1p : 1 + d ≠ 0 := by linarith
  have h2m : 2 - d ≠ 0 := by linarith
  unfold PiSSI Yc PiLL fQuad AY BY C0red
  field_simp
  unfold D; ring

lemma denom_pos {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    0 < 2 * (1 - d) * (1 + d) * D d ^ 2 * (2 - d) ^ 2 := by
  have hD := D_pos hd0 hd1
  have h1m : 0 < 1 - d := by linarith
  have h1p : 0 < 1 + d := by linarith
  have h2m : 0 < 2 - d := by linarith
  positivity

lemma disc_id (d : ℝ) :
    (2 * (2 - d) * BY d) ^ 2 - AY d * C0red d = 2 * d ^ 2 * radH d * D d ^ 2 := by
  unfold AY BY C0red radH D; ring

lemma hhat_eq_formula (a d : ℝ) :
    hhat a d = a * (1 - d) * (2 * (2 - d) * BY d - d * Real.sqrt 2 * Real.sqrt (radH d) * D d) /
      ((2 - d) ^ 2 * AY d) := by
  unfold hhat Qc AY BY radH; ring

lemma fQuad_factor (a d h : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    fQuad a d h =
      AY d * (2 - d) ^ 4 * (h - hhat a d) *
        (h - a * (1 - d) * (2 * (2 - d) * BY d + d * Real.sqrt 2 * Real.sqrt (radH d) * D d) /
          ((2 - d) ^ 2 * AY d)) := by
  have hAY : AY d ≠ 0 := (AY_pos hd0 hd1).ne'
  have h2m : 2 - d ≠ 0 := by linarith
  have hrad : 0 ≤ radH d := (radH_pos hd0 hd1).le
  rw [hhat_eq_formula]
  have hsq : (d * Real.sqrt 2 * Real.sqrt (radH d) * D d) ^ 2 =
      (2 * (2 - d) * BY d) ^ 2 - AY d * C0red d := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqR : Real.sqrt (radH d) ^ 2 = radH d := Real.sq_sqrt hrad
    calc (d * Real.sqrt 2 * Real.sqrt (radH d) * D d) ^ 2
        = d ^ 2 * Real.sqrt 2 ^ 2 * Real.sqrt (radH d) ^ 2 * D d ^ 2 := by ring
      _ = 2 * d ^ 2 * radH d * D d ^ 2 := by rw [hsq2, hsqR]; ring
      _ = (2 * (2 - d) * BY d) ^ 2 - AY d * C0red d := (disc_id d).symm
  unfold fQuad
  field_simp
  linear_combination a ^ 2 * (1 - d) ^ 2 * hsq

lemma fQuad_at_hSSNI_neg {a d : ℝ} (ha : 0 < a) (hdpos : 0 < d) (hd1 : d < 1) :
    fQuad a d (hSSNI a d) < 0 := by
  have h1m : 0 < 1 - d := by linarith
  have h2m : 2 - d ≠ 0 := by linarith
  have hid : fQuad a d (hSSNI a d) =
      -(a ^ 2 * (1 - d) ^ 2 * d ^ 3 *
        (510 * (1 - d) ^ 5 + 1958 * d * (1 - d) ^ 4 + 2912 * d ^ 2 * (1 - d) ^ 3 +
          2123 * d ^ 3 * (1 - d) ^ 2 + 764 * d ^ 4 * (1 - d) + 109 * d ^ 5)) := by
    unfold fQuad hSSNI AY BY C0red
    field_simp
    ring
  rw [hid]
  have hpos : 0 < a ^ 2 * (1 - d) ^ 2 * d ^ 3 *
      (510 * (1 - d) ^ 5 + 1958 * d * (1 - d) ^ 4 + 2912 * d ^ 2 * (1 - d) ^ 3 +
        2123 * d ^ 3 * (1 - d) ^ 2 + 764 * d ^ 4 * (1 - d) + 109 * d ^ 5) := by positivity
  linarith

lemma fQuad_at_hbarSS_neg {a d : ℝ} (ha : 0 < a) (hdpos : 0 < d) (hd1 : d < 1) :
    fQuad a d (hbarSS a d) < 0 := by
  have h1m : 0 < 1 - d := by linarith
  have h2m : 2 - d ≠ 0 := by linarith
  have hmb : 0 < mb d := mb_pos hdpos.le hd1
  have hmbne : mb d ≠ 0 := hmb.ne'
  have hid : fQuad a d (hbarSS a d) =
      -(a ^ 2 * (1 - d) ^ 2 * d ^ 3 *
        (312120 * (1 - d) ^ 11 + 2854368 * d * (1 - d) ^ 10 + 11719566 * d ^ 2 * (1 - d) ^ 9 +
          28543878 * d ^ 3 * (1 - d) ^ 8 + 45871014 * d ^ 4 * (1 - d) ^ 7 +
          51128943 * d ^ 5 * (1 - d) ^ 6 + 40379274 * d ^ 6 * (1 - d) ^ 5 +
          22619212 * d ^ 7 * (1 - d) ^ 4 + 8816194 * d ^ 8 * (1 - d) ^ 3 +
          2279155 * d ^ 9 * (1 - d) ^ 2 + 352008 * d ^ 10 * (1 - d) + 24624 * d ^ 11)) /
        mb d ^ 2 := by
    unfold fQuad hbarSS AY BY C0red
    have : (30 - d * (9 + d * (3 - d))) = mb d := rfl
    rw [this]
    field_simp
    unfold mb; ring
  rw [hid]
  have hpos : 0 < a ^ 2 * (1 - d) ^ 2 * d ^ 3 *
      (312120 * (1 - d) ^ 11 + 2854368 * d * (1 - d) ^ 10 + 11719566 * d ^ 2 * (1 - d) ^ 9 +
        28543878 * d ^ 3 * (1 - d) ^ 8 + 45871014 * d ^ 4 * (1 - d) ^ 7 +
        51128943 * d ^ 5 * (1 - d) ^ 6 + 40379274 * d ^ 6 * (1 - d) ^ 5 +
        22619212 * d ^ 7 * (1 - d) ^ 4 + 8816194 * d ^ 8 * (1 - d) ^ 3 +
        2279155 * d ^ 9 * (1 - d) ^ 2 + 352008 * d ^ 10 * (1 - d) + 24624 * d ^ 11) := by
    positivity
  exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hmb)

lemma strictConvex_f (a d : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    StrictConvexOn ℝ Set.univ (fun h => PiSSI a d h - PiLL a d) := by
  have hden := denom_pos hd0 hd1
  have hAY := AY_pos hd0 hd1
  have h2m : 0 < 2 - d := by linarith
  have hcoef : 0 < AY d * (2 - d) ^ 4 / (2 * (1 - d) * (1 + d) * D d ^ 2 * (2 - d) ^ 2) := by
    positivity
  refine ⟨convex_univ, fun x _ y _ hxy u v hu hv huv => ?_⟩
  simp only [smul_eq_mul]
  rw [PiSSI_sub_PiLL_eq a d _ hd0 hd1, PiSSI_sub_PiLL_eq a d _ hd0 hd1,
    PiSSI_sub_PiLL_eq a d _ hd0 hd1]
  have hid : u * fQuad a d x + v * fQuad a d y - fQuad a d (u * x + v * y) =
      AY d * (2 - d) ^ 4 * u * v * (x - y) ^ 2 := by
    unfold fQuad
    have hv' : v = 1 - u := by linarith
    rw [hv']; ring
  have hdiff : (u * fQuad a d x + v * fQuad a d y - fQuad a d (u * x + v * y)) /
      (2 * (1 - d) * (1 + d) * D d ^ 2 * (2 - d) ^ 2) > 0 := by
    rw [hid]
    have hxy2 : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
    positivity
  have hlin : u * (fQuad a d x / (2 * (1 - d) * (1 + d) * D d ^ 2 * (2 - d) ^ 2)) +
      v * (fQuad a d y / (2 * (1 - d) * (1 + d) * D d ^ 2 * (2 - d) ^ 2)) -
      fQuad a d (u * x + v * y) / (2 * (1 - d) * (1 + d) * D d ^ 2 * (2 - d) ^ 2) =
      (u * fQuad a d x + v * fQuad a d y - fQuad a d (u * x + v * y)) /
        (2 * (1 - d) * (1 + d) * D d ^ 2 * (2 - d) ^ 2) := by ring
  linarith

lemma f_at_hSSI_neg {a d : ℝ} (ha : 0 < a) (hdpos : 0 < d) (hd1 : d < 1) :
    PiSSI a d (hSSI a d) - PiLL a d < 0 := by
  have hconv := (strictConvex_f a d hdpos.le hd1).convexOn
  have hthr := ssi_threshold a d ha hdpos.le hd1
  have hlt1 : hSSNI a d < hSSI a d := (hthr.2.2.2.2.2.2.2.2.2.2.2 hdpos).1
  have hlt2 : hSSI a d < hbarSS a d := (hthr.2.2.2.2.2.2.2.2.2.2.2 hdpos).2
  have hden := denom_pos hdpos.le hd1
  have h1 : PiSSI a d (hSSNI a d) - PiLL a d < 0 := by
    rw [PiSSI_sub_PiLL_eq a d _ hdpos.le hd1]
    exact div_neg_of_neg_of_pos (fQuad_at_hSSNI_neg ha hdpos hd1) hden
  have h2 : PiSSI a d (hbarSS a d) - PiLL a d < 0 := by
    rw [PiSSI_sub_PiLL_eq a d _ hdpos.le hd1]
    exact div_neg_of_neg_of_pos (fQuad_at_hbarSS_neg ha hdpos hd1) hden
  set t := (hSSI a d - hSSNI a d) / (hbarSS a d - hSSNI a d)
  have hgap : 0 < hbarSS a d - hSSNI a d := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hgap.le
  have ht1 : 0 ≤ 1 - t := by
    have : t ≤ 1 := (div_le_one hgap).mpr (by linarith)
    linarith
  have hcomb : (1 - t) * hSSNI a d + t * hbarSS a d = hSSI a d := by
    simp only [t]; field_simp [hgap.ne']; ring
  have hcv := hconv.2 (Set.mem_univ (hSSNI a d)) (Set.mem_univ (hbarSS a d)) ht1 ht0 (by ring)
  simp only [smul_eq_mul] at hcv
  rw [hcomb] at hcv
  have hbound : (1 - t) * (PiSSI a d (hSSNI a d) - PiLL a d) +
      t * (PiSSI a d (hbarSS a d) - PiLL a d) < 0 := by
    by_cases htpos : 0 < t
    · have : t * (PiSSI a d (hbarSS a d) - PiLL a d) < 0 := mul_neg_of_pos_of_neg htpos h2
      have : (1 - t) * (PiSSI a d (hSSNI a d) - PiLL a d) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ht1 h1.le
      linarith
    · have htzero : t = 0 := le_antisymm (not_lt.mp htpos) ht0
      rw [htzero]; linarith
  linarith

lemma hhat_zero (a : ℝ) : hhat a 0 = a / 4 := by
  unfold hhat Qc D; ring

lemma hSSI_zero (a : ℝ) : hSSI a 0 = a / 4 := by
  unfold hSSI Pc D; ring

lemma hasDerivAt_f (a d h : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    HasDerivAt (fun x => PiSSI a d x - PiLL a d)
      ((2 * AY d * (2 - d) ^ 4 * h - 4 * a * (1 - d) * (2 - d) ^ 3 * BY d) /
        (2 * (1 - d) * (1 + d) * D d ^ 2 * (2 - d) ^ 2)) h := by
  have heq : (fun x => PiSSI a d x - PiLL a d) =
      (fun x => fQuad a d x / (2 * (1 - d) * (1 + d) * D d ^ 2 * (2 - d) ^ 2)) :=
    funext (fun x => PiSSI_sub_PiLL_eq a d x hd0 hd1)
  rw [heq]
  unfold fQuad
  have h1 : HasDerivAt (fun x : ℝ => AY d * (2 - d) ^ 4 * x ^ 2 -
        4 * a * (1 - d) * (2 - d) ^ 3 * BY d * x + a ^ 2 * (1 - d) ^ 2 * C0red d)
      (((AY d * (2 - d) ^ 4) * (2 * h ^ 1) - (4 * a * (1 - d) * (2 - d) ^ 3 * BY d) * 1) + 0) h :=
    (((hasDerivAt_pow 2 h).const_mul (AY d * (2 - d) ^ 4)).sub
      ((hasDerivAt_id h).const_mul (4 * a * (1 - d) * (2 - d) ^ 3 * BY d))).add
      (hasDerivAt_const h (a ^ 2 * (1 - d) ^ 2 * C0red d))
  exact (h1.div_const _).congr_deriv (by ring)

lemma deriv_hhat_zero (a : ℝ) : HasDerivAt (fun d => hhat a d) (-a / 2) 0 := by
  have heq : (fun d => hhat a d) =
      (fun d => Qc a d / ((2 - d) ^ 2 * AY d)) := by
    funext d; unfold hhat AY; rfl
  rw [heq]
  have hBY : HasDerivAt BY (-459) 0 := by
    have hpoly : BY = (fun d : ℝ => 306 - 459 * d + 54 * d ^ 2 + 93 * d ^ 3 - 18 * d ^ 4 -
        5 * d ^ 5 + d ^ 6) := by funext d; unfold BY; ring
    rw [hpoly]
    have h1 := ((((((hasDerivAt_const (0 : ℝ) (306 : ℝ)).sub
      ((hasDerivAt_id (0 : ℝ)).const_mul 459)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 54)).add
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 93)).sub
      ((hasDerivAt_pow 4 (0 : ℝ)).const_mul 18)).sub
      ((hasDerivAt_pow 5 (0 : ℝ)).const_mul 5)).add
      (hasDerivAt_pow 6 (0 : ℝ))
    exact h1.congr_deriv (by norm_num)
  have hAY : HasDerivAt AY (-1224) 0 := by
    have hpoly : AY = (fun d : ℝ => 1224 - 1224 * d + 162 * d ^ 2 + 246 * d ^ 3 - 78 * d ^ 4 -
        12 * d ^ 5 + 5 * d ^ 6) := by funext d; unfold AY; ring
    rw [hpoly]
    have h1 := ((((((hasDerivAt_const (0 : ℝ) (1224 : ℝ)).sub
      ((hasDerivAt_id (0 : ℝ)).const_mul 1224)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 162)).add
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 246)).sub
      ((hasDerivAt_pow 4 (0 : ℝ)).const_mul 78)).sub
      ((hasDerivAt_pow 5 (0 : ℝ)).const_mul 12)).add
      ((hasDerivAt_pow 6 (0 : ℝ)).const_mul 5)
    exact h1.congr_deriv (by norm_num)
  have hD : HasDerivAt D (-81) 0 := by
    have hpoly : D = (fun d : ℝ => 102 - 81 * d + 9 * d ^ 2 + 8 * d ^ 3 - 2 * d ^ 4) := by
      funext d; unfold D; ring
    rw [hpoly]
    have h1 := ((((hasDerivAt_const (0 : ℝ) (102 : ℝ)).sub
      ((hasDerivAt_id (0 : ℝ)).const_mul 81)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 9)).add
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 8)).sub
      ((hasDerivAt_pow 4 (0 : ℝ)).const_mul 2)
    exact h1.congr_deriv (by norm_num)
  have hrad : HasDerivAt radH 30 0 := by
    have hpoly : radH = (fun d : ℝ => 72 + 30 * d - 32 * d ^ 2 - 4 * d ^ 3 + 3 * d ^ 4) := by
      funext d; unfold radH; ring
    rw [hpoly]
    have h1 := ((((hasDerivAt_const (0 : ℝ) (72 : ℝ)).add
      ((hasDerivAt_id (0 : ℝ)).const_mul 30)).sub
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 32)).sub
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 4)).add
      ((hasDerivAt_pow 4 (0 : ℝ)).const_mul 3)
    exact h1.congr_deriv (by norm_num)
  have hsqrt : HasDerivAt (fun d => Real.sqrt (radH d)) (30 / (2 * Real.sqrt (radH 0))) 0 :=
    hrad.sqrt (by unfold radH; norm_num)
  have hterm1 : HasDerivAt (fun d => 2 * (2 - d) * BY d) (-2448) 0 := by
    have h2m : HasDerivAt (fun d : ℝ => 2 * (2 - d)) (-2) 0 :=
      (((hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub (hasDerivAt_id 0)).const_mul 2).congr_deriv (by norm_num)
    exact (h2m.mul hBY).congr_deriv (by unfold BY; norm_num)
  have hterm2 : HasDerivAt (fun d => d * Real.sqrt 2 * Real.sqrt (radH d) * D d) 1224 0 := by
    have h1 : HasDerivAt (fun d : ℝ => d * Real.sqrt 2) (Real.sqrt 2) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const (Real.sqrt 2)).congr_deriv (by ring)
    have h2 := (h1.mul hsqrt).mul hD
    refine h2.congr_deriv ?_
    have hsq : Real.sqrt 2 * Real.sqrt 72 = 12 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have : (2 : ℝ) * 72 = 12 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    have hrad0 : radH 0 = 72 := by unfold radH; norm_num
    have hD0 : D 0 = 102 := by unfold D; norm_num
    simp only [Pi.mul_apply, hrad0, hD0]
    linear_combination 102 * hsq
  have hQ : HasDerivAt (fun d => Qc a d) (-4896 * a) 0 := by
    have hQeq : (fun d => Qc a d) =
        (fun d => a * (1 - d) * (2 * (2 - d) * BY d - d * Real.sqrt 2 * Real.sqrt (radH d) * D d)) := by
      funext d; unfold Qc BY radH; rfl
    rw [hQeq]
    have ha1 : HasDerivAt (fun d : ℝ => a * (1 - d)) (-a) 0 :=
      (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).const_mul a).congr_deriv (by ring)
    exact (ha1.mul (hterm1.sub hterm2)).congr_deriv (by simp only [Pi.sub_apply]; unfold BY D radH; ring)
  have hden : HasDerivAt (fun d : ℝ => (2 - d) ^ 2 * AY d) (-9792) 0 := by
    have h2m : HasDerivAt (fun d : ℝ => 2 - d) (-1) 0 :=
      ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub (hasDerivAt_id 0)).congr_deriv (by norm_num)
    have h2m2 : HasDerivAt (fun d : ℝ => (2 - d) ^ 2) (-4) 0 :=
      (h2m.pow 2).congr_deriv (by norm_num)
    exact (h2m2.mul hAY).congr_deriv (by unfold AY; norm_num)
  have hdiv := hQ.div hden (by unfold AY; norm_num)
  exact hdiv.congr_deriv (by unfold Qc AY D; ring)

end LongShortSI.HhatAux

theorem solution :
    ∃ dhat : ℝ, 0 < dhat ∧ dhat < 1 ∧ ∀ a : ℝ, 0 < a →
      (∀ d, 0 ≤ d → d < 1 →
        StrictConvexOn ℝ Set.univ (fun h => PiSSI a d h - PiLL a d) ∧
        PiSSI a d (hhat a d) - PiLL a d = 0 ∧
        hhat a d ≤ hSSI a d ∧ (0 < d → hhat a d < hSSI a d) ∧
        (0 < d → deriv (fun h => PiSSI a d h - PiLL a d) (hhat a d) < 0) ∧
        (∀ h, h < hhat a d → PiLL a d < PiSSI a d h) ∧
        (∀ h, hhat a d < h → h < hSSI a d → PiSSI a d h < PiLL a d)) ∧
      deriv (fun d => hhat a d) 0 < 0 ∧ hhat a 0 = hSSI a 0 ∧ 0 < hSSI a 0 ∧
      hhat a dhat = 0 ∧ (∀ d, dhat < d → d < 1 → hhat a d < 0) ∧
      (∀ d, dhat < d → d < 1 → ∀ h, 0 ≤ h → h < hSSI a d → PiSSI a d h < PiLL a d) := by
  open LongShortSI.HhatAux in
  rcases exists_dhat with ⟨dhat, hdhat0, hdhat_half, hC0_dhat⟩
  have hdhat1 : dhat < 1 := by linarith
  refine ⟨dhat, hdhat0, hdhat1, fun a ha => ?_⟩
  have hmain : ∀ d, 0 ≤ d → d < 1 →
      StrictConvexOn ℝ Set.univ (fun h => PiSSI a d h - PiLL a d) ∧
      PiSSI a d (hhat a d) - PiLL a d = 0 ∧
      hhat a d ≤ hSSI a d ∧ (0 < d → hhat a d < hSSI a d) ∧
      (0 < d → deriv (fun h => PiSSI a d h - PiLL a d) (hhat a d) < 0) ∧
      (∀ h, h < hhat a d → PiLL a d < PiSSI a d h) ∧
      (∀ h, hhat a d < h → h < hSSI a d → PiSSI a d h < PiLL a d) := by
    intro d hd0 hd1
    have hden := denom_pos hd0 hd1
    have hAY := AY_pos hd0 hd1
    have hD := D_pos hd0 hd1
    have hrad := radH_pos hd0 hd1
    have h2m : 0 < 2 - d := by linarith
    have h1m : 0 < 1 - d := by linarith
    have hsc := strictConvex_f a d hd0 hd1
    have hroot : PiSSI a d (hhat a d) - PiLL a d = 0 := by
      rw [PiSSI_sub_PiLL_eq a d _ hd0 hd1, fQuad_factor a d _ hd0 hd1]
      simp
    have hr2_ge : hhat a d ≤ a * (1 - d) * (2 * (2 - d) * BY d + d * Real.sqrt 2 * Real.sqrt (radH d) * D d) /
        ((2 - d) ^ 2 * AY d) := by
      rw [hhat_eq_formula]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h0 : 0 ≤ d * Real.sqrt 2 * Real.sqrt (radH d) * D d := by positivity
      have ha1 : 0 < a * (1 - d) := by positivity
      nlinarith
    have hlt_hSSI : 0 < d → hhat a d < hSSI a d := by
      intro hdpos
      have hfneg := f_at_hSSI_neg ha hdpos hd1
      rw [PiSSI_sub_PiLL_eq a d _ hd0 hd1, fQuad_factor a d _ hd0 hd1] at hfneg
      have hprod_neg : (hSSI a d - hhat a d) *
          (hSSI a d - a * (1 - d) * (2 * (2 - d) * BY d + d * Real.sqrt 2 * Real.sqrt (radH d) * D d) /
            ((2 - d) ^ 2 * AY d)) < 0 := by
        have hpos : 0 < AY d * (2 - d) ^ 4 / (2 * (1 - d) * (1 + d) * D d ^ 2 * (2 - d) ^ 2) := by
          positivity
        have hrew : AY d * (2 - d) ^ 4 * (hSSI a d - hhat a d) *
            (hSSI a d - a * (1 - d) * (2 * (2 - d) * BY d + d * Real.sqrt 2 * Real.sqrt (radH d) * D d) /
              ((2 - d) ^ 2 * AY d)) / (2 * (1 - d) * (1 + d) * D d ^ 2 * (2 - d) ^ 2) =
            (AY d * (2 - d) ^ 4 / (2 * (1 - d) * (1 + d) * D d ^ 2 * (2 - d) ^ 2)) *
              ((hSSI a d - hhat a d) *
                (hSSI a d - a * (1 - d) * (2 * (2 - d) * BY d + d * Real.sqrt 2 * Real.sqrt (radH d) * D d) /
                  ((2 - d) ^ 2 * AY d))) := by ring
        rw [hrew] at hfneg
        nlinarith
      by_contra hle; push Not at hle
      have h1 : hSSI a d - hhat a d ≤ 0 := by linarith
      have h2 : hSSI a d - a * (1 - d) * (2 * (2 - d) * BY d + d * Real.sqrt 2 * Real.sqrt (radH d) * D d) /
          ((2 - d) ^ 2 * AY d) ≤ 0 := by linarith
      nlinarith
    have hle_hSSI : hhat a d ≤ hSSI a d := by
      rcases eq_or_lt_of_le hd0 with rfl | hdpos
      · rw [hhat_zero, hSSI_zero]
      · exact (hlt_hSSI hdpos).le
    have hderiv_neg : 0 < d → deriv (fun h => PiSSI a d h - PiLL a d) (hhat a d) < 0 := by
      intro hdpos
      rw [(hasDerivAt_f a d (hhat a d) hd0 hd1).deriv, hhat_eq_formula]
      have hnum : 2 * AY d * (2 - d) ^ 4 *
          (a * (1 - d) * (2 * (2 - d) * BY d - d * Real.sqrt 2 * Real.sqrt (radH d) * D d) /
            ((2 - d) ^ 2 * AY d)) - 4 * a * (1 - d) * (2 - d) ^ 3 * BY d =
          -(2 * a * (1 - d) * (2 - d) ^ 2 * d * Real.sqrt 2 * Real.sqrt (radH d) * D d) := by
        field_simp [hAY.ne', h2m.ne']; ring
      rw [hnum]
      have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsqR : 0 < Real.sqrt (radH d) := Real.sqrt_pos.mpr hrad
      have hpos : 0 < 2 * a * (1 - d) * (2 - d) ^ 2 * d * Real.sqrt 2 * Real.sqrt (radH d) * D d := by
        positivity
      exact div_neg_of_neg_of_pos (by linarith) hden
    have hbelow : ∀ h, h < hhat a d → PiLL a d < PiSSI a d h := by
      intro h hh
      suffices 0 < PiSSI a d h - PiLL a d by linarith
      rw [PiSSI_sub_PiLL_eq a d h hd0 hd1, fQuad_factor a d h hd0 hd1]
      apply div_pos _ hden
      have h1 : h - hhat a d < 0 := by linarith
      have h2 : h - a * (1 - d) * (2 * (2 - d) * BY d + d * Real.sqrt 2 * Real.sqrt (radH d) * D d) /
          ((2 - d) ^ 2 * AY d) < 0 := by linarith
      have hprod : 0 < (h - hhat a d) *
          (h - a * (1 - d) * (2 * (2 - d) * BY d + d * Real.sqrt 2 * Real.sqrt (radH d) * D d) /
            ((2 - d) ^ 2 * AY d)) := mul_pos_of_neg_of_neg h1 h2
      have hpos : 0 < AY d * (2 - d) ^ 4 := by positivity
      linarith [mul_pos hpos hprod]
    have hbetween : ∀ h, hhat a d < h → h < hSSI a d → PiSSI a d h < PiLL a d := by
      intro h hh1 hh2
      have hdpos : 0 < d := by
        rcases eq_or_lt_of_le hd0 with rfl | hdpos
        · rw [hhat_zero] at hh1; rw [hSSI_zero] at hh2; linarith
        · exact hdpos
      have hfneg := f_at_hSSI_neg ha hdpos hd1
      set t := (h - hhat a d) / (hSSI a d - hhat a d)
      have hgap : 0 < hSSI a d - hhat a d := by linarith
      have ht0 : 0 < t := div_pos (by linarith) hgap
      have ht1 : 0 < 1 - t := by
        have : t < 1 := (div_lt_one hgap).mpr (by linarith)
        linarith
      have hcomb : (1 - t) * hhat a d + t * hSSI a d = h := by
        simp only [t]; field_simp [hgap.ne']; ring
      have hcv := hsc.2 (Set.mem_univ (hhat a d)) (Set.mem_univ (hSSI a d))
        (by linarith : hhat a d ≠ hSSI a d) ht1 ht0 (by ring)
      simp only [smul_eq_mul] at hcv
      rw [hcomb, hroot, mul_zero, zero_add] at hcv
      have : t * (PiSSI a d (hSSI a d) - PiLL a d) < 0 := mul_neg_of_pos_of_neg ht0 hfneg
      linarith
    exact ⟨hsc, hroot, hle_hSSI, hlt_hSSI, hderiv_neg, hbelow, hbetween⟩
  have hhhat_dhat : hhat a dhat = 0 := by
    rw [hhat_eq_formula]
    have hBY : 0 < BY dhat := BY_pos_half hdhat0.le hdhat_half.le
    have hdisc := disc_id dhat
    rw [hC0_dhat, mul_zero, sub_zero] at hdisc
    have hsq : (dhat * Real.sqrt 2 * Real.sqrt (radH dhat) * D dhat) ^ 2 =
        (2 * (2 - dhat) * BY dhat) ^ 2 := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsqR : Real.sqrt (radH dhat) ^ 2 = radH dhat := Real.sq_sqrt (radH_pos hdhat0.le hdhat1).le
      calc (dhat * Real.sqrt 2 * Real.sqrt (radH dhat) * D dhat) ^ 2
          = dhat ^ 2 * Real.sqrt 2 ^ 2 * Real.sqrt (radH dhat) ^ 2 * D dhat ^ 2 := by ring
        _ = 2 * dhat ^ 2 * radH dhat * D dhat ^ 2 := by rw [hsq2, hsqR]; ring
        _ = (2 * (2 - dhat) * BY dhat) ^ 2 := hdisc.symm
    have hnonneg1 : 0 ≤ dhat * Real.sqrt 2 * Real.sqrt (radH dhat) * D dhat := by
      have := D_pos hdhat0.le hdhat1; positivity
    have hnonneg2 : 0 ≤ 2 * (2 - dhat) * BY dhat := by
      have : 0 < 2 - dhat := by linarith
      positivity
    have heq : 2 * (2 - dhat) * BY dhat = dhat * Real.sqrt 2 * Real.sqrt (radH dhat) * D dhat := by
      nlinarith
    rw [heq, sub_self, mul_zero, zero_div]
  have hhhat_neg : ∀ d, dhat < d → d < 1 → hhat a d < 0 := by
    intro d hdd hd1
    have hd0 : 0 ≤ d := by linarith
    have hC0_neg : C0red d < 0 := by
      have hanti := C0red_strictAnti ⟨hdhat0.le, hdhat1.le⟩ ⟨hd0, hd1.le⟩ hdd
      linarith
    rw [hhat_eq_formula]
    have hAY := AY_pos hd0 hd1
    have h2m : 0 < 2 - d := by linarith
    have h1m : 0 < 1 - d := by linarith
    apply div_neg_of_neg_of_pos _ (by positivity)
    suffices 2 * (2 - d) * BY d < d * Real.sqrt 2 * Real.sqrt (radH d) * D d by
      have : 0 < a * (1 - d) := by positivity
      nlinarith
    have hD := D_pos hd0 hd1
    have hrad := radH_pos hd0 hd1
    have hrhs : 0 ≤ d * Real.sqrt 2 * Real.sqrt (radH d) * D d := by positivity
    have hdisc := disc_id d
    have hsq : (2 * (2 - d) * BY d) ^ 2 < (d * Real.sqrt 2 * Real.sqrt (radH d) * D d) ^ 2 := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsqR : Real.sqrt (radH d) ^ 2 = radH d := Real.sq_sqrt hrad.le
      have hR : (d * Real.sqrt 2 * Real.sqrt (radH d) * D d) ^ 2 = 2 * d ^ 2 * radH d * D d ^ 2 := by
        calc (d * Real.sqrt 2 * Real.sqrt (radH d) * D d) ^ 2
            = d ^ 2 * Real.sqrt 2 ^ 2 * Real.sqrt (radH d) ^ 2 * D d ^ 2 := by ring
          _ = 2 * d ^ 2 * radH d * D d ^ 2 := by rw [hsq2, hsqR]; ring
      rw [hR]
      nlinarith [mul_neg_of_pos_of_neg hAY hC0_neg]
    nlinarith
  refine ⟨hmain, ?_, ?_, ?_, hhhat_dhat, hhhat_neg, ?_⟩
  · rw [(deriv_hhat_zero a).deriv]; linarith
  · rw [hhat_zero, hSSI_zero]
  · rw [hSSI_zero]; linarith
  · intro d hdd hd1 h hh0 hhSSI
    have hneg := hhhat_neg d hdd hd1
    exact (hmain d (by linarith) hd1).2.2.2.2.2.2 h (by linarith) hhSSI
