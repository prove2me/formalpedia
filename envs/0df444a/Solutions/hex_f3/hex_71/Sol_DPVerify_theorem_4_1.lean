-- Prove2me | solution 1 for DPVerify.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-09T04:25:12.682836+00:00
-- url     : https://prove2.me/submissions/5332c641-68f5-4fe6-9a36-4e5c4db15bbb

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Definitions.hex_92.hex_4a.Def_DPVerify_OneRoundProtocol_IsDP
import Definitions.hex_41.hex_66.Def_DPVerify_AMProtocol_IsDP
import Mathlib.FieldTheory.Finite.GaloisField
import Theorems.hex_54.hex_91.Thm_DPVerify_integral_bound
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Theorems.hex_16.hex_70.Thm_DPVerify_expected_tv_le_disagreement
import Mathlib.Analysis.Real.Pi.Bounds
import Definitions.hex_61.hex_bc.Def_DPVerify_RandAlg
import Definitions.hex_18.hex_6d.Def_DPVerify_IsReplicableAt
import Definitions.hex_26.hex_a9.Def_DPVerify_OneRoundProtocol
import Definitions.hex_ce.hex_6e.Def_DPVerify_AMProtocol

set_option autoImplicit false

/- DPHockey -/
open scoped BigOperators
namespace DPBridge

/-- Finite approximate privacy, in a form that counts the total excess
above the multiplicative guarantee. -/
def RowDP {Y : Type} (p q : Y → ℝ) (M δ : ℝ) : Prop :=
  ∀ s : Finset Y, (∑ y ∈ s, p y) ≤ M*(∑ y ∈ s, q y)+δ

theorem RowDP.hockey {Y : Type} [Fintype Y] (p q : Y → ℝ) (M δ : ℝ)
    (h : RowDP p q M δ) :
    ∑ y, max (p y - M*q y) 0 ≤ δ := by
  classical
  let S : Finset Y := Finset.univ.filter (fun y => 0 ≤ p y - M*q y)
  have he : (∑ y, max (p y-M*q y) 0) = ∑ y ∈ S, (p y-M*q y) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    split_ifs with h
    · exact max_eq_left h
    · exact max_eq_right (le_of_not_ge h)
  rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith [h S]

theorem RowDP.reverse_deficit {Y : Type} [Fintype Y] (p q : Y → ℝ) (ε δ : ℝ)
    (h : RowDP q p (Real.exp ε) δ) :
    ∑ y, max (Real.exp (-ε)*q y - p y) 0 ≤ Real.exp (-ε)*δ := by
  have hh := mul_le_mul_of_nonneg_left (RowDP.hockey q p (Real.exp ε) δ h) (Real.exp_nonneg (-ε))
  have hunit : Real.exp (-ε)*Real.exp ε = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [Finset.mul_sum] at hh
  calc
    (∑ y, max (Real.exp (-ε)*q y - p y) 0) =
        ∑ y, Real.exp (-ε)*max (q y - Real.exp ε*p y) 0 := by
      apply Finset.sum_congr rfl
      intro y _
      rw [mul_max_of_nonneg _ _ (Real.exp_nonneg _), mul_zero, mul_sub, ← mul_assoc, hunit, one_mul]
    _ ≤ _ := hh


theorem RowDP.right_average {X Y : Type} [Fintype X] (q : X → Y → ℝ)
    (p : Y → ℝ) (w : X → ℝ) (M δ : ℝ)
    (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1)
    (h : ∀ x, RowDP p (q x) M δ) :
    RowDP p (fun y => ∑ x, w x*q x y) M δ := by
  intro S
  have hc : ∑ x, w x*(∑ y ∈ S, p y) ≤
      ∑ x, w x*(M*(∑ y ∈ S, q x y)+δ) :=
    Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x S) (hw x))
  rw [← Finset.sum_mul, h1, one_mul] at hc
  simp only [mul_add, Finset.sum_add_distrib] at hc
  rw [← Finset.sum_mul, h1, one_mul] at hc
  convert hc using 2
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum]
  ring

theorem RowDP.left_average {X Y : Type} [Fintype X] (p : X → Y → ℝ)
    (q : Y → ℝ) (w : X → ℝ) (M δ : ℝ)
    (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1)
    (h : ∀ x, RowDP (p x) q M δ) :
    RowDP (fun y => ∑ x, w x*p x y) q M δ := by
  intro S
  rw [Finset.sum_comm]
  calc
    _ = ∑ x, w x*(∑ y ∈ S, p x y) := by
      simp only [Finset.mul_sum]
    _ ≤ ∑ x, w x*(M*(∑ y ∈ S, q y)+δ) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x S) (hw x)
    _ = _ := by rw [← Finset.sum_mul, h1, one_mul]

end DPBridge

/- DPClipJoint -/
open scoped BigOperators
namespace DPBridge

noncomputable def clipAtom (ε p q : ℝ) : ℝ :=
  min (Real.exp ε*q) (max (Real.exp (-ε)*q) p)

theorem clipAtom_mem {ε p q : ℝ} (he : 0 ≤ ε) (hq : 0 ≤ q) :
    Real.exp (-ε)*q ≤ clipAtom ε p q ∧ clipAtom ε p q ≤ Real.exp ε*q := by
  have hh := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (show -ε ≤ ε by linarith)) hq
  exact ⟨le_min hh (le_max_left _ _), min_le_left _ _⟩

theorem clipAtom_error {ε p q : ℝ} (he : 0 ≤ ε) (hq : 0 ≤ q) :
    |p-clipAtom ε p q| = max (p-Real.exp ε*q) 0 + max (Real.exp (-ε)*q-p) 0 := by
  have hh := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (show -ε ≤ ε by linarith)) hq
  by_cases hL : p ≤ Real.exp (-ε)*q
  · rw [clipAtom,max_eq_left hL,min_eq_right hh,
      abs_of_nonpos (sub_nonpos.mpr hL),max_eq_right (sub_nonpos.mpr (hL.trans hh)),
      max_eq_left (sub_nonneg.mpr hL)]
    ring
  · rw [clipAtom,max_eq_right (le_of_not_ge hL),max_eq_right (sub_nonpos.mpr (le_of_not_ge hL))]
    by_cases hU : p ≤ Real.exp ε*q
    · simp [min_eq_right hU,max_eq_right (sub_nonpos.mpr hU)]
    · simp [min_eq_left (le_of_not_ge hU),max_eq_left (sub_nonneg.mpr (le_of_not_ge hU)),
        abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hU))]

theorem clipAtom_mass {J : Type} [Fintype J] (p q : J → ℝ)
    {ε δ : ℝ} (he : 0 ≤ ε) (hd : 0 ≤ δ) (hq : ∀ i, 0 ≤ q i)
    (h₁ : RowDP p q (Real.exp ε) δ) (h₂ : RowDP q p (Real.exp ε) δ) :
    ∑ i, |p i-clipAtom ε (p i) (q i)| ≤ 2*δ := by
  simp_rw [clipAtom_error he (hq _), Finset.sum_add_distrib]
  have hU := RowDP.hockey p q (Real.exp ε) δ h₁
  have hL := RowDP.reverse_deficit p q ε δ h₂
  have hE := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr he)) hd
  linarith

/-- Clip accept and reject masses separately. The selected reply may depend on
the public seed; the same message-wise error envelope works for every seed. -/
theorem clipped_joint_envelope {M A : Type} [Fintype M] [Fintype A] [Nonempty A]
    (p q : M → A → Bool → ℝ) {ε δ : ℝ} (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (hq : ∀ m a z, 0 ≤ q m a z)
    (h₁ : ∀ f : M → A, RowDP (fun i : M × Bool => p i.1 (f i.1) i.2)
      (fun i => q i.1 (f i.1) i.2) (Real.exp ε) δ)
    (h₂ : ∀ f : M → A, RowDP (fun i : M × Bool => q i.1 (f i.1) i.2)
      (fun i => p i.1 (f i.1) i.2) (Real.exp ε) δ) :
    ∃ B : M → ℝ, (∀ m, 0 ≤ B m) ∧ (∑ m, B m) ≤ 2*δ ∧
      ∀ m a,
        (∑ z, |p m a z - clipAtom ε (p m a z) (q m a z)|) ≤ B m ∧
        |(∑ z, p m a z) - (∑ z, clipAtom ε (p m a z) (q m a z))| ≤ B m := by
  classical
  let d (m : M) (a : A) := ∑ z, |p m a z - clipAtom ε (p m a z) (q m a z)|
  have hm (m : M) : ∃ a : A, ∀ b : A, d m b ≤ d m a := by
    obtain ⟨a, _, h⟩ := Finset.exists_max_image (Finset.univ : Finset A) (d m) Finset.univ_nonempty
    exact ⟨a, fun b => h b (Finset.mem_univ b)⟩
  choose f hf using hm
  let B m := d m (f m)
  have hc := clipAtom_mass (fun i : M × Bool => p i.1 (f i.1) i.2)
    (fun i => q i.1 (f i.1) i.2) he hd (fun i => hq i.1 (f i.1) i.2) (h₁ f) (h₂ f)
  rw [Fintype.sum_prod_type] at hc
  refine ⟨B,fun m => Finset.sum_nonneg fun z _ => abs_nonneg _, hc, fun m a => ⟨hf m a,?_⟩⟩
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans (hf m a)

theorem clipAtom_sum_mem {F : Type} [Fintype F] (p q : F → ℝ) {ε : ℝ}
    (he : 0 ≤ ε) (hq : ∀ z, 0 ≤ q z) :
    Real.exp (-ε)*(∑ z, q z) ≤ ∑ z, clipAtom ε (p z) (q z) ∧
    (∑ z, clipAtom ε (p z) (q z)) ≤ Real.exp ε*(∑ z, q z) := by
  simp only [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun z _ => (clipAtom_mem he (hq z)).1),
    Finset.sum_le_sum (fun z _ => (clipAtom_mem he (hq z)).2)⟩

end DPBridge

/- DPJointGate -/
open scoped BigOperators
namespace DPBridge

/-- Acceptance as a function of total message mass p and accepted mass q.
Here v is the squared, rescaled public hash value. -/
noncomputable def jointGate (v p q : ℝ) : ℝ := p*q/(v+p^2)

private theorem jointGate_lip_of_le {v p p' q q' : ℝ}
    (hv : 0 < v) (hp' : 0 ≤ p') (hp : p' ≤ p) (hq' : 0 ≤ q') (hq'p' : q' ≤ p') :
    |jointGate v p q-jointGate v p' q'| ≤
      (p/(v+p^2))*(|p-p'|+|q-q'|) := by
  let d := v+p^2
  let e := v+p'^2
  have hd : 0 < d := by dsimp [d]; positivity
  have he : 0 < e := by dsimp [e]; positivity
  have hp0 : 0 ≤ p := hp'.trans hp
  have hde : d*e ≠ 0 := (mul_pos hd he).ne'
  have hh : p/d - p'/e = (p-p')*(v-p*p')/(d*e) := by
    field_simp [hd.ne',he.ne']
    dsimp [d,e]
    ring
  have hvp : 0 ≤ v+p*p' := by positivity
  have ha : |v-p*p'| ≤ v+p*p' := by
    rw [abs_le]
    constructor <;> nlinarith only [hv, mul_nonneg hp0 hp']
  have hb : q'*(v+p*p') ≤ p*e := by
    calc
      _ ≤ p'*(v+p*p') := mul_le_mul_of_nonneg_right hq'p' hvp
      _ ≤ _ := by
        dsimp [e]
        nlinarith only [mul_le_mul_of_nonneg_left hp hv.le]
  have hK : 0 ≤ p/d := div_nonneg hp0 hd.le
  have hAV : q'*|p/d-p'/e| ≤ (p/d)*|p-p'| := by
    rw [hh, abs_div, abs_of_pos (mul_pos hd he), abs_mul]
    have h := (mul_le_mul_of_nonneg_left ha hq').trans hb
    have H := mul_le_mul_of_nonneg_right h (abs_nonneg (p-p'))
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (mul_pos hd he)).2
    have hc : p / d * |p-p'| * (d*e) = p*e*|p-p'| := by
      field_simp [hd.ne']
    rw [hc]
    nlinarith only [H]
  have heq : jointGate v p q-jointGate v p' q' =
      (p/d)*(q-q')+q'*(p/d-p'/e) := by unfold jointGate d e; ring
  calc
    _ = |(p/d)*(q-q')+q'*(p/d-p'/e)| := by rw [heq]
    _ ≤ |(p/d)*(q-q')|+|q'*(p/d-p'/e)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul,abs_of_nonneg hK,abs_of_nonneg hq']
      linarith only [hAV,show p/d*(|p-p'|+|q-q'|)=p/d*|p-p'|+p/d*|q-q'| by ring]

theorem jointGate_lipschitz {v p p' q q' : ℝ}
    (hv : 0 < v) (hp : 0 ≤ p) (hp' : 0 ≤ p') (hq : 0 ≤ q) (hq' : 0 ≤ q')
    (hqP : q ≤ p) (hqP' : q' ≤ p') :
    |jointGate v p q-jointGate v p' q'| ≤
      (max p p'/(v+(max p p')^2))*(|p-p'|+|q-q'|) := by
  rcases le_total p' p with h|h
  · rw [max_eq_left h]
    exact jointGate_lip_of_le hv hp' h hq' hqP'
  · rw [max_eq_right h, abs_sub_comm (jointGate v p q), abs_sub_comm p, abs_sub_comm q]
    exact jointGate_lip_of_le hv hp h hq hqP

end DPBridge

/- DPAdaptiveGateError -/
open scoped BigOperators
namespace DPBridge

noncomputable def gateTotal (v p : ℝ) : ℝ := p^2/(v+p^2)

theorem gateTotal_mono {v x y : ℝ} (hv : 0 < v) (hx : 0 ≤ x) (hxy : x ≤ y) :
    gateTotal v x ≤ gateTotal v y := by
  unfold gateTotal
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 2) hv.le
  nlinarith only [hc]

theorem jointGate_nonnegative {v p q : ℝ} (hv : 0 < v) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ jointGate v p q := by
  unfold jointGate
  positivity

theorem jointGate_le_total {v p q : ℝ} (hv : 0 < v) (hp : 0 ≤ p) (hq : q ≤ p) :
    jointGate v p q ≤ gateTotal v p := by
  unfold jointGate gateTotal
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left hq hp

/-- A seed-independent error envelope: even if the altered masses depend on
the public seed, the right side depends only on the unaltered mass and the
per-message error budget. The integral of either branch is at most 3κπB
when the public hash is uniform and v is its square divided by κ². -/
noncomputable def seedError (v p B : ℝ) : ℝ :=
  if p ≤ 2*B then gateTotal v (p+B) else 3*B*(p/(v+p^2))

theorem adaptive_gate_error {v p q p' q' B : ℝ}
    (hv : 0 < v) (hp : 0 ≤ p) (hp' : 0 ≤ p') (hq : 0 ≤ q) (hq' : 0 ≤ q')
    (hqP : q ≤ p) (hqP' : q' ≤ p') (hB : 0 ≤ B)
    (hP : |p-p'| ≤ B) (hQ : |q-q'| ≤ B) :
    |jointGate v p q - jointGate v p' q'| ≤ seedError v p B := by
  have hpB : p' ≤ p+B := by linarith [(abs_le.mp hP).1]
  by_cases h : p ≤ 2*B
  · rw [seedError,if_pos h,abs_le]
    have h1 : jointGate v p q ≤ gateTotal v (p+B) := (jointGate_le_total hv hp hqP).trans (gateTotal_mono hv hp (by linarith))
    have h2 := (jointGate_le_total hv hp' hqP').trans (gateTotal_mono hv hp' hpB)
    have h0 := jointGate_nonnegative hv hp hq
    have h0' := jointGate_nonnegative hv hp' hq'
    exact ⟨by linarith, by linarith⟩
  · rw [seedError,if_neg h]
    let m := max p p'
    let d := v+p^2
    have hpm : p ≤ m := le_max_left ..
    have hm : 0 ≤ m := hp.trans hpm
    have hm1 : m ≤ p+B := max_le (by linarith) hpB
    have hm2 : m ≤ (3/2)*p := by linarith
    have hD : 0 < d := by dsimp [d]; positivity
    have hDen : d ≤ v+m^2 := by
      dsimp [d]
      linarith only [pow_le_pow_left₀ hp hpm 2]
    have hcoef : m/(v+m^2) ≤ (3/2)*(p/d) := by
      calc
        _ ≤ m/d := div_le_div_of_nonneg_left hm hD hDen
        _ ≤ ((3/2)*p)/d := div_le_div_of_nonneg_right hm2 hD.le
        _ = _ := by ring
    have hcoef0 : 0 ≤ m/(v+m^2) := by positivity
    have hdiff := jointGate_lipschitz hv hp hp' hq hq' hqP hqP'
    calc
      _ ≤ (m/(v+m^2))*(|p-p'|+|q-q'|) := hdiff
      _ ≤ (m/(v+m^2))*(2*B) := mul_le_mul_of_nonneg_left (by linarith) hcoef0
      _ ≤ (3/2)*(p/d)*(2*B) := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = _ := by unfold d; ring

/-- Average the seed-independent envelope using a bound on the mean of the
Cauchy kernel; the two branch choices no longer depend on the seed. -/
theorem seedError_average {U : Type} [Fintype U]
    (w v : U → ℝ) (hw : ∀ u, 0 ≤ w u) (hv : ∀ u, 0 < v u)
    (C : ℝ) (hC : 0 ≤ C)
    (hK : ∀ p : ℝ, 0 ≤ p → ∑ u, w u * (p/(v u+p^2)) ≤ C)
    (p B : ℝ) (hp : 0 ≤ p) (hB : 0 ≤ B) :
    ∑ u, w u * seedError (v u) p B ≤ 3*C*B := by
  by_cases h : p ≤ 2*B
  · simp only [seedError,if_pos h,gateTotal]
    have hh := hK (p+B) (by positivity)
    have he : (∑ u, w u * ((p+B)^2/(v u+(p+B)^2))) =
        (p+B)*(∑ u, w u*((p+B)/(v u+(p+B)^2))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring
    rw [he]
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
    have h := mul_le_mul_of_nonneg_right (show p+B ≤ 3*B by linarith) hC
    nlinarith only [h]
  · simp only [seedError, if_neg h]
    have he : (∑ u, w u * (3*B*(p/(v u+p^2)))) =
        3*B*(∑ u, w u*(p/(v u+p^2))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left (hK p hp) (show 0 ≤ 3*B by positivity)]

end DPBridge

/- DPJointGatePrivacy -/
namespace DPBridge

/-- Two-sided bounds on both original decision masses yield fourfold
multiplicative privacy for either output of the public acceptance gate. -/
theorem jointGate_privacy {v q r q' r' E : ℝ} (hv : 0 < v) (hE : 1 ≤ E)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hq' : 0 ≤ q') (hr' : 0 ≤ r')
    (hqf : q ≤ E*q') (hqr : q' ≤ E*q) (hrf : r ≤ E*r') (hrr : r' ≤ E*r) :
    jointGate v (q+r) q ≤ E^4*jointGate v (q'+r') q' ∧
    1-jointGate v (q+r) q ≤ E^4*(1-jointGate v (q'+r') q') := by
  let p := q+r
  let p' := q'+r'
  have hp0 : 0 ≤ p := add_nonneg hq hr
  have hp0' : 0 ≤ p' := add_nonneg hq' hr'
  have pf : p ≤ E*p' := by dsimp [p,p']; linarith
  have pr : p' ≤ E*p := by dsimp [p,p']; linarith
  change jointGate v p q ≤ E^4*jointGate v p' q' ∧ 1-jointGate v p q ≤ E^4*(1-jointGate v p' q')
  have E0 : 0 ≤ E := by linarith
  have E2 : 1 ≤ E^2 := by nlinarith [mul_le_mul_of_nonneg_right hE E0]
  have E4 : E^2 ≤ E^4 := by nlinarith [mul_le_mul_of_nonneg_right E2 (sq_nonneg E)]
  by_cases hp : p = 0
  · have hp' : p' = 0 := by rw [hp,mul_zero] at pr; exact le_antisymm pr hp0'
    simp [hp,hp',jointGate,show 1 ≤ E^4 by linarith]
  have hP : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
  have hP' : 0 < p' := by
    by_contra! h
    have H := mul_nonpos_of_nonneg_of_nonpos E0 h
    linarith
  have hD : 0 < v+p^2 := by positivity
  have hD' : 0 < v+p'^2 := by positivity
  let G := gateTotal v p
  let G' := gateTotal v p'
  have G0 : 0 ≤ G := by unfold G gateTotal; positivity
  have G0' : 0 ≤ G' := by unfold G' gateTotal; positivity
  have Grej : 1-G = v/(v+p^2) := by
    unfold G gateTotal
    field_simp [hD.ne']
    ring
  have Grej' : 1-G' = v/(v+p'^2) := by
    unfold G' gateTotal
    field_simp [hD'.ne']
    ring
  have GF : G ≤ E^2*G' := by
    by_cases h : p ≤ p'
    · exact (gateTotal_mono hv hp0 h).trans (by simpa using mul_le_mul_of_nonneg_right E2 G0')
    · have hpp := pow_le_pow_left₀ hp0' (le_of_not_ge h) 2
      have hEe := pow_le_pow_left₀ hp0 pf 2
      calc
        G ≤ p^2/(v+p'^2) := div_le_div_of_nonneg_left (sq_nonneg p) hD' (by linarith)
        _ ≤ (E*p')^2/(v+p'^2) := div_le_div_of_nonneg_right hEe hD'.le
        _ = E^2*G' := by unfold G' gateTotal; ring
  have GR : 1-G ≤ E^2*(1-G') := by
    rw [Grej,Grej']
    have hpp := pow_le_pow_left₀ hp0' pr 2
    have hden : v+p'^2 ≤ E^2*(v+p^2) := by
      nlinarith only [hpp,mul_le_mul_of_nonneg_right E2 hv.le]
    -- Cross-multiply to keep the direction independent of the value of v.
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hD hD').2
    nlinarith only [mul_le_mul_of_nonneg_left hden hv.le]
  have Q : q/p ≤ E^2*(q'/p') := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hP hP').2
    calc
      q*p' ≤ E*q'*p' := mul_le_mul_of_nonneg_right hqf hp0'
      _ ≤ E*q'*(E*p) := mul_le_mul_of_nonneg_left pr (mul_nonneg E0 hq')
      _ = _ := by ring
  have R : r/p ≤ E^2*(r'/p') := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hP hP').2
    calc
      r*p' ≤ E*r'*p' := mul_le_mul_of_nonneg_right hrf hp0'
      _ ≤ E*r'*(E*p) := mul_le_mul_of_nonneg_left pr (mul_nonneg E0 hr')
      _ = _ := by ring
  have EQ : jointGate v p q = G*(q/p) := by unfold jointGate G gateTotal; field_simp [hP.ne',hD.ne']
  have EQ' : jointGate v p' q' = G'*(q'/p') := by
    unfold jointGate G' gateTotal; field_simp [hP'.ne',hD'.ne']
  have ER : 1-jointGate v p q = (1-G)+G*(r/p) := by
    rw [EQ]
    have hS : q/p+r/p = 1 := by rw [← add_div,show q+r=p from rfl,div_self hP.ne']
    nlinarith only [congrArg (fun u : ℝ => G*u) hS]
  have ER' : 1-jointGate v p' q' = (1-G')+G'*(r'/p') := by
    rw [EQ']
    have hS : q'/p'+r'/p' = 1 := by rw [← add_div,show q'+r'=p' from rfl,div_self hP'.ne']
    nlinarith only [congrArg (fun u : ℝ => G'*u) hS]
  have HbQ := mul_le_mul GF Q (div_nonneg hq hP.le) (mul_nonneg (sq_nonneg E) G0')
  have HbR := mul_le_mul GF R (div_nonneg hr hP.le) (mul_nonneg (sq_nonneg E) G0')
  constructor
  · rw [EQ,EQ']
    nlinarith only [HbQ]
  · rw [ER,ER']
    have H : 0 ≤ 1-G' := by rw [Grej']; positivity
    have HH := mul_le_mul_of_nonneg_right E4 H
    nlinarith only [GR,HH,HbR]

end DPBridge

/- DPConversionPrivacy -/
open scoped BigOperators
namespace DPBridge

noncomputable def bitMass (p : ℝ) (z : Bool) : ℝ := if z then p else 1-p

private theorem sum_bool_real (f : Bool → ℝ) : ∑ z, f z = f true+f false := by
  classical
  rw [show (Finset.univ : Finset Bool) = {true,false} by decide]
  simp

private theorem bitEvent_sum_bound {p q E err : ℝ}
    (hE : 1 ≤ E) (he : 0 ≤ err)
    (ht : p ≤ E*q+err) (hf : 1-p ≤ E*(1-q)+err) (S : Finset Bool) :
    (∑ z ∈ S, bitMass p z) ≤ E*(∑ z ∈ S, bitMass q z)+err := by
  classical
  have H : S = ∅ ∨ S = {true} ∨ S = {false} ∨ S = {true,false} := by
    by_cases h0 : false ∈ S <;> by_cases h1 : true ∈ S
    · right; right; right; ext i; cases i <;> simp [h0,h1]
    · right; right; left; ext i; cases i <;> simp [h0,h1]
    · right; left; ext i; cases i <;> simp [h0,h1]
    · left; ext i; cases i <;> simp [h0,h1]
  rcases H with h|h|h|h <;> subst S <;> simp [bitMass] <;> linarith

/-- An abstract public-coin transcript privacy bound. A prover can choose
both the message and the reply as a function of the public seed. A simultaneous
uniform kernel bound, not a per-prover averaging shortcut, gives the error. -/
theorem converted_bit_transcript_dp {M A U : Type}
    [Fintype M] [Fintype A] [Nonempty A] [Fintype U]
    (p q : M → A → Bool → ℝ) (pAll qAll : M → ℝ) (w : U → ℝ) (v : M → U → ℝ)
    {ε δ C : ℝ} (he : 0 ≤ ε) (hd : 0 ≤ δ) (hC : 0 ≤ C)
    (hp : ∀ m a z, 0 ≤ p m a z) (hq : ∀ m a z, 0 ≤ q m a z)
    (hpAll : ∀ m a, p m a true+p m a false = pAll m)
    (hqAll : ∀ m a, q m a true+q m a false = qAll m)
    (hw : ∀ u, 0 ≤ w u) (hv : ∀ m u, 0 < v m u)
    (hK : ∀ m x, 0 ≤ x → ∑ u, w u * (x/(v m u+x^2)) ≤ C)
    (h₁ : ∀ f : M → A, RowDP (fun i : M × Bool => p i.1 (f i.1) i.2)
      (fun i => q i.1 (f i.1) i.2) (Real.exp ε) δ)
    (h₂ : ∀ f : M → A, RowDP (fun i : M × Bool => q i.1 (f i.1) i.2)
      (fun i => p i.1 (f i.1) i.2) (Real.exp ε) δ)
    (m : U → M) (a : U → A) (S : U → Finset Bool) :
    (∑ u, w u * ∑ z ∈ S u, bitMass (jointGate (v (m u) u) (pAll (m u)) (p (m u) (a u) true)) z) ≤
      Real.exp (4*ε)*(∑ u, w u * ∑ z ∈ S u,
        bitMass (jointGate (v (m u) u) (qAll (m u)) (q (m u) (a u) true)) z) + 6*C*δ := by
  classical
  obtain ⟨B,hB,hBudget,hdom⟩ := clipped_joint_envelope p q he hd hq h₁ h₂
  let c m a z := clipAtom ε (p m a z) (q m a z)
  have hc0 m a z : 0 ≤ c m a z :=
    (mul_nonneg (Real.exp_nonneg _) (hq m a z)).trans (clipAtom_mem he (hq m a z)).1
  have hc m a z :
      c m a z ≤ Real.exp ε*q m a z ∧ q m a z ≤ Real.exp ε*c m a z := by
    have H := clipAtom_mem (p:=p m a z) he (hq m a z)
    constructor
    · exact H.2
    · have h := mul_le_mul_of_nonneg_left H.1 (Real.exp_nonneg ε)
      rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at h
      exact h
  have hp0 (m : M) : 0 ≤ pAll m := by
    let a₀ := Classical.choice (inferInstance : Nonempty A)
    rw [← hpAll m a₀]
    exact add_nonneg (hp m a₀ true) (hp m a₀ false)
  have E1 : 1 ≤ Real.exp (4*ε) := Real.one_le_exp_iff.mpr (by positivity)
  have hOne (u : U) : (∑ z ∈ S u, bitMass
        (jointGate (v (m u) u) (pAll (m u)) (p (m u) (a u) true)) z) ≤
      Real.exp (4*ε)*(∑ z ∈ S u, bitMass
        (jointGate (v (m u) u) (qAll (m u)) (q (m u) (a u) true)) z) +
          seedError (v (m u) u) (pAll (m u)) (B (m u)) := by
    let j := m u
    let b := a u
    let vv := v j u
    let L := jointGate vv (pAll j) (p j b true)
    let R := jointGate vv (qAll j) (q j b true)
    let Lc := jointGate vv (c j b true+c j b false) (c j b true)
    let e := seedError vv (pAll j) (B j)
    have hC₀ : 0 ≤ c j b true+c j b false := add_nonneg (hc0 j b true) (hc0 j b false)
    have hD₁ : |pAll j-(c j b true+c j b false)| ≤ B j := by
      simpa only [sum_bool_real,hpAll] using (hdom j b).2
    have hD₂ : |p j b true-c j b true| ≤ B j := by
      have hh := (hdom j b).1
      rw [sum_bool_real] at hh
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans hh
    have hle : p j b true ≤ pAll j := by rw [← hpAll j b]; linarith [hp j b false]
    have hle' : c j b true ≤ c j b true+c j b false := le_add_of_nonneg_right (hc0 j b false)
    have herr : |L-Lc| ≤ e :=
      adaptive_gate_error (hv j u) (hp0 j) hC₀ (hp j b true) (hc0 j b true) hle hle' (hB j) hD₁ hD₂
    have hES : (Real.exp ε)^4 = Real.exp (4*ε) := by
      rw [← Real.exp_nat_mul]; norm_num
    have hpriv := jointGate_privacy (hv j u) (Real.one_le_exp_iff.mpr he)
      (hc0 j b true) (hc0 j b false) (hq j b true) (hq j b false)
      (hc j b true).1 (hc j b true).2 (hc j b false).1 (hc j b false).2
    rw [hES, hqAll] at hpriv
    exact bitEvent_sum_bound E1 ((abs_nonneg _).trans herr)
      (by linarith only [(abs_le.mp herr).2,hpriv.1])
      (by linarith only [(abs_le.mp herr).1,hpriv.2]) (S u)
  have err0 (j : M) (u : U) : 0 ≤ seedError (v j u) (pAll j) (B j) := by
    have hb := hB j
    have hp := hp0 j
    have hvv := hv j u
    unfold seedError
    split_ifs
    · unfold gateTotal; positivity
    · positivity
  have hErr : (∑ u, w u*seedError (v (m u) u) (pAll (m u)) (B (m u))) ≤ 6*C*δ := by
    calc
      _ ≤ ∑ u, w u*(∑ j, seedError (v j u) (pAll j) (B j)) :=
        Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ => err0 j u) (Finset.mem_univ _)) (hw u))
      _ = ∑ j, ∑ u, w u*seedError (v j u) (pAll j) (B j) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
      _ ≤ ∑ j, 3*C*B j := by
        exact Finset.sum_le_sum (fun j _ => seedError_average w (v j) hw (hv j) C hC
          (hK j) (pAll j) (B j) (hp0 j) (hB j))
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        nlinarith only [mul_le_mul_of_nonneg_left hBudget (show 0 ≤ 3*C by positivity)]
  have h := Finset.sum_le_sum (s:=Finset.univ)
    (fun u _ => mul_le_mul_of_nonneg_left (hOne u) (hw u))
  simp only [mul_add, Finset.sum_add_distrib] at h
  have hEq : (∑ u, w u*(Real.exp (4*ε)*(∑ z ∈ S u,
      bitMass (jointGate (v (m u) u) (qAll (m u)) (q (m u) (a u) true)) z))) =
      Real.exp (4*ε)*(∑ u, w u*(∑ z ∈ S u,
      bitMass (jointGate (v (m u) u) (qAll (m u)) (q (m u) (a u) true)) z)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    ring
  rw [hEq] at h
  linarith

end DPBridge

/- DPOneRoundMass -/
open MeasureTheory DPVerify
open scoped ENNReal BigOperators
namespace DPBridge

variable {X : Type} [MeasurableSpace X] {n : ℕ}

noncomputable def originalAtom (P : OneRoundProtocol X n) (S : Fin n → X)
    (m : P.M) (a : P.Ans) (z : Bool) : ℝ :=
  ∫ r, if P.msg S r = m then bitMass (P.acc S r a) z else 0 ∂P.seedLaw

noncomputable def originalMsg (P : OneRoundProtocol X n) (S : Fin n → X) (m : P.M) : ℝ :=
  (P.msgLaw S).real {m}

theorem pointBit_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (z : Bool) :
    0 ≤ bitMass p z := by cases z <;> simp [bitMass,h0,sub_nonneg.mpr h1]

theorem pointBit_le_one {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (z : Bool) :
    bitMass p z ≤ 1 := by cases z <;> simp [bitMass,h0,h1]

private theorem measurable_atom_integrand (P : OneRoundProtocol X n) (m : P.M) (a : P.Ans)
    (z : Bool) :
    Measurable (fun u : (Fin n → X) × P.R =>
      if P.msg u.1 u.2 = m then bitMass (P.acc u.1 u.2 a) z else 0) := by
  let T := Function.uncurry P.msg ⁻¹' ({m} : Set P.M)
  have hT : MeasurableSet T := P.measurable_msg (MeasurableSet.of_discrete : MeasurableSet ({m} : Set P.M))
  have hbit : Measurable (fun u : (Fin n → X) × P.R => bitMass (P.acc u.1 u.2 a) z) := by
    cases z
    · exact measurable_const.sub (P.measurable_acc a)
    · exact P.measurable_acc a
  exact hbit.piecewise hT measurable_const

theorem originalAtom_measurable (P : OneRoundProtocol X n) (m : P.M) (a : P.Ans) (z : Bool) :
    Measurable (fun S => originalAtom P S m a z) := by
  exact (measurable_atom_integrand P m a z).stronglyMeasurable.integral_prod_right'.measurable

private theorem atom_integrable (P : OneRoundProtocol X n) (S : Fin n → X)
    (m : P.M) (a : P.Ans) (z : Bool) :
    Integrable (fun r => if P.msg S r = m then bitMass (P.acc S r a) z else 0) P.seedLaw := by
  apply Integrable.of_mem_Icc (a:=0) (b:=1)
    ((measurable_atom_integrand P m a z).comp (measurable_const.prodMk measurable_id)).aemeasurable
  apply ae_of_all
  intro r
  change (if P.msg S r = m then bitMass (P.acc S r a) z else 0) ∈ Set.Icc (0:ℝ) 1
  split_ifs
  · exact ⟨pointBit_nonneg (P.acc_nonneg S r a) (P.acc_le_one S r a) z,
      pointBit_le_one (P.acc_nonneg S r a) (P.acc_le_one S r a) z⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem originalAtom_nonneg (P : OneRoundProtocol X n) (S : Fin n → X)
    (m : P.M) (a : P.Ans) (z : Bool) :
    0 ≤ originalAtom P S m a z := by
  apply integral_nonneg
  intro r
  change 0 ≤ (if P.msg S r = m then bitMass (P.acc S r a) z else 0)
  split_ifs
  · exact pointBit_nonneg (P.acc_nonneg S r a) (P.acc_le_one S r a) z
  · rfl

theorem originalAtoms_sum (P : OneRoundProtocol X n) (S : Fin n → X) (m : P.M) (a : P.Ans) :
    originalAtom P S m a true+originalAtom P S m a false = originalMsg P S m := by
  let T : Set P.R := P.msg S ⁻¹' {m}
  have hm : Measurable (P.msg S) := P.measurable_msg.comp (measurable_const.prodMk measurable_id)
  have hT : MeasurableSet T := hm (MeasurableSet.of_discrete : MeasurableSet ({m} : Set P.M))
  unfold originalAtom originalMsg OneRoundProtocol.msgLaw
  rw [← integral_add (atom_integrable P S m a true) (atom_integrable P S m a false),
    Measure.real, Measure.map_apply hm (MeasurableSet.of_discrete : MeasurableSet ({m} : Set P.M))]
  have he : (fun r => (if P.msg S r = m then bitMass (P.acc S r a) true else 0) +
      (if P.msg S r = m then bitMass (P.acc S r a) false else 0)) = T.indicator (fun _ => (1:ℝ)) := by
    funext r
    by_cases h : P.msg S r = m <;> simp [T,bitMass,h]
  rw [he,integral_indicator hT,integral_const]
  simp [measureReal_def,T]

theorem originalDP_rows (P : OneRoundProtocol X n) {ε δ : ℝ} (h : P.IsDP ε δ)
    {S T : Fin n → X} (hST : PrivLearn.Generic.Neighbors S T) (f : P.M → P.Ans) :
    RowDP (fun u : P.M×Bool => originalAtom P S u.1 (f u.1) u.2)
          (fun u : P.M×Bool => originalAtom P T u.1 (f u.1) u.2) (Real.exp ε) δ := by
  intro E
  let e : P.M×Bool ↪ P.M×P.Ans×Bool :=
    ⟨fun u => (u.1,f u.1,u.2), by
      intro u v eq
      exact Prod.ext (congrArg (fun p : P.M×P.Ans×Bool => p.1) eq) (congrArg (fun p : P.M×P.Ans×Bool => p.2.2) eq)⟩
  have hh := h f S T hST (E.map e)
  rw [Finset.sum_map,Finset.sum_map] at hh
  have hE (V : Fin n → X) (i : P.M×Bool) :
      P.transcript f V (e i) = originalAtom P V i.1 (f i.1) i.2 := by
    change P.transcript f V (i.1,f i.1,i.2) = _
    simp [OneRoundProtocol.transcript,originalAtom,bitMass]
  simpa only [hE] using hh

end DPBridge

/- DPProtocolRealization -/
open MeasureTheory DPVerify
open scoped BigOperators
namespace DPBridge

variable {X : Type} [MeasurableSpace X] {n : ℕ}

noncomputable abbrev gateProtocol (P : OneRoundProtocol X n) (k : ℕ)
    (v : P.M → (Fin k → Bool) → ℝ) (hv : ∀ m σ, 0 < v m σ) : AMProtocol X n where
  nbits := k
  B := P.M×P.Ans
  acc S σ b := jointGate (v b.1 σ) (originalMsg P S b.1) (originalAtom P S b.1 b.2 true)
  acc_nonneg S σ b := jointGate_nonnegative (hv b.1 σ) ENNReal.toReal_nonneg
    (originalAtom_nonneg P S b.1 b.2 true)
  acc_le_one S σ b := by
    have hq : originalAtom P S b.1 b.2 true ≤ originalMsg P S b.1 := by
      rw [← originalAtoms_sum P S b.1 b.2]
      exact le_add_of_nonneg_right (originalAtom_nonneg P S b.1 b.2 false)
    refine (jointGate_le_total (hv b.1 σ) ENNReal.toReal_nonneg hq).trans ?_
    unfold gateTotal
    have hV := hv b.1 σ
    apply (div_le_iff₀ (by positivity)).2
    linarith [hv b.1 σ]
  measurable_acc σ b := by
    have hp : Measurable (fun S => originalMsg P S b.1) := by
      simp_rw [← originalAtoms_sum P _ b.1 b.2]
      exact (originalAtom_measurable P b.1 b.2 true).add (originalAtom_measurable P b.1 b.2 false)
    unfold jointGate
    exact (hp.mul (originalAtom_measurable P b.1 b.2 true)).div (measurable_const.add (hp.pow_const _))

theorem AMProtocol_transcript_sum (Q : AMProtocol X n) (S : Fin n → X)
    (g : (Fin Q.nbits → Bool) → Q.B) (E : Finset ((Fin Q.nbits → Bool) × Q.B × Bool)) :
    ∑ t ∈ E, Q.transcript g S t =
    ∑ σ : Fin Q.nbits → Bool, ((2:ℝ)^Q.nbits)⁻¹ *
      (∑ z ∈ Finset.univ.filter (fun z => (σ,g σ,z) ∈ E), bitMass (Q.acc S σ (g σ)) z) := by
  classical
  have he : Finset.univ.filter (fun t : (Fin Q.nbits → Bool) × Q.B × Bool => t ∈ E) = E := by ext t; simp
  conv_lhs => rw [← he, Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (g σ)]
  · rw [Finset.sum_filter,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [AMProtocol.transcript]
    by_cases hz : (σ,g σ,z) ∈ E <;> simp [hz,bitMass]
  · intro b _ hb
    simp [AMProtocol.transcript,Ne.symm hb]
  · simp

/-- The abstract gate argument instantiated with the exact registered
transcript distributions, including the round's revealed seed and reply. -/
theorem gateProtocol_private (P : OneRoundProtocol X n) (k : ℕ)
    (v : P.M → (Fin k → Bool) → ℝ) (hv : ∀ m σ, 0 < v m σ) {ε δ C : ℝ}
    (he : 0 ≤ ε) (hd : 0 ≤ δ) (hC : 0 ≤ C) (h : P.IsDP ε δ)
    (hK : ∀ m x, 0 ≤ x → ∑ σ, ((2:ℝ)^k)⁻¹ * (x/(v m σ+x^2)) ≤ C) :
    (gateProtocol P k v hv).IsDP (4*ε) (6*C*δ) := by
  classical
  intro g S T hST E
  change (Fin k → Bool) → P.M×P.Ans at g
  change Finset ((Fin k → Bool) × (P.M×P.Ans) × Bool) at E
  let Q := gateProtocol P k v hv
  change (∑ t ∈ E, Q.transcript g S t) ≤ Real.exp (4*ε)*(∑ t ∈ E, Q.transcript g T t)+6*C*δ
  have hS := AMProtocol_transcript_sum Q S g E
  have hT := AMProtocol_transcript_sum Q T g E
  rw [hS,hT]
  simp only [Q,gateProtocol]
  let e (σ : Fin k → Bool) := Finset.univ.filter (fun z => (σ,g σ,z) ∈ E)
  letI : Nonempty P.Ans := ⟨(g (fun _ => false)).2⟩
  have hTS : PrivLearn.Generic.Neighbors T S := by
    obtain ⟨i,hi,hrest⟩ := hST
    exact ⟨i,Ne.symm hi,fun j hj => (hrest j hj).symm⟩
  have hh := converted_bit_transcript_dp (originalAtom P S) (originalAtom P T) (originalMsg P S)
    (originalMsg P T) (fun _ : Fin k → Bool => ((2:ℝ)^k)⁻¹) v he hd hC
    (originalAtom_nonneg P S) (originalAtom_nonneg P T)
    (originalAtoms_sum P S) (originalAtoms_sum P T) (fun _ => by positivity) hv hK
    (originalDP_rows P h hST) (originalDP_rows P h hTS) (fun σ => (g σ).1) (fun σ => (g σ).2) e
  simpa only [e,Q,gateProtocol] using hh

end DPBridge

/- DPAffineHash -/
open scoped BigOperators
namespace DPBridge

def affineHash {F : Type} [Field F] (s : F × F) (x : F) : F := s.1*x+s.2

/-- At one input, a uniformly random affine hash is uniform. -/
def affineSingleEquiv {F : Type} [Field F] (x : F) : F × F ≃ F × F where
  toFun s := (affineHash s x,s.1)
  invFun v := (v.2,v.1-v.2*x)
  left_inv := by
    intro s
    apply Prod.ext
    · rfl
    · simp [affineHash]
  right_inv := by
    intro v
    apply Prod.ext
    · simp [affineHash]
    · rfl

/-- For distinct inputs the two hash values are a bijective change of seed. -/
noncomputable def affinePairEquiv {F : Type} [Field F] (x y : F) (h : x ≠ y) : F × F ≃ F × F where
  toFun s := (affineHash s x,affineHash s y)
  invFun v := ((v.1-v.2)/(x-y), v.1-((v.1-v.2)/(x-y))*x)
  left_inv := by
    intro s
    have hh : (affineHash s x-affineHash s y)/(x-y)=s.1 := by
      apply (div_eq_iff (sub_ne_zero.mpr h)).2
      unfold affineHash
      ring
    refine Prod.ext hh ?_
    change affineHash s x - (affineHash s x-affineHash s y)/(x-y)*x = s.2
    rw [hh]
    simp [affineHash]
  right_inv := by
    intro v
    apply Prod.ext
    · simp [affineHash]
    · simp only [affineHash]
      field_simp [sub_ne_zero.mpr h]
      ring

theorem affine_single_sum {F : Type} [Field F] [Fintype F] (x : F) (f : F → ℝ) :
    ∑ s : F×F, f (affineHash s x) = (Fintype.card F:ℝ)*(∑ z, f z) := by
  calc
    _ = ∑ s : F×F, f s.1 := Fintype.sum_equiv (affineSingleEquiv x) _ _ (by intro s; rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp

theorem affine_pair_sum {F : Type} [Field F] [Fintype F] {x y : F} (h : x ≠ y)
    (f g : F → ℝ) :
    ∑ s : F×F, f (affineHash s x)*g (affineHash s y) = (∑ z, f z)*(∑ z, g z) := by
  calc
    _ = ∑ s : F×F, f s.1*g s.2 :=
      Fintype.sum_equiv (affinePairEquiv x y h) _ _ (by intro s; rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp only [Finset.mul_sum]

/-- A binary field with exactly k bits per element, and two field elements
encoded by exactly 2k public bits. -/
noncomputable def affineBitSeeds (k : ℕ) (hk : k ≠ 0) :
    (Fin (2*k) → Bool) ≃ (GaloisField 2 k × GaloisField 2 k) := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fintype (GaloisField 2 k) := Fintype.ofFinite _
  apply Fintype.equivOfCardEq
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_prod,
    ← Nat.card_eq_fintype_card, GaloisField.card 2 k hk, mul_comm 2 k, pow_mul, pow_two]

end DPBridge

/- DPPublicGrid -/
open DPVerify
open scoped BigOperators
namespace DPBridge

noncomputable def fieldGrid {F : Type} [Fintype F] (z : F) : ℝ :=
  ((Fintype.equivFin F z).val+1 : ℝ)/(Fintype.card F:ℝ)

theorem fieldGrid_pos {F : Type} [Fintype F] [Nonempty F] (z : F) :
    0 < fieldGrid z := by
  unfold fieldGrid
  exact div_pos (by positivity) (by exact_mod_cast Fintype.card_pos)

theorem fieldGrid_le_one {F : Type} [Fintype F] [Nonempty F] (z : F) :
    fieldGrid z ≤ 1 := by
  unfold fieldGrid
  have hc : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hc).2
  rw [one_mul]
  exact_mod_cast Nat.succ_le_of_lt (Fintype.equivFin F z).isLt

theorem fieldGrid_mean {F : Type} [Fintype F] (f : ℝ → ℝ) :
    (1/(Fintype.card F:ℝ))*(∑ z : F, f (fieldGrid z)) = gridMean (Fintype.card F) f := by
  unfold gridMean
  congr 1
  let L := Fintype.card F
  calc
    _ = ∑ i : Fin L, f ((i.val+1 : ℝ)/(L:ℝ)) := by
      exact Fintype.sum_equiv (Fintype.equivFin F) _ _ (by intro i; rfl)
    _ = ∑ i ∈ Finset.range L, f ((i+1 : ℝ)/(L:ℝ)) := by
      exact Fin.sum_univ_eq_sum_range (fun i : ℕ => f ((i+1 : ℝ)/(L:ℝ))) L
    _ = _ := by
      have h (i : ℕ) : (i:ℝ)+1 = ((i+1:ℕ):ℝ) := by norm_num
      simp only [h]
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (f:=fun i : ℕ => f ((i:ℝ)/L)) 0 L 1]
      change (∑ i ∈ Finset.Ico 1 (L+1), f ((i:ℝ)/L)) =
        ∑ i ∈ Finset.Icc 1 L, f ((i:ℝ)/L)
      have hh : Finset.Ico 1 (L+1) = Finset.Icc 1 L := by
        ext t; simp only [Finset.mem_Ico,Finset.mem_Icc]; omega
      rw [hh]

theorem affine_grid_mean {F U : Type} [Field F] [Fintype F] [Fintype U]
    (seed : U ≃ F×F) (x : F) (f : ℝ → ℝ) :
    ∑ u, ((Fintype.card U:ℝ)⁻¹)*f (fieldGrid (affineHash (seed u) x)) =
      gridMean (Fintype.card F) f := by
  have hC : Fintype.card U = Fintype.card F * Fintype.card F := by
    rw [Fintype.card_congr seed,Fintype.card_prod]
  rw [← Finset.mul_sum, hC, Nat.cast_mul]
  have h : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hh : (∑ u, f (fieldGrid (affineHash (seed u) x))) =
      ∑ s : F×F, f (fieldGrid (affineHash s x)) :=
    Fintype.sum_equiv seed _ _ (by intro u; rfl)
  rw [hh,affine_single_sum x (fun y => f (fieldGrid y)), ← fieldGrid_mean]
  field_simp [h.ne']

theorem affine_kernel_bound {F U : Type} [Field F] [Fintype F] [Fintype U]
    (seed : U ≃ F×F) (x : F) (κ : ℝ) (hκ : 0 < κ) (p : ℝ) (hp : 0 ≤ p) :
    ∑ u, ((Fintype.card U:ℝ)⁻¹)*(p/(fieldGrid (affineHash (seed u) x)^2/κ^2+p^2)) ≤
      κ*Real.pi := by
  rw [affine_grid_mean seed x (fun y => p/(y^2/κ^2+p^2))]
  obtain ⟨hl,hu⟩ := (DPVerify.integral_bound κ hκ (Fintype.card F) Fintype.card_pos).1 p hp
  exact hl.trans hu

end DPBridge

/- DPProtocolHash -/
open MeasureTheory DPVerify
open scoped BigOperators
namespace DPBridge

noncomputable section

set_option maxHeartbeats 1200000

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
instance binaryFieldFintype (k : ℕ) : Fintype (GaloisField 2 k) := Fintype.ofFinite _

theorem msg_bits_ne_zero {M : Type} [Fintype M] (hM : 1 < Fintype.card M) :
    Nat.clog 2 (Fintype.card M) ≠ 0 := by
  intro h
  have hh := Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card M)
  rw [h,pow_zero] at hh
  omega

noncomputable def messageCode (M : Type) [Fintype M] (hM : 1 < Fintype.card M) :
    M ↪ GaloisField 2 (Nat.clog 2 (Fintype.card M)) := by
  let k := Nat.clog 2 (Fintype.card M)
  have hc : Fintype.card M ≤ Fintype.card (GaloisField 2 k) := by
    rw [← Nat.card_eq_fintype_card (α:=GaloisField 2 k), GaloisField.card 2 k (msg_bits_ne_zero hM)]
    exact Nat.le_pow_clog (by decide) _
  exact ((Fintype.equivFin M).toEmbedding.trans (Fin.castLEEmb hc)).trans
    (Fintype.equivFin (GaloisField 2 k)).symm.toEmbedding

noncomputable def protocolU (M : Type) [Fintype M] (hM : 1 < Fintype.card M) :
    M → (Fin (2*Nat.clog 2 (Fintype.card M)) → Bool) → ℝ :=
  fun m σ => fieldGrid (affineHash (affineBitSeeds _ (msg_bits_ne_zero hM) σ) (messageCode M hM m))

theorem protocolU_pos {M : Type} [Fintype M] (hM : 1 < Fintype.card M)
    (m : M) (σ : Fin (2*Nat.clog 2 (Fintype.card M)) → Bool) : 0 < protocolU M hM m σ := by
  unfold protocolU
  exact fieldGrid_pos _

theorem protocolU_le_one {M : Type} [Fintype M] (hM : 1 < Fintype.card M)
    (m : M) (σ : Fin (2*Nat.clog 2 (Fintype.card M)) → Bool) : protocolU M hM m σ ≤ 1 := by
  unfold protocolU
  exact fieldGrid_le_one _

theorem protocolU_integral {M : Type} [Fintype M] (hM : 1 < Fintype.card M)
    (κ : ℝ) (hκ : 0 < κ) (m : M) (x : ℝ) (hx : 0 ≤ x) :
    ∑ σ, ((2:ℝ)^(2*Nat.clog 2 (Fintype.card M)))⁻¹ *
      (x/((protocolU M hM m σ)^2/κ^2+x^2)) ≤ κ*Real.pi := by
  have h := affine_kernel_bound (affineBitSeeds _ (msg_bits_ne_zero hM))
    (messageCode M hM m) κ hκ x hx
  simpa only [Fintype.card_fun, Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,
    Nat.cast_ofNat,protocolU] using h

noncomputable def convertedAM {X : Type} [MeasurableSpace X] {s : ℕ}
    (P : OneRoundProtocol X s) (hM : 1 < Fintype.card P.M) : AMProtocol X s :=
  gateProtocol P (2*Nat.clog 2 (Fintype.card P.M))
    (fun m u => (protocolU P.M hM m u)^2/(20:ℝ)^2) (by intro m u; have := protocolU_pos hM m u; positivity)

theorem convertedAM_private {X : Type} [MeasurableSpace X] {s : ℕ}
    (P : OneRoundProtocol X s) (hM : 1 < Fintype.card P.M) {ε δ : ℝ}
    (he : 0 ≤ ε) (hd : 0 ≤ δ) (h : P.IsDP ε δ) :
    (convertedAM P hM).IsDP (4*ε) (120*Real.pi*δ) := by
  unfold convertedAM
  rw [show (120:ℝ)*Real.pi*δ = 6*(20*Real.pi)*δ by ring]
  exact gateProtocol_private _ _ _ _ he hd (by positivity) h
    (protocolU_integral hM 20 (by norm_num))

theorem convertedAM_comm {X : Type} [MeasurableSpace X] {s : ℕ}
    (P : OneRoundProtocol X s) (hM : 1 < Fintype.card P.M) :
    (convertedAM P hM).comm ≤ 3*P.comm := by
  unfold AMProtocol.comm convertedAM OneRoundProtocol.comm gateProtocol
  simp only [Fintype.card_prod]
  have h : Nat.clog 2 (Fintype.card P.M * Fintype.card P.Ans) ≤
      Nat.clog 2 (Fintype.card P.M) + Nat.clog 2 (Fintype.card P.Ans) := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)
  omega

end
end DPBridge

/- DPProtocolGateAverages -/
open scoped BigOperators
namespace DPBridge

theorem affine_gate_mean {M : Type} [Fintype M] (hM : 1 < Fintype.card M)
    (κ : ℝ) (hκ : 0 < κ) (m : M) (p : ℝ) (hp : 0 ≤ p) :
    ∑ σ, ((2:ℝ)^(2*Nat.clog 2 (Fintype.card M)))⁻¹ *
      gateTotal ((protocolU M hM m σ)^2/κ^2) p ≤ κ*Real.pi*p := by
  let v σ := (protocolU M hM m σ)^2/κ^2
  let w : ℝ := ((2:ℝ)^(2*Nat.clog 2 (Fintype.card M)))⁻¹
  have hh : (∑ σ, w*gateTotal (v σ) p) = (∑ σ, w*(p/(v σ+p^2)))*p := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    unfold gateTotal
    ring
  change (∑ σ, w*gateTotal (v σ) p) ≤ _
  rw [hh]
  exact mul_le_mul_of_nonneg_right (protocolU_integral hM κ hκ m p hp) hp

theorem affine_gate_variation {M : Type} [Fintype M] (hM : 1 < Fintype.card M)
    (κ : ℝ) (hκ : 0 < κ) (m : M) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∑ σ, ((2:ℝ)^(2*Nat.clog 2 (Fintype.card M)))⁻¹ *
      |gateTotal ((protocolU M hM m σ)^2/κ^2) p -
        gateTotal ((protocolU M hM m σ)^2/κ^2) q| ≤ 2*κ*Real.pi*|p-q| := by
  let v σ := (protocolU M hM m σ)^2/κ^2
  let w : ℝ := ((2:ℝ)^(2*Nat.clog 2 (Fintype.card M)))⁻¹
  let b := max p q
  have hb : 0 ≤ b := hp.trans (le_max_left ..)
  have w0 : 0 ≤ w := by unfold w; positivity
  have hv σ : 0 < v σ := by
    have hu := protocolU_pos hM m σ
    unfold v
    positivity
  have hσ σ : |gateTotal (v σ) p-gateTotal (v σ) q| ≤
      b/(v σ+b^2)*(2*|p-q|) := by
    have hh := jointGate_lipschitz (hv σ) hp hq hp hq le_rfl le_rfl
    dsimp only [jointGate] at hh
    simpa [gateTotal,pow_two,show |p-q|+|p-q| = 2*|p-q| by ring,b] using hh
  change (∑ σ, w*|gateTotal (v σ) p-gateTotal (v σ) q|) ≤ _
  calc
    _ ≤ ∑ σ, w*(b/(v σ+b^2)*(2*|p-q|)) :=
      Finset.sum_le_sum (fun σ _ => mul_le_mul_of_nonneg_left (hσ σ) w0)
    _ = (∑ σ, w*(b/(v σ+b^2)))*(2*|p-q|) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro σ _
      ring
    _ ≤ (κ*Real.pi)*(2*|p-q|) :=
      mul_le_mul_of_nonneg_right (protocolU_integral hM κ hκ m b hb) (by positivity)
    _ = _ := by ring

/-- If the public value is below t times the reference mass, the
message passes the gate with at least the standard completeness factor. -/
theorem gateTotal_large_of_threshold {κ u p t : ℝ}
    (hκ : 0 < κ) (hu : 0 < u) (hp : 0 ≤ p) (ht : 0 ≤ t) (h : u ≤ t*p) :
    κ^2/(κ^2+t^2) ≤ gateTotal (u^2/κ^2) p := by
  have hU := pow_le_pow_left₀ hu.le h 2
  have hD₁ : 0 < κ^2+t^2 := by positivity
  have hD₂ : 0 < u^2/κ^2+p^2 := by positivity
  unfold gateTotal
  apply (div_le_div_iff₀ hD₁ hD₂).2
  have hK : κ^2*(u^2/κ^2)=u^2 := by rw [mul_comm,div_mul_cancel₀ _ (show κ^2 ≠ 0 by positivity)]
  rw [mul_add,hK]
  nlinarith only [hU]

end DPBridge

/- DPFrozenSoundness -/
open scoped BigOperators
namespace DPBridge

/-- After freezing the marginal message mass, even a seed-dependent prover
cannot exceed the sum of the best reply's averaged score for each message. -/
theorem frozen_response_bound {M A U : Type} [Fintype M] [Fintype A] [Nonempty A] [Fintype U]
    (w : U → ℝ) (hw : ∀ u, 0 ≤ w u) (G : M → U → ℝ) (hG : ∀ m u, 0 ≤ G m u)
    (b : M → A → ℝ) (hb : ∀ m a, 0 ≤ b m a)
    (μ : M → ℝ) (C α : ℝ) (hC : 0 ≤ C)
    (hGavg : ∀ m, ∑ u, w u*G m u ≤ C*μ m)
    (hSound : ∀ f : M → A, ∑ m, μ m*b m (f m) ≤ α)
    (m : U → M) (a : U → A) :
    ∑ u, w u*(G (m u) u*b (m u) (a u)) ≤ C*α := by
  classical
  have mx (m : M) : ∃ a : A, ∀ b' : A, b m b' ≤ b m a := by
    obtain ⟨a, _, h⟩ := Finset.exists_max_image (Finset.univ : Finset A) (b m) Finset.univ_nonempty
    exact ⟨a,fun z => h z (Finset.mem_univ z)⟩
  choose f hf using mx
  calc
    _ ≤ ∑ u, w u*(∑ j, G j u*b j (f j)) := by
      apply Finset.sum_le_sum
      intro u _
      apply mul_le_mul_of_nonneg_left _ (hw u)
      exact (mul_le_mul_of_nonneg_left (hf (m u) (a u)) (hG (m u) u)).trans
        (Finset.single_le_sum (f:=fun j => G j u*b j (f j))
          (fun j _ => mul_nonneg (hG j u) (hb j (f j))) (Finset.mem_univ (m u)))
    _ = ∑ j, (∑ u, w u*G j u)*b j (f j) := by
      simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
    _ ≤ ∑ j, (C*μ j)*b j (f j) :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hGavg j) (hb j (f j)))
    _ = C*(∑ j, μ j*b j (f j)) := by simp [Finset.mul_sum,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hSound f) hC

/-- Holding the conditional score fixed, the change in gate acceptance is
bounded uniformly over seed-dependent message/reply selection. -/
theorem gate_freeze_change {M U : Type} [Fintype M] [Fintype U]
    (w : U → ℝ) (hw : ∀ u, 0 ≤ w u) (G H : M → U → ℝ)
    (m : U → M) (b : U → ℝ) (hb : ∀ u, 0 ≤ b u) (hb1 : ∀ u, b u ≤ 1) :
    |(∑ u, w u*(G (m u) u*b u)) - ∑ u, w u*(H (m u) u*b u)| ≤
      ∑ j, ∑ u, w u*|G j u-H j u| := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ u, |w u*(G (m u) u*b u)-w u*(H (m u) u*b u)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ u, w u*(∑ j, |G j u-H j u|) := by
      apply Finset.sum_le_sum
      intro u _
      rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg (hw u), abs_of_nonneg (hb u)]
      apply mul_le_mul_of_nonneg_left _ (hw u)
      calc
        _ ≤ |G (m u) u-H (m u) u| := by
          have hh := mul_le_mul_of_nonneg_left (hb1 u) (abs_nonneg (G (m u) u-H (m u) u))
          simpa using hh
        _ ≤ _ := Finset.single_le_sum (f:=fun j => |G j u-H j u|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]

theorem selected_affine_gate_freeze {M : Type} [Fintype M] (hM : 1 < Fintype.card M)
    (p μ : M → ℝ) (hp : ∀ j, 0 ≤ p j) (hμ : ∀ j, 0 ≤ μ j)
    (κ : ℝ) (hκ : 0 < κ)
    (m : (Fin (2*Nat.clog 2 (Fintype.card M)) → Bool) → M)
    (b : (Fin (2*Nat.clog 2 (Fintype.card M)) → Bool) → ℝ)
    (hb : ∀ u, 0 ≤ b u) (hb1 : ∀ u, b u ≤ 1) :
    let w := ((2:ℝ)^(2*Nat.clog 2 (Fintype.card M)))⁻¹
    let V := fun j u => (protocolU M hM j u)^2/κ^2
    |(∑ u, w*(gateTotal (V (m u) u) (p (m u))*b u)) -
      ∑ u, w*(gateTotal (V (m u) u) (μ (m u))*b u)| ≤
      2*κ*Real.pi*(∑ j, |p j-μ j|) := by
  dsimp only
  let w : ℝ := ((2:ℝ)^(2*Nat.clog 2 (Fintype.card M)))⁻¹
  let V j u := (protocolU M hM j u)^2/κ^2
  have hh := gate_freeze_change (fun _ => w) (fun _ => by unfold w; positivity)
    (fun j u => gateTotal (V j u) (p j)) (fun j u => gateTotal (V j u) (μ j)) m b hb hb1
  refine hh.trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => affine_gate_variation hM κ hκ j (p j) (μ j) (hp j) (hμ j)

end DPBridge

/- DPOneRoundQuality -/
open MeasureTheory DPVerify
open scoped ENNReal BigOperators
namespace DPBridge

variable {X : Type} [MeasurableSpace X] {n : ℕ}

noncomputable def originalCond (P : OneRoundProtocol X n) (S : Fin n → X)
    (m : P.M) (a : P.Ans) : ℝ := originalAtom P S m a true / originalMsg P S m

theorem originalCond_measurable (P : OneRoundProtocol X n) (m : P.M) (a : P.Ans) :
    Measurable (fun S => originalCond P S m a) := by
  unfold originalCond
  simp_rw [← originalAtoms_sum P _ m a]
  exact (originalAtom_measurable P m a true).div
    ((originalAtom_measurable P m a true).add (originalAtom_measurable P m a false))

theorem originalCond_bounds (P : OneRoundProtocol X n) (S : Fin n → X) (m : P.M) (a : P.Ans) :
    0 ≤ originalCond P S m a ∧ originalCond P S m a ≤ 1 := by
  have hp : (0:ℝ) ≤ originalMsg P S m := ENNReal.toReal_nonneg
  have hq : 0 ≤ originalAtom P S m a true := originalAtom_nonneg P S m a true
  have hh : originalAtom P S m a true ≤ originalMsg P S m := by
    rw [← originalAtoms_sum P S m a]
    exact le_add_of_nonneg_right (originalAtom_nonneg P S m a false)
  unfold originalCond
  refine ⟨div_nonneg hq hp,?_⟩
  rcases hp.eq_or_lt with h|h
  · rw [← h,div_zero]; norm_num
  · exact (div_le_iff₀ h).2 (by simpa using hh)

theorem mass_cond (P : OneRoundProtocol X n) (S : Fin n → X) (m : P.M) (a : P.Ans) :
    originalMsg P S m * originalCond P S m a = originalAtom P S m a true := by
  by_cases h : originalMsg P S m = 0
  · rw [h,zero_mul]
    have H := originalAtoms_sum P S m a
    rw [h] at H
    linarith only [H, originalAtom_nonneg P S m a true,originalAtom_nonneg P S m a false]
  · unfold originalCond
    rw [mul_comm,div_mul_cancel₀ _ h]

theorem gate_cond (P : OneRoundProtocol X n) (S : Fin n → X) (m : P.M) (a : P.Ans) (v : ℝ) :
    jointGate v (originalMsg P S m) (originalAtom P S m a true) =
      gateTotal v (originalMsg P S m) * originalCond P S m a := by
  rw [← mass_cond P S m a]
  unfold jointGate gateTotal
  ring

theorem originalAtom_le_one (P : OneRoundProtocol X n) (S : Fin n → X)
    (m : P.M) (a : P.Ans) (z : Bool) : originalAtom P S m a z ≤ 1 := by
  have hm : (P.msgLaw S).real {m} ≤ 1 := by
    have hm' : Measurable (P.msg S) := P.measurable_msg.comp (measurable_const.prodMk measurable_id)
    have H : IsProbabilityMeasure (P.msgLaw S) :=
      Measure.isProbabilityMeasure_map (μ:=P.seedLaw) hm'.aemeasurable
    have hh : (P.msgLaw S) {m} ≤ 1 := by
      exact (measure_mono (Set.subset_univ _)).trans_eq H.measure_univ
    have := ENNReal.toReal_mono ENNReal.one_ne_top hh
    simpa [Measure.real] using this
  change originalMsg P S m ≤ 1 at hm
  have h := originalAtoms_sum P S m a
  cases z <;> linarith only [h, hm, originalAtom_nonneg P S m a true,originalAtom_nonneg P S m a false]

theorem originalAtom_integrable (P : OneRoundProtocol X n) (m : P.M) (a : P.Ans) (z : Bool)
    (μ : Measure (Fin n → X)) [IsFiniteMeasure μ] :
    Integrable (fun S => originalAtom P S m a z) μ :=
  Integrable.of_mem_Icc (a:=0) (b:=1) (originalAtom_measurable P m a z).aemeasurable
    (ae_of_all _ (fun S => ⟨originalAtom_nonneg P S m a z,originalAtom_le_one P S m a z⟩))

theorem original_accept_split (P : OneRoundProtocol X n) (f : P.M → P.Ans)
    (D : ProbabilityMeasure X) :
    P.accept f D = ∑ m, ∫ S, originalAtom P S m (f m) true
      ∂(Measure.pi fun _ : Fin n => (D : Measure X)) := by
  unfold OneRoundProtocol.accept
  rw [← integral_finsetSum Finset.univ (fun m _ => originalAtom_integrable P m (f m) true _)]
  apply integral_congr_ae (ae_of_all _ _)
  intro S
  unfold OneRoundProtocol.accProb originalAtom
  have hm (m : P.M) : Integrable (fun r => if P.msg S r = m then bitMass (P.acc S r (f m)) true else 0) P.seedLaw := by
    apply Integrable.of_mem_Icc (a:=0) (b:=1)
    · apply Measurable.aemeasurable
      have hh : MeasurableSet {r | P.msg S r = m} :=
        (P.measurable_msg.comp (measurable_const.prodMk measurable_id))
          (MeasurableSet.of_discrete : MeasurableSet ({m} : Set P.M))
      exact ((P.measurable_acc (f m)).comp (measurable_const.prodMk measurable_id)).piecewise hh measurable_const
    · apply ae_of_all
      intro r
      change (if P.msg S r = m then bitMass (P.acc S r (f m)) true else 0) ∈ Set.Icc (0:ℝ) 1
      split_ifs
      · exact ⟨P.acc_nonneg S r (f m),P.acc_le_one S r (f m)⟩
      · exact ⟨le_rfl,zero_le_one⟩
  rw [← integral_finsetSum Finset.univ (fun m _ => hm m)]
  apply integral_congr_ae (ae_of_all _ _)
  intro r
  rw [Finset.sum_eq_single (P.msg S r)]
  · simp [bitMass]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

end DPBridge

/- DPMarginalScore -/
open MeasureTheory DPVerify
open scoped BigOperators
namespace DPBridge

theorem bounded_score_move {M : Type} [Fintype M] (p μ b : M → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1) :
    (∑ i, μ i*b i) ≤ (∑ i, p i*b i) + ∑ i, max (μ i-p i) 0 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : μ i≤p i
  · rw [max_eq_right (sub_nonpos.mpr h),add_zero]
    exact mul_le_mul_of_nonneg_right h (hb i)
  · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr (hb1 i))]

theorem sum_positivePart_eq_half_abs {M : Type} [Fintype M] (p μ : M → ℝ)
    (hn : ∑ i, p i = ∑ i, μ i) :
    ∑ i, max (μ i-p i) 0 = (∑ i, |μ i-p i|)/2 := by
  have hh (i : M) : 2*max (μ i-p i) 0 = μ i-p i+|μ i-p i| := by
    rcases le_total (p i) (μ i) with h|h
    · simp [max_eq_left (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · simp [max_eq_right (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr h)]
  have H : (∑ i, 2*max (μ i-p i) 0) = ∑ i, (μ i-p i+|μ i-p i|) :=
    Finset.sum_congr rfl (fun i _ => hh i)
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,hn,sub_self,zero_add] at H
  linarith

variable {X : Type} [MeasurableSpace X] {n : ℕ}

theorem marginal_accept_transfer (P : OneRoundProtocol X n) (f : P.M → P.Ans)
    (D : ProbabilityMeasure X) (μ : P.M → ℝ) (hμ : ∀ m, 0 ≤ μ m) (hμ1 : ∀ m, μ m ≤ 1) :
    (∑ m, μ m*(∫ S, originalCond P S m (f m) ∂(Measure.pi fun _ : Fin n => (D : Measure X)))) ≤
      P.accept f D +
        ∫ S, ∑ m, max (μ m-originalMsg P S m) 0 ∂(Measure.pi fun _ : Fin n => (D : Measure X)) := by
  let V := Measure.pi fun _ : Fin n => (D : Measure X)
  haveI : IsProbabilityMeasure V := by unfold V; infer_instance
  have hic m : Integrable (fun S => originalCond P S m (f m)) V :=
    Integrable.of_mem_Icc (a:=0) (b:=1) (originalCond_measurable P m (f m)).aemeasurable
      (ae_of_all _ fun S => originalCond_bounds P S m (f m))
  have hi m : Integrable (fun S => max (μ m-originalMsg P S m) 0) V := by
    have hm : Measurable (fun S => originalMsg P S m) := by
      simp_rw [← originalAtoms_sum P _ m (f m)]
      exact (originalAtom_measurable P m (f m) true).add (originalAtom_measurable P m (f m) false)
    refine Integrable.of_mem_Icc (a:=0) (b:=1)
      ((measurable_const.sub hm).max measurable_const).aemeasurable (ae_of_all _ fun S => ?_)
    exact ⟨le_max_right ..,max_le (by linarith [hμ1 m, show 0 ≤ originalMsg P S m from ENNReal.toReal_nonneg]) zero_le_one⟩
  have hL : (∑ m, μ m * (∫ S, originalCond P S m (f m) ∂V)) =
      ∫ S, ∑ m, μ m * originalCond P S m (f m) ∂V := by
    rw [integral_finsetSum Finset.univ (fun m _ => (hic m).const_mul _)]
    simp only [integral_const_mul]
  have hR : P.accept f D = ∫ S, ∑ m, originalAtom P S m (f m) true ∂V := by
    rw [original_accept_split P f D,integral_finsetSum Finset.univ
      (fun m _ => originalAtom_integrable P m (f m) true _)]
  rw [hR]
  change (∑ m, μ m * (∫ S, originalCond P S m (f m) ∂V)) ≤
    (∫ S, ∑ m, originalAtom P S m (f m) true ∂V) + _
  rw [hL]
  calc
    _ ≤ ∫ S, ((∑ m, originalAtom P S m (f m) true)+∑ m, max (μ m-originalMsg P S m) 0) ∂V :=
      integral_mono (integrable_finsetSum Finset.univ fun m _ => (hic m).const_mul _)
        ((integrable_finsetSum Finset.univ fun m _ => originalAtom_integrable P m (f m) true _).add
          (integrable_finsetSum Finset.univ fun m _ => hi m)) (fun S => by
          have hh := bounded_score_move (originalMsg P S) μ (fun m => originalCond P S m (f m))
            (fun m => (originalCond_bounds P S m (f m)).1) (fun m => (originalCond_bounds P S m (f m)).2)
          simpa only [mass_cond] using hh)
    _ = _ := integral_add (integrable_finsetSum Finset.univ fun m _ => originalAtom_integrable P m (f m) true _)
      (integrable_finsetSum Finset.univ fun m _ => hi m)

end DPBridge

/- DPGateFreezingMeasure -/
open MeasureTheory DPVerify
open scoped ENNReal BigOperators
namespace DPBridge

variable {X : Type} [MeasurableSpace X] {s : ℕ}

noncomputable def frozenAccProb (P : OneRoundProtocol X s) (hM : 1 < Fintype.card P.M)
    (μ : P.M → ℝ) (g : (Fin (2*Nat.clog 2 (Fintype.card P.M)) → Bool) → P.M×P.Ans)
    (S : Fin s → X) : ℝ :=
  ∑ σ, ((2:ℝ)^(2*Nat.clog 2 (Fintype.card P.M)))⁻¹ *
    (gateTotal ((protocolU P.M hM (g σ).1 σ)^2/(20:ℝ)^2) (μ (g σ).1) *
      originalCond P S (g σ).1 (g σ).2)

theorem meas_original_msg (P : OneRoundProtocol X s) (a : P.Ans) (m : P.M) :
    Measurable (fun S => originalMsg P S m) := by
  simp_rw [← originalAtoms_sum P _ m a]
  exact (originalAtom_measurable P m a true).add (originalAtom_measurable P m a false)

theorem original_msg_le_one (P : OneRoundProtocol X s) (S : Fin s → X) (m : P.M) :
    originalMsg P S m ≤ 1 := by
  have hm : Measurable (P.msg S) := P.measurable_msg.comp (measurable_const.prodMk measurable_id)
  have hP : IsProbabilityMeasure (P.msgLaw S) :=
    Measure.isProbabilityMeasure_map (μ:=P.seedLaw) hm.aemeasurable
  have h := (measure_mono (μ:=P.msgLaw S) (Set.subset_univ ({m} : Set P.M))).trans_eq hP.measure_univ
  simpa [originalMsg,Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top h

theorem gate_freezing_integral (P : OneRoundProtocol X s) (hM : 1 < Fintype.card P.M)
    (D : ProbabilityMeasure X) (μ : P.M → ℝ) (hμ : ∀ m, 0 ≤ μ m) (hμ1 : ∀ m, μ m ≤ 1)
    (g : (Fin (2*Nat.clog 2 (Fintype.card P.M)) → Bool) → P.M×P.Ans) :
    |(convertedAM P hM).accept g D -
      (∫ S, frozenAccProb P hM μ g S ∂(Measure.pi fun _ : Fin s => (D : Measure X)))| ≤
      40*Real.pi*(∫ S, ∑ m, |originalMsg P S m-μ m| ∂(Measure.pi fun _ : Fin s => (D : Measure X))) := by
  let V := Measure.pi fun _ : Fin s => (D : Measure X)
  let Q := convertedAM P hM
  let U := Fin (2*Nat.clog 2 (Fintype.card P.M)) → Bool
  let w : ℝ := ((2:ℝ)^(2*Nat.clog 2 (Fintype.card P.M)))⁻¹
  let F σ := gateTotal ((protocolU P.M hM (g σ).1 σ)^2/(20:ℝ)^2) (μ (g σ).1)
  haveI : IsProbabilityMeasure V := by unfold V; infer_instance
  have hi (σ : U) : Integrable (fun S => Q.acc S σ (g σ)) V :=
    Integrable.of_mem_Icc (a:=0) (b:=1) (Q.measurable_acc σ (g σ)).aemeasurable
      (ae_of_all _ (fun S => ⟨Q.acc_nonneg S σ (g σ),Q.acc_le_one S σ (g σ)⟩))
  have hiQ : Integrable (fun S => Q.accProb g S) V := by
    exact (integrable_finsetSum Finset.univ (fun σ _ => hi σ)).const_mul w
  have hiF : Integrable (fun S => frozenAccProb P hM μ g S) V := by
    apply integrable_finsetSum Finset.univ
    intro σ _
    have hb : Integrable (fun S => originalCond P S (g σ).1 (g σ).2) V :=
      Integrable.of_mem_Icc (a:=0) (b:=1) (originalCond_measurable P (g σ).1 (g σ).2).aemeasurable
        (ae_of_all _ (fun S => originalCond_bounds P S (g σ).1 (g σ).2))
    exact (hb.const_mul (F σ)).const_mul w
  have hiE : Integrable (fun S => ∑ m, |originalMsg P S m-μ m|) V := by
    apply integrable_finsetSum Finset.univ
    intro m _
    have hm : Measurable (fun S => originalMsg P S m-μ m) :=
      (meas_original_msg P (g (fun _ => false)).2 m).sub measurable_const
    apply Integrable.of_mem_Icc (a:=0) (b:=1) (continuous_abs.measurable.comp hm).aemeasurable
    refine ae_of_all _ fun S => ⟨abs_nonneg _,abs_le.mpr ⟨?_,?_⟩⟩
    · change -1 ≤ originalMsg P S m-μ m
      linarith [hμ1 m, show 0 ≤ originalMsg P S m from ENNReal.toReal_nonneg]
    · change originalMsg P S m-μ m ≤ 1
      linarith [hμ m,original_msg_le_one P S m]
  change |(∫ S, Q.accProb g S ∂V)-(∫ S, frozenAccProb P hM μ g S ∂V)| ≤ _
  rw [← integral_sub hiQ hiF, ← integral_const_mul]
  refine (abs_integral_le_integral_abs (f:=fun S => Q.accProb g S-frozenAccProb P hM μ g S)).trans (integral_mono (hiQ.sub hiF).abs (hiE.const_mul _) ?_)
  intro S
  have hh := selected_affine_gate_freeze hM (originalMsg P S) μ
    (fun _ => ENNReal.toReal_nonneg) hμ 20 (by norm_num) (fun u => (g u).1)
    (fun u => originalCond P S (g u).1 (g u).2)
    (fun u => (originalCond_bounds P S (g u).1 (g u).2).1)
    (fun u => (originalCond_bounds P S (g u).1 (g u).2).2)
  change |Q.accProb g S - frozenAccProb P hM μ g S| ≤ _
  unfold AMProtocol.accProb
  rw [Finset.mul_sum]
  simp only [Q,convertedAM,gateProtocol,gate_cond,frozenAccProb]
  norm_num at hh ⊢
  exact hh

end DPBridge

/- DPCoarseAlgebra -/
open MeasureTheory MeasurableSpace
open scoped ENNReal symmDiff

namespace DPBridge

structure FinObs (X : Type) [MeasurableSpace X] where
  code : Type
  finite : Fintype code
  see : X → code
  measurable_fiber : ∀ i, MeasurableSet (see ⁻¹' ({i} : Set code))

attribute [instance] FinObs.finite

namespace FinObs
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem measurable_preimage (o : FinObs X) (s : Set o.code) :
    MeasurableSet (o.see ⁻¹' s) := by
  letI : Finite s := Set.Finite.to_subtype (Set.toFinite s)
  have he : o.see ⁻¹' s = ⋃ i : s, o.see ⁻¹' ({i.1} : Set o.code) := by
    ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩, fun ⟨i,hi⟩ => hi.symm ▸ i.2⟩
  rw [he]
  exact MeasurableSet.iUnion (fun i => o.measurable_fiber i.1)

def trivial (X : Type) [MeasurableSpace X] : FinObs X :=
  ⟨Unit, inferInstance, fun _ => (), by intro i; cases i; simpa using MeasurableSet.univ⟩

def join (a b : FinObs X) : FinObs X :=
  ⟨a.code × b.code, inferInstance, fun x => (a.see x, b.see x), by
    intro i
    have hh : (fun x => (a.see x,b.see x)) ⁻¹' ({i} : Set (a.code × b.code)) =
        (a.see ⁻¹' {i.1}) ∩ (b.see ⁻¹' {i.2}) := by cases i; ext x; simp
    rw [hh]
    exact (a.measurable_fiber i.1).inter (b.measurable_fiber i.2)⟩

noncomputable def bits {ι : Type} [Fintype ι] (A : ι → Set X) (hA : ∀ i, MeasurableSet (A i)) :
    FinObs X := by
  classical
  refine ⟨ι → Bool, inferInstance, fun x i => decide (x ∈ A i), ?_⟩
  intro b
  have hh : (fun x i => decide (x ∈ A i)) ⁻¹' ({b} : Set (ι → Bool)) =
      ⋂ i, (if b i then A i else (A i)ᶜ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_singleton_iff]
    rw [funext_iff]
    apply forall_congr' (fun i => ?_)
    cases e : b i <;> simp [e]
  rw [hh]
  exact MeasurableSet.iInter (fun i => by split_ifs; exact hA i; exact (hA i).compl)

def seeSample {n : ℕ} (a : FinObs X) (s : Fin n → X) : Fin n → a.code := fun i => a.see (s i)

def seeJoint {n : ℕ} (a : FinObs X) (b : FinObs Y) (s : (Fin n → X) × Y) :
    (Fin n → a.code) × b.code :=
  (a.seeSample s.1, b.see s.2)

theorem sample_fiber {n : ℕ} (a : FinObs X) (s : Fin n → a.code) :
    a.seeSample ⁻¹' ({s} : Set (Fin n → a.code)) =
      Set.univ.pi (fun i => a.see ⁻¹' ({s i} : Set a.code)) := by ext x; simp [seeSample,funext_iff]

theorem measurable_joint_fiber {n : ℕ} (a : FinObs X) (b : FinObs Y)
    (i : (Fin n → a.code) × b.code) :
    MeasurableSet (a.seeJoint b ⁻¹' {i}) := by
  have h : a.seeJoint b ⁻¹' {i} = (a.seeSample ⁻¹' {i.1}) ×ˢ (b.see ⁻¹' {i.2}) := by
    cases i; ext x; simp [seeJoint]
  rw [h, sample_fiber]
  exact (MeasurableSet.univ_pi (fun i => a.measurable_fiber _)).prod (b.measurable_fiber _)
end FinObs

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def Coarse {n : ℕ} (O : Set ((Fin n → X) × Y)) : Prop :=
  ∃ (a : FinObs X) (b : FinObs Y) (T : Set ((Fin n → a.code) × b.code)),
    O = a.seeJoint b ⁻¹' T

theorem coarse_measurable {n : ℕ} {O : Set ((Fin n → X) × Y)} (h : Coarse O) :
    MeasurableSet O := by
  rcases h with ⟨a,b,T,rfl⟩
  let o : FinObs ((Fin n → X) × Y) :=
    ⟨(Fin n → a.code) × b.code, inferInstance, a.seeJoint b, a.measurable_joint_fiber b⟩
  exact o.measurable_preimage T

theorem coarse_rect {n : ℕ} (A : Fin n → Set X) (B : Set Y)
    (hA : ∀ i, MeasurableSet (A i)) (hB : MeasurableSet B) :
    Coarse (Set.univ.pi A ×ˢ B) := by
  classical
  let a := FinObs.bits A hA
  let b := FinObs.bits (fun _ : Unit => B) (fun _ => hB)
  refine ⟨a,b,{u | (∀ i, u.1 i i = true) ∧ u.2 () = true},?_⟩
  ext s
  change _ ↔ (∀ i, decide (s.1 i ∈ A i) = true) ∧ decide (s.2 ∈ B) = true
  simp

private theorem coarse_univ (n : ℕ) : Coarse (Set.univ : Set ((Fin n → X) × Y)) :=
  ⟨FinObs.trivial X, FinObs.trivial Y, Set.univ, Set.preimage_univ.symm⟩

theorem coarse_algebra (n : ℕ) : IsSetAlgebra {s : Set ((Fin n → X) × Y) | Coarse s} := by
  refine ⟨⟨FinObs.trivial X, FinObs.trivial Y, ∅, Set.preimage_empty.symm⟩, ?_, ?_⟩
  · rintro O ⟨a,b,T,rfl⟩
    exact ⟨a,b,Tᶜ,Set.preimage_compl.symm⟩
  · rintro O O' ⟨a,b,T,rfl⟩ ⟨a',b',T',rfl⟩
    refine ⟨a.join a', b.join b',
      {u | ((fun i => (u.1 i).1),u.2.1) ∈ T ∨ ((fun i => (u.1 i).2),u.2.2) ∈ T'}, ?_⟩
    rfl

theorem coarse_generates (n : ℕ) :
    MeasurableSpace.generateFrom {s : Set ((Fin n → X) × Y) | Coarse s} =
      (inferInstance : MeasurableSpace ((Fin n → X) × Y)) := by
  apply le_antisymm
  · exact MeasurableSpace.generateFrom_le (fun _ hs => coarse_measurable hs)
  let C : Set (Set (Fin n → X)) :=
    Set.pi Set.univ '' Set.pi Set.univ (fun _ => {s : Set X | MeasurableSet s})
  have hC : generateFrom C = (inferInstance : MeasurableSpace (Fin n → X)) := generateFrom_pi
  rw [← generateFrom_eq_prod hC generateFrom_measurableSet]
  · apply generateFrom_mono
    rintro O ⟨_, ⟨A,hA,rfl⟩, B,hB,rfl⟩
    exact coarse_rect A B (fun i => hA i (Set.mem_univ _)) hB
  · exact ⟨fun _ => Set.univ, fun _ => ⟨fun _ => Set.univ, fun i _ => MeasurableSet.univ,
      by simp⟩, Set.iUnion_const _⟩
  · exact isCountablySpanning_measurableSet

end DPBridge

/- DPFiniteTree -/
open scoped BigOperators
namespace DPBridge

variable {X : Type} [Fintype X]

def child {n : ℕ} (b : (Fin (n+1) → X) → ℝ) (x : X) (s : Fin n → X) : ℝ :=
  b (Fin.cons x s)

noncomputable def avg (w : X → ℝ) :
    {n : ℕ} → ((Fin n → X) → ℝ) → ℝ
  | 0, b => b Fin.elim0
  | _+1, b => ∑ x, w x * avg w (child b x)

theorem avg_nonneg (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    {n : ℕ} → ∀ (b : (Fin n → X) → ℝ), (∀ s, 0 ≤ b s) → 0 ≤ avg w b
  | 0, b, hb => hb _
  | _+1, b, hb => Finset.sum_nonneg fun x _ =>
      mul_nonneg (hw x) (avg_nonneg w hw (child b x) fun _ => hb _)

def Step (X : Type) := ∀ n : ℕ, ((Fin (n+1) → X) → ℝ) → X → ℝ

noncomputable def pathSum (g : Step X) :
    {n : ℕ} → ((Fin n → X) → ℝ) → (Fin n → X) → ℝ
  | 0, _, _ => 0
  | _+1, b, s => g _ b (s 0) + pathSum g (child b (s 0)) (Fin.tail s)

lemma path_cons {n : ℕ} (g : Step X) (b : (Fin (n+1) → X) → ℝ)
    (x : X) (s : Fin n → X) :
    pathSum g b (Fin.cons x s) = g n b x + pathSum g (child b x) s := by
  simp [pathSum]

noncomputable def weight (w : X → ℝ) :
    {n : ℕ} → (Fin n → X) → ℝ
  | 0, _ => 1
  | _+1, s => w (s 0) * weight w (Fin.tail s)

theorem sum_cons {n : ℕ} (f : (Fin (n+1) → X) → ℝ) :
    ∑ s, f s = ∑ x, ∑ s : Fin n → X, f (Fin.cons x s) := by
  let e : (Fin (n+1) → X) ≃ X × (Fin n → X) :=
    { toFun := fun s => (s 0, Fin.tail s)
      invFun := fun u => Fin.cons u.1 u.2
      left_inv := Fin.cons_self_tail
      right_inv := by
        intro u
        simp }
  calc
    ∑ s, f s = ∑ u : X × (Fin n → X), f (Fin.cons u.1 u.2) :=
      Fintype.sum_equiv e _ _ (fun s => (congrArg f (Fin.cons_self_tail s)).symm)
    _ = _ := by rw [Fintype.sum_prod_type]


theorem avg_as_sum (w : X → ℝ) :
    {n : ℕ} → ∀ b : (Fin n → X) → ℝ, avg w b = ∑ s, weight w s * b s
  | 0, b => by
      have aux : ∀ s : Fin 0 → X, s = Fin.elim0 := fun s => Subsingleton.elim _ _
      simp [avg, weight, aux]
  | _+1, b => by
      rw [avg, sum_cons]
      apply Finset.sum_congr rfl
      intro x _
      rw [avg_as_sum w (child b x), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      simp [weight, child, mul_assoc]

/-- Compose a conditional exponential bound along a finite tree.
Each node may depend on the complete fixed observation. -/
theorem path_mgf (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (g : Step X) (t a : ℝ)
    (row : ∀ n (b : (Fin (n+1) → X) → ℝ), (∀ s, 0 ≤ b s) →
      (∑ x, w x * (avg w (child b x) * Real.exp (t*g n b x))) ≤
        avg w b * Real.exp a) :
    {n : ℕ} → ∀ b : (Fin n → X) → ℝ, (∀ s, 0 ≤ b s) →
      (∑ s, weight w s * (b s * Real.exp (t*pathSum g b s))) ≤
        avg w b * Real.exp (n*a)
  | 0, b, hb => by
      rw [← avg_as_sum]
      simp [avg, pathSum]
  | n+1, b, hb => by
      have H : ∀ x, (∑ s, weight w (Fin.cons x s) *
              (b (Fin.cons x s) * Real.exp (t*pathSum g b (Fin.cons x s)))) ≤
            (w x * (avg w (child b x) * Real.exp (t*g n b x))) *
              Real.exp (n*a) := by
        intro x
        have hI := path_mgf w hw g t a row (child b x) (fun s => hb _)
        have hW : 0 ≤ w x * Real.exp (t*g n b x) :=
          mul_nonneg (hw x) (Real.exp_nonneg _)
        calc
          _ = (w x * Real.exp (t*g n b x)) *
              (∑ s, weight w s *
                (child b x s * Real.exp (t*pathSum g (child b x) s))) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro s _
            rw [path_cons, mul_add, Real.exp_add]
            simp [weight, child]
            ring
          _ ≤ (w x * Real.exp (t*g n b x)) * (avg w (child b x) * Real.exp (n*a)) :=
            mul_le_mul_of_nonneg_left hI hW
          _ = _ := by ring
      rw [sum_cons]
      calc
        _ ≤ ∑ x, (w x * (avg w (child b x) * Real.exp (t*g n b x))) *
            Real.exp (n*a) := Finset.sum_le_sum (fun x _ => H x)
        _ = (∑ x, w x * (avg w (child b x) * Real.exp (t*g n b x))) *
            Real.exp (n*a) := (Finset.sum_mul ..).symm
        _ ≤ (avg w b * Real.exp a) * Real.exp (n*a) :=
          mul_le_mul_of_nonneg_right (row n b hb) (Real.exp_nonneg _)
        _ = _ := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          push_cast
          ring


end DPBridge

/- DPCoarseCell -/
open MeasureTheory
open scoped ENNReal BigOperators
namespace DPBridge

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem FinObs.mass_partition (a : FinObs X) (μ : Measure X) (S : Finset a.code) :
    μ (a.see ⁻¹' (↑S : Set a.code)) = ∑ i ∈ S, μ (a.see ⁻¹' {i}) := by
  classical
  have hh : a.see ⁻¹' (↑S : Set a.code) = ⋃ i ∈ S, a.see ⁻¹' {i} := by
    ext x; simp [eq_comm]
  rw [hh]
  apply measure_biUnion_finset
  · intro i _ j _ hij
    exact Set.disjoint_left.mpr fun x hi hj => hij (hi.symm.trans hj)
  · exact fun i _ => a.measurable_fiber i

theorem FinObs.mass_univ (a : FinObs X) (μ : Measure X) :
    ∑ i, μ (a.see ⁻¹' {i}) = μ Set.univ := by
  rw [← a.mass_partition μ Finset.univ, Finset.coe_univ, Set.preimage_univ]

noncomputable def fillCell (a : FinObs X) (D : ProbabilityMeasure X) (x₀ : X)
    (i : a.code) : Measure X :=
  let μ : Measure X := D
  let S := a.see ⁻¹' ({i} : Set a.code)
  if μ S = 0 then Measure.dirac x₀ else (μ S)⁻¹ • μ.restrict S

instance fillCell_prob (a : FinObs X) (D : ProbabilityMeasure X) (x₀ : X) (i : a.code) :
    IsProbabilityMeasure (fillCell a D x₀ i) := by
  classical
  unfold fillCell
  dsimp only
  split_ifs with h
  · infer_instance
  · constructor
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      ENNReal.inv_mul_cancel h (measure_ne_top (D : Measure X) _)]

theorem restrict_cell (a : FinObs X) (D : ProbabilityMeasure X) (x₀ : X) (i : a.code) :
    (D : Measure X).restrict (a.see ⁻¹' {i}) =
      (D : Measure X) (a.see ⁻¹' {i}) • fillCell a D x₀ i := by
  classical
  unfold fillCell
  dsimp only
  split_ifs with h
  · rw [h, zero_smul, Measure.restrict_eq_zero.mpr h]
  · rw [smul_smul, ENNReal.mul_inv_cancel h (measure_ne_top (D : Measure X) _), one_smul]

noncomputable def fillSample {n : ℕ} (a : FinObs X) (D : ProbabilityMeasure X)
    (x₀ : X) (t : Fin n → a.code) : Measure (Fin n → X) :=
  Measure.pi (fun i => fillCell a D x₀ (t i))

instance fillSample_prob {n : ℕ} (a : FinObs X) (D : ProbabilityMeasure X)
    (x₀ : X) (t : Fin n → a.code) : IsProbabilityMeasure (fillSample a D x₀ t) := by
  unfold fillSample
  infer_instance

noncomputable def obsPrior (a : FinObs X) (D : ProbabilityMeasure X) (i : a.code) : ℝ :=
  (D : Measure X).real (a.see ⁻¹' {i})

theorem obsPrior_norm (a : FinObs X) (D : ProbabilityMeasure X) :
    ∑ i, obsPrior a D i = 1 := by
  unfold obsPrior Measure.real
  rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top (D : Measure X) _),
    a.mass_univ,measure_univ, ENNReal.toReal_one]

theorem weight_eq_prod {K : Type} (w : K → ℝ) :
    {n : ℕ} → ∀ t : Fin n → K, weight w t = ∏ i, w (t i)
  | 0, _ => by simp [weight]
  | n+1, t => by
      rw [weight,Fin.prod_univ_succ,weight_eq_prod]
      rfl

theorem restrict_sample_cell {n : ℕ} (a : FinObs X) (D : ProbabilityMeasure X)
    (x₀ : X) (t : Fin n → a.code) :
    (Measure.pi (fun _ : Fin n => (D : Measure X))).restrict (a.seeSample ⁻¹' {t}) =
      ENNReal.ofReal (weight (obsPrior a D) t) • fillSample a D x₀ t := by
  rw [a.sample_fiber, Measure.restrict_pi_pi]
  unfold fillSample
  apply Measure.pi_eq
  intro S hS
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
  simp_rw [restrict_cell a D x₀, Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  congr 1
  rw [weight_eq_prod]
  unfold obsPrior Measure.real
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
  simp [ENNReal.ofReal_toReal, measure_ne_top]


theorem sample_cell_mass {n : ℕ} (a : FinObs X) (D : ProbabilityMeasure X)
    (x₀ : X) (t : Fin n → a.code) :
    (Measure.pi (fun _ : Fin n => (D : Measure X))) (a.seeSample ⁻¹' {t}) =
      ENNReal.ofReal (weight (obsPrior a D) t) := by
  have he := congrArg (fun (μ : Measure (Fin n → X)) => μ Set.univ) (restrict_sample_cell a D x₀ t)
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Measure.smul_apply,
    smul_eq_mul, measure_univ, mul_one] at he
  exact he

end DPBridge

/- DPRejectTransfer -/
open MeasureTheory DPVerify
open scoped ENNReal BigOperators
namespace DPBridge

variable {X : Type} [MeasurableSpace X] {s : ℕ}

theorem original_msg_sum (P : OneRoundProtocol X s) (S : Fin s → X) :
    ∑ m, originalMsg P S m = 1 := by
  let o : FinObs P.M := ⟨P.M,inferInstance,id,fun _ => MeasurableSet.of_discrete⟩
  have hm : Measurable (P.msg S) := P.measurable_msg.comp (measurable_const.prodMk measurable_id)
  haveI : IsProbabilityMeasure (P.msgLaw S) :=
    Measure.isProbabilityMeasure_map (μ:=P.seedLaw) hm.aemeasurable
  have hh := o.mass_univ (P.msgLaw S)
  change ∑ m, P.msgLaw S {m} = _ at hh
  unfold originalMsg Measure.real
  rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),hh,measure_univ, ENNReal.toReal_one]

theorem marginal_rejection_transfer (P : OneRoundProtocol X s) (f : P.M → P.Ans)
    (D : ProbabilityMeasure X) (μ : P.M → ℝ) (hμ1 : ∀ m, μ m ≤ 1) :
    (∫ S, ∑ m, μ m*(1-originalCond P S m (f m)) ∂
      (Measure.pi fun _ : Fin s => (D : Measure X))) ≤
      1-P.accept f D +
      ∫ S, ∑ m, max (μ m-originalMsg P S m) 0 ∂(Measure.pi fun _ : Fin s => (D : Measure X)) := by
  let V := Measure.pi fun _ : Fin s => (D : Measure X)
  haveI : IsProbabilityMeasure V := by unfold V; infer_instance
  have hc m : Integrable (fun S => originalCond P S m (f m)) V :=
    Integrable.of_mem_Icc (a:=0) (b:=1) (originalCond_measurable P m (f m)).aemeasurable
      (ae_of_all _ fun S => originalCond_bounds P S m (f m))
  have hi m : Integrable (fun S => max (μ m-originalMsg P S m) 0) V := by
    have hm : Measurable (fun S => originalMsg P S m) := meas_original_msg P (f m) m
    apply Integrable.of_mem_Icc (a:=0) (b:=1)
      ((measurable_const.sub hm).max measurable_const).aemeasurable
    refine ae_of_all _ fun S => ⟨le_max_right ..,max_le ?_ zero_le_one⟩
    change μ m-originalMsg P S m ≤ 1
    linarith [hμ1 m, show 0 ≤ originalMsg P S m from ENNReal.toReal_nonneg]
  have hiP : Integrable (fun S => ∑ m, originalAtom P S m (f m) true) V :=
    integrable_finsetSum Finset.univ (fun m _ => originalAtom_integrable P m (f m) true _)
  have hiL : Integrable (fun S => ∑ m, μ m*(1-originalCond P S m (f m))) V :=
    integrable_finsetSum Finset.univ (fun m _ => ((integrable_const 1).sub (hc m)).const_mul _)
  have hiR : Integrable (fun S => ∑ m, max (μ m-originalMsg P S m) 0) V :=
    integrable_finsetSum Finset.univ (fun m _ => hi m)
  have hP : P.accept f D = ∫ S, ∑ m, originalAtom P S m (f m) true ∂V := by
    rw [original_accept_split P f D,integral_finsetSum Finset.univ
      (fun m _ => originalAtom_integrable P m (f m) true _)]
  rw [hP]
  calc
    _ ≤ ∫ S, (1-(∑ m, originalAtom P S m (f m) true)) +
        (∑ m, max (μ m-originalMsg P S m) 0) ∂V := by
      apply integral_mono hiL (((integrable_const 1).sub hiP).add hiR)
      intro S
      change (∑ m, μ m*(1-originalCond P S m (f m))) ≤
        (1-(∑ m, originalAtom P S m (f m) true)) + ∑ m, max (μ m-originalMsg P S m) 0
      have hh := bounded_score_move (originalMsg P S) μ (fun m => 1-originalCond P S m (f m))
        (fun m => sub_nonneg.mpr (originalCond_bounds P S m (f m)).2)
        (fun m => by linarith [(originalCond_bounds P S m (f m)).1])
      simpa only [mul_sub,mul_one,Finset.sum_sub_distrib,mass_cond,original_msg_sum] using hh
    _ = (∫ S, 1-(∑ m, originalAtom P S m (f m) true) ∂V) +
        (∫ S, ∑ m, max (μ m-originalMsg P S m) 0 ∂V) :=
      integral_add ((integrable_const 1).sub hiP) hiR
    _ = _ := by
      have h := integral_sub (integrable_const (1:ℝ)) hiP
      change ∫ S, (1-(∑ m, originalAtom P S m (f m) true)) ∂V = _ at h
      rw [h,integral_const]
      simp [V]

end DPBridge

/- DPProtocolMarginal -/
open MeasureTheory DPVerify
open scoped ENNReal BigOperators
namespace DPBridge

variable {X : Type} [MeasurableSpace X] {s : ℕ}

noncomputable def msgMarginal (P : OneRoundProtocol X s) (D : ProbabilityMeasure X) (m : P.M) : ℝ :=
  ∫ S, originalMsg P S m ∂(Measure.pi fun _ : Fin s => (D : Measure X))

theorem msgMarginal_nonneg (P : OneRoundProtocol X s) (D : ProbabilityMeasure X) (m : P.M) :
    0 ≤ msgMarginal P D m := integral_nonneg (fun _ => ENNReal.toReal_nonneg)

theorem msgMarginal_le_one (P : OneRoundProtocol X s) (a : P.Ans) (D : ProbabilityMeasure X) (m : P.M) :
    msgMarginal P D m ≤ 1 := by
  let V := Measure.pi fun _ : Fin s => (D : Measure X)
  have hi : Integrable (fun S => originalMsg P S m) V :=
    Integrable.of_mem_Icc (a:=0) (b:=1) (meas_original_msg P a m).aemeasurable
      (ae_of_all _ fun S => ⟨ENNReal.toReal_nonneg,original_msg_le_one P S m⟩)
  have h := integral_mono hi (integrable_const (1:ℝ)) (fun S => original_msg_le_one P S m)
  simpa [msgMarginal,V] using h

theorem msgMarginal_sum (P : OneRoundProtocol X s) (a : P.Ans) (D : ProbabilityMeasure X) :
    ∑ m, msgMarginal P D m = 1 := by
  let V := Measure.pi fun _ : Fin s => (D : Measure X)
  have hi m : Integrable (fun S => originalMsg P S m) V :=
    Integrable.of_mem_Icc (a:=0) (b:=1) (meas_original_msg P a m).aemeasurable
      (ae_of_all _ fun S => ⟨ENNReal.toReal_nonneg,original_msg_le_one P S m⟩)
  unfold msgMarginal
  change (∑ m, ∫ S, originalMsg P S m ∂V) = 1
  rw [← integral_finsetSum Finset.univ (fun m _ => hi m)]
  simp [original_msg_sum,V]

theorem msgMarginal_positive (P : OneRoundProtocol X s) (a : P.Ans) (D : ProbabilityMeasure X) :
    (∫ S, ∑ m, max (msgMarginal P D m-originalMsg P S m) 0 ∂
      (Measure.pi fun _ : Fin s => (D : Measure X))) =
    (∫ S, (1/2:ℝ)*(∑ m, |originalMsg P S m-msgMarginal P D m|) ∂
      (Measure.pi fun _ : Fin s => (D : Measure X))) := by
  apply integral_congr_ae (ae_of_all _ _)
  intro S
  rw [sum_positivePart_eq_half_abs _ _ ((original_msg_sum P S).trans (msgMarginal_sum P a D).symm)]
  simp_rw [abs_sub_comm (msgMarginal P D _)]
  ring

end DPBridge

/- DPProtocolSoundness -/
open MeasureTheory DPVerify
open scoped ENNReal BigOperators
namespace DPBridge

variable {X : Type} [MeasurableSpace X] {s : ℕ}

theorem converted_sound_general (P : OneRoundProtocol X s) (hM : 1 < Fintype.card P.M)
    (D : ProbabilityMeasure X) (μ : P.M → ℝ) (hμ : ∀ m, 0 ≤ μ m) (hμ1 : ∀ m, μ m ≤ 1)
    (α ρ : ℝ)
    (hSound : ∀ f : P.M → P.Ans, P.accept f D ≤ α)
    (hPos : (∫ S, ∑ m, max (μ m-originalMsg P S m) 0 ∂(Measure.pi fun _ : Fin s => (D : Measure X))) ≤ ρ)
    (hAbs : (∫ S, ∑ m, |originalMsg P S m-μ m| ∂(Measure.pi fun _ : Fin s => (D : Measure X))) ≤ 2*ρ)
    (g : (Fin (2*Nat.clog 2 (Fintype.card P.M)) → Bool) → P.M×P.Ans) :
    (convertedAM P hM).accept g D ≤ 20*Real.pi*(α+ρ)+80*Real.pi*ρ := by
  let V := Measure.pi fun _ : Fin s => (D : Measure X)
  let U := Fin (2*Nat.clog 2 (Fintype.card P.M)) → Bool
  let W : ℝ := ((2:ℝ)^(2*Nat.clog 2 (Fintype.card P.M)))⁻¹
  let G m (u : U) := gateTotal ((protocolU P.M hM m u)^2/(20:ℝ)^2) (μ m)
  let b m a := ∫ S, originalCond P S m a ∂V
  letI : Nonempty P.Ans := ⟨(g (fun _ => false)).2⟩
  haveI : IsProbabilityMeasure V := by unfold V; infer_instance
  have hb m a : 0 ≤ b m a := integral_nonneg (fun S => (originalCond_bounds P S m a).1)
  have hG m u : 0 ≤ G m u := by
    have hu := protocolU_pos hM m u
    unfold G gateTotal
    positivity
  have hGavg m : (∑ u, W*G m u) ≤ 20*Real.pi*μ m :=
    affine_gate_mean hM 20 (by norm_num) m (μ m) (hμ m)
  have hSf (f : P.M → P.Ans) : (∑ m, μ m*b m (f m)) ≤ α+ρ := by
    have hh := marginal_accept_transfer P f D μ hμ hμ1
    change (∑ m, μ m*b m (f m)) ≤ _ at hh
    linarith only [hh,hSound f,hPos]
  have hF := frozen_response_bound (fun _ : U => W) (fun _ => by unfold W; positivity)
    G hG b hb μ (20*Real.pi) (α+ρ) (by positivity) hGavg hSf
    (fun u => (g u).1) (fun u => (g u).2)
  have hfIntegr (u : U) : Integrable (fun S => originalCond P S (g u).1 (g u).2) V :=
    Integrable.of_mem_Icc (a:=0) (b:=1) (originalCond_measurable P (g u).1 (g u).2).aemeasurable
      (ae_of_all _ (fun S => originalCond_bounds P S (g u).1 (g u).2))
  have hEq : (∫ S, frozenAccProb P hM μ g S ∂V) = ∑ u, W*(G (g u).1 u * b (g u).1 (g u).2) := by
    change (∫ S, ∑ u, W*(G (g u).1 u*originalCond P S (g u).1 (g u).2) ∂V) = _
    rw [integral_finsetSum Finset.univ (fun u _ => ((hfIntegr u).const_mul _).const_mul _)]
    simp only [integral_const_mul,b]
    rfl
  have hD := (abs_le.mp (gate_freezing_integral P hM D μ hμ hμ1 g)).2
  change _ - (∫ S, frozenAccProb P hM μ g S ∂V) ≤ _ at hD
  rw [hEq] at hD
  have hh := mul_le_mul_of_nonneg_left hAbs (show 0 ≤ 40*Real.pi by positivity)
  nlinarith only [hF,hD,hh]

end DPBridge

/- DPGridHits -/
open scoped BigOperators
namespace DPBridge

noncomputable def hit (a u : ℝ) : ℝ := if u ≤ a then 1 else 0

theorem gridHits_exact {F : Type} [Fintype F] [Nonempty F] {a : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ∑ z : F, hit a (fieldGrid z) = (⌊(Fintype.card F:ℝ)*a⌋₊:ℝ) := by
  classical
  let L := Fintype.card F
  let k := ⌊(L:ℝ)*a⌋₊
  have hL : (0:ℝ) < L := by exact_mod_cast Fintype.card_pos
  have hA : 0 ≤ (L:ℝ)*a := by positivity
  have hk : k ≤ L := by
    apply Nat.floor_le_of_le
    exact (mul_le_mul_of_nonneg_left ha1 hL.le).trans_eq (mul_one _)
  have he (i : ℕ) :
      hit a (((i:ℝ)+1)/(L:ℝ)) = if i < k then 1 else 0 := by
    have hh : (((i:ℝ)+1)/(L:ℝ) ≤ a) ↔ i < k := by
      rw [div_le_iff₀ hL, mul_comm a, show (i:ℝ)+1 = ((i+1:ℕ):ℝ) by norm_num,
        ← Nat.le_floor_iff hA]
      exact Nat.succ_le_iff
    simp [hit,hh]
  calc
    _ = ∑ z : Fin L, hit a (((z.val:ℝ)+1)/(L:ℝ)) :=
      Fintype.sum_equiv (Fintype.equivFin F) _ _ (by intro z; rfl)
    _ = ∑ i ∈ Finset.range L, hit a (((i:ℝ)+1)/(L:ℝ)) :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ => hit a (((i:ℝ)+1)/(L:ℝ))) L
    _ = ∑ i ∈ Finset.range L, (if i < k then (1:ℝ) else 0) := by simp only [he]
    _ = (k:ℝ) := by
      rw [← Finset.sum_filter]
      have hh : (Finset.range L).filter (fun i => i < k) = Finset.range k := by
        ext i; simp only [Finset.mem_filter,Finset.mem_range]; omega
      rw [hh]
      simp

theorem gridHits_bounds {F : Type} [Fintype F] [Nonempty F] {a : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    a - 1/(Fintype.card F:ℝ) ≤
      (1/(Fintype.card F:ℝ))*(∑ z : F, hit a (fieldGrid z)) ∧
    (1/(Fintype.card F:ℝ))*(∑ z : F, hit a (fieldGrid z)) ≤ a := by
  let L := Fintype.card F
  have hL : (0:ℝ) < L := by exact_mod_cast Fintype.card_pos
  rw [gridHits_exact ha ha1]
  change a-1/(L:ℝ) ≤ (1/(L:ℝ))*(⌊(L:ℝ)*a⌋₊:ℝ) ∧ _ ≤ a
  have hl := Nat.lt_floor_add_one ((L:ℝ)*a)
  have hu := Nat.floor_le (show 0 ≤ (L:ℝ)*a by positivity)
  rw [one_div, inv_mul_eq_div]
  constructor
  · apply (le_div_iff₀ hL).2
    have h : (a-(L:ℝ)⁻¹)*(L:ℝ) = a*L-1 := by field_simp [hL.ne']
    rw [h]
    nlinarith only [hl]
  · exact (div_le_iff₀ hL).2 (by simpa [mul_comm] using hu)

end DPBridge

/- DPHonestMoments -/
open scoped BigOperators
namespace DPBridge

/-- Finite second-moment bound for finding at least one eligible item. -/
theorem oneOrMore {U : Type} [Fintype U]
    (w z : U → ℝ) (hw : ∀ u, 0 ≤ w u) (hz : ∀ u, 0 ≤ z u)
    (hmean : 5 ≤ ∑ u, w u*z u)
    (hsecond : ∑ u, w u*z u^2 ≤ (∑ u, w u*z u)^2+(∑ u, w u*z u)) :
    5/6 ≤ ∑ u, w u*(if 0 < z u then 1 else 0) := by
  classical
  let a u := Real.sqrt (w u)*z u
  let b u := Real.sqrt (w u)*(if 0 < z u then 1 else 0)
  let m := ∑ u, w u*z u
  let p := ∑ u, w u*(if 0 < z u then 1 else 0)
  have he : (∑ u, a u*b u) = m := by
    unfold m
    apply Finset.sum_congr rfl
    intro u _
    unfold a b
    split_ifs with h
    · have hsq := Real.sq_sqrt (hw u)
      rw [mul_one]
      calc
        _ = (Real.sqrt (w u))^2*z u := by ring
        _ = _ := by rw [hsq]
    · have h0 : z u = 0 := le_antisymm (le_of_not_gt h) (hz u)
      simp [h0]
  have ha : (∑ u, (a u)^2) = ∑ u, w u*z u^2 := by
    apply Finset.sum_congr rfl
    intro u _
    unfold a
    rw [mul_pow,Real.sq_sqrt (hw u)]
  have hb : (∑ u, (b u)^2) = p := by
    unfold p
    apply Finset.sum_congr rfl
    intro u _
    unfold b
    rw [mul_pow,Real.sq_sqrt (hw u)]
    split_ifs <;> norm_num
  have H := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  rw [he,ha,hb] at H
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun u _ => mul_nonneg (hw u) (by split_ifs <;> norm_num)
  have hM : 5 ≤ m := hmean
  have hS : m^2 ≤ (m^2+m)*p := H.trans (mul_le_mul_of_nonneg_right hsecond hp0)
  have hN : 0 < m^2+m := by positivity
  change (5:ℝ)/6 ≤ p
  have H5 : (5:ℝ)/6 * (m^2+m) ≤ m^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ m - 5 by linarith) (show 0 ≤ m by linarith)]
  exact le_of_mul_le_mul_right ((H5.trans hS).trans_eq (mul_comm _ p)) hN

/-- A sum of pairwise independent indicators has second moment at most
the square of its mean plus its mean. -/
theorem indicators_second_moment {M U : Type} [Fintype M] [Fintype U]
    (w : U → ℝ) (e : M → U → ℝ) (pr : M → ℝ)
    (hId : ∀ i u, e i u * e i u = e i u)
    (hMean : ∀ i, ∑ u, w u*e i u = pr i)
    (hCross : ∀ i j, i ≠ j → ∑ u, w u*(e i u * e j u) = pr i*pr j) :
    ∑ u, w u*(∑ i, e i u)^2 ≤ (∑ i, pr i)^2+∑ i, pr i := by
  classical
  have H : (∑ u, w u*(∑ i, e i u)^2) = ∑ i, ∑ j, ∑ u, w u*(e i u*e j u) := by
    simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  rw [H]
  have hrow (i : M) :
      ∑ j, ∑ u, w u*(e i u*e j u) =
      pr i + pr i*(∑ j, pr j) - (pr i)^2 := by
    have hh : ∑ j ∈ Finset.univ.erase i, ∑ u, w u*(e i u*e j u) =
        ∑ j ∈ Finset.univ.erase i, pr i*pr j := by
      exact Finset.sum_congr rfl fun j hj => hCross i j (Ne.symm (Finset.ne_of_mem_erase hj))
    have h₀ : (∑ u, w u*(e i u*e i u)) = pr i := by simp_rw [hId]; exact hMean i
    have H₁ := Finset.sum_erase_add (s:=Finset.univ) (f:=fun j => ∑ u, w u*(e i u*e j u)) (Finset.mem_univ i)
    have H₂ := Finset.sum_erase_add (s:=Finset.univ) (f:=fun j => pr i*pr j) (Finset.mem_univ i)
    rw [hh,h₀] at H₁
    simp only [← Finset.mul_sum] at H₁ H₂
    nlinarith only [H₁,H₂]
  simp_rw [hrow,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul]
  have h : 0 ≤ ∑ i, (pr i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith only [h]

end DPBridge

/- DPHonestGrid -/
open DPVerify
open scoped BigOperators
namespace DPBridge

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem affine_pair_mean {F U : Type} [Field F] [Fintype F] [Fintype U]
    (seed : U ≃ F×F) {x y : F} (h : x ≠ y) (f g : F → ℝ) :
    (∑ u, ((Fintype.card U:ℝ)⁻¹) * (f (affineHash (seed u) x)*g (affineHash (seed u) y))) =
      ((∑ u, ((Fintype.card U:ℝ)⁻¹)*f (affineHash (seed u) x))) *
      ((∑ u, ((Fintype.card U:ℝ)⁻¹)*g (affineHash (seed u) y))) := by
  let L : ℝ := Fintype.card F
  have hL : 0 < L := by dsimp [L]; exact_mod_cast Fintype.card_pos
  have hU : (Fintype.card U:ℝ) = L*L := by
    dsimp [L]
    rw [Fintype.card_congr seed,Fintype.card_prod,Nat.cast_mul]
  have hrel (r : F → ℝ) : (∑ u : U, r (seed u).1) = ∑ z : F×F, r z.1 :=
    Fintype.sum_equiv seed _ _ (by intro x; rfl)
  have hS (z : F) (r : F → ℝ) : (∑ u, r (affineHash (seed u) z)) = L*(∑ i, r i) := by
    rw [← affine_single_sum z r]
    exact Fintype.sum_equiv seed _ _ (by intro u; rfl)
  have hP : (∑ u, f (affineHash (seed u) x)*g (affineHash (seed u) y)) =
      (∑ z, f z)*(∑ z, g z) := by
    rw [← affine_pair_sum h f g]
    exact Fintype.sum_equiv seed _ _ (by intro u; rfl)
  simp_rw [← Finset.mul_sum,hU,hP,hS]
  field_simp [hL.ne']

theorem gridMean_hit_bounds {L : ℕ} (hL : 0 < L) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    a - 1/(L:ℝ) ≤ gridMean L (hit a) ∧ gridMean L (hit a) ≤ a := by
  haveI : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  have h := gridHits_bounds (F:=Fin L) ha ha1
  rw [fieldGrid_mean, Fintype.card_fin] at h
  simpa only [Fintype.card_fin] using h

/-- With threshold six times the marginal mass, the honest prover finds a
message in at least five sixths of seeds. The field size is at least the
number of messages, so rounding loses at most one unit of expected hits. -/
theorem affine_honest {M : Type} [Fintype M] (hM : 1 < Fintype.card M)
    (μ : M → ℝ) (hμ : ∀ m, 0 ≤ μ m) (hμ1 : ∑ m, μ m = 1) :
    (5:ℝ)/6 ≤
      ∑ σ : Fin (2*Nat.clog 2 (Fintype.card M)) → Bool,
        ((2:ℝ)^(2*Nat.clog 2 (Fintype.card M)))⁻¹ *
          (if ∃ m, protocolU M hM m σ ≤ 6*μ m then 1 else 0) := by
  classical
  let k := Nat.clog 2 (Fintype.card M)
  let F := GaloisField 2 k
  let U := Fin (2*k) → Bool
  let seed : U ≃ F×F := affineBitSeeds k (msg_bits_ne_zero hM)
  let L := Fintype.card F
  let w : U → ℝ := fun _ => ((2:ℝ)^(2*k))⁻¹
  let b (m : M) (σ : U) := hit (6*μ m) (protocolU M hM m σ)
  let z σ := ∑ m, b m σ
  have hL : 0 < L := Fintype.card_pos
  have hℓ : (0:ℝ) < L := by exact_mod_cast hL
  have hw (u : U) : 0 ≤ w u := by unfold w; positivity
  have hwEq (u : U) : w u = ((Fintype.card U:ℝ)⁻¹) := by simp [U,w,Fintype.card_fun]
  have hw1 : ∑ u, w u = 1 := by
    simp_rw [hwEq]
    simp [Fintype.card_ne_zero]
  have hz0 σ : 0 ≤ z σ := Finset.sum_nonneg fun m _ => by unfold b hit; split_ifs <;> norm_num
  have hz σ : (0 < z σ) ↔ ∃ m, protocolU M hM m σ ≤ 6*μ m := by
    constructor
    · contrapose!
      intro h
      have hh : ∀ m, b m σ = 0 := fun m => if_neg (not_le_of_gt (h m))
      simp [z, hh]
    · rintro ⟨m,hm⟩
      have hB : b m σ = 1 := if_pos hm
      have hle : b m σ ≤ z σ := Finset.single_le_sum (f:=fun j => b j σ)
        (fun j _ => by unfold b hit; split_ifs <;> norm_num) (Finset.mem_univ m)
      linarith
  change _ ≤ ∑ σ, w σ*(if ∃ m, protocolU M hM m σ ≤ 6*μ m then 1 else 0)
  by_cases hBig : ∃ m, 1 ≤ 6*μ m
  · obtain ⟨m,hm⟩ := hBig
    have hh : ∀ σ : U, ∃ m, protocolU M hM m σ ≤ 6*μ m :=
      fun σ => ⟨m,(protocolU_le_one hM m σ).trans hm⟩
    simp only [if_pos (hh _), mul_one, hw1]
    norm_num
  simp only [← hz]
  let pr m := ∑ σ, w σ*b m σ
  have hpr m : pr m = gridMean L (hit (6*μ m)) := by
    unfold pr b
    simp only [hwEq,protocolU]
    exact affine_grid_mean seed (messageCode M hM m) (hit (6*μ m))
  have hcard : Fintype.card M ≤ L := Fintype.card_le_of_injective _ (messageCode M hM).injective
  have hmean : 5 ≤ ∑ σ, w σ*z σ := by
    unfold z
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    change 5 ≤ ∑ m, pr m
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun m _ =>
      (gridMean_hit_bounds hL (mul_nonneg (by norm_num) (hμ m))
        (by by_contra! h; exact hBig ⟨m,h.le⟩)).1.trans_eq (hpr m).symm)
    simp only [Finset.sum_sub_distrib,← Finset.mul_sum,hμ1,mul_one,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
    have hCard : (Fintype.card M:ℝ)*(1/(L:ℝ)) ≤ 1 := by
      rw [← mul_div_assoc,mul_one]
      exact (div_le_iff₀ hℓ).2 (by rw [one_mul]; exact_mod_cast hcard)
    linarith
  have h2 : ∑ σ, w σ*(z σ)^2 ≤ (∑ σ, w σ*z σ)^2+(∑ σ, w σ*z σ) := by
    have hh (m : M) (σ : U) : b m σ*b m σ=b m σ := by unfold b hit; split_ifs <;> norm_num
    have hp (i j : M) (h : i ≠ j) : (∑ u, w u*(b i u*b j u)) = pr i*pr j := by
      have hh := affine_pair_mean seed (fun eq => h ((messageCode M hM).injective eq))
        (fun v => hit (6*μ i) (fieldGrid v)) (fun v => hit (6*μ j) (fieldGrid v))
      have hW : ((Fintype.card U:ℝ)⁻¹) = ((2:ℝ)^(2*k))⁻¹ := (hwEq (fun _ => false)).symm
      simpa only [w, hW, b,pr,protocolU,seed] using hh
    have hS := indicators_second_moment w b pr hh (fun _ => rfl) hp
    have he : (∑ σ, w σ*z σ) = ∑ m, pr m := by
      unfold z pr
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    rwa [he]
  exact oneOrMore w z hw hz0 hmean h2

end DPBridge

/- DPHonestChoice -/
open DPVerify
open scoped BigOperators
namespace DPBridge

attribute [local instance] Classical.propDecidable

noncomputable def eligibleChoice {M U : Type} (elig : M → U → Prop) (u : U) : Option M :=
  open Classical in
  if h : ∃ m, elig m u then some (Classical.choose h) else none

theorem eligibleChoice_some {M U : Type} (elig : M → U → Prop) {u : U} {m : M}
    (h : eligibleChoice elig u = some m) : elig m u := by
  classical
  unfold eligibleChoice at h
  split_ifs at h with H
  · have h' := Classical.choose_spec H
    simpa [Option.some.inj h] using h'

theorem eligibleChoice_exists {M U : Type} (elig : M → U → Prop) (u : U) :
    (∃ m, eligibleChoice elig u = some m) ↔ ∃ m, elig m u := by
  classical
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨m,eligibleChoice_some elig hm⟩
  · intro h
    exact ⟨Classical.choose h, by simp [eligibleChoice,h]⟩

/-- Selection does not increase the probability of choosing any fixed message
above its eligibility probability. A score can therefore be weighted before
summing even though the choice is made after seeing the public seed. -/
theorem eligibleChoice_expect_le {M U : Type} [Fintype M] [Fintype U]
    (w : U → ℝ) (hw : ∀ u, 0 ≤ w u) (elig : M → U → Prop)
    (loss : M → ℝ) (hL : ∀ m, 0 ≤ loss m) (W : M → ℝ)
    (hW : ∀ m, ∑ u, w u*(if elig m u then (1:ℝ) else 0) ≤ W m) :
    ∑ u, w u*((eligibleChoice elig u).elim 0 loss) ≤ ∑ m, W m*loss m := by
  classical
  have hh (u : U) : (eligibleChoice elig u).elim 0 loss ≤
      ∑ m, (if elig m u then (1:ℝ) else 0)*loss m := by
    cases e : eligibleChoice elig u with
    | none =>
      simp only [Option.elim_none]
      exact Finset.sum_nonneg fun m _ => mul_nonneg (by split_ifs <;> norm_num) (hL m)
    | some m =>
      have hi := eligibleChoice_some elig e
      change loss m ≤ _
      have h := Finset.single_le_sum (f:=fun m => (if elig m u then (1:ℝ) else 0)*loss m)
        (fun m _ => mul_nonneg (by split_ifs <;> norm_num) (hL m)) (Finset.mem_univ m)
      simpa only [if_pos hi,one_mul] using h
  calc
    _ ≤ ∑ u, w u*(∑ m, (if elig m u then (1:ℝ) else 0)*loss m) :=
      Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hh u) (hw u))
    _ = ∑ m, (∑ u, w u*(if elig m u then (1:ℝ) else 0))*loss m := by
      simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
    _ ≤ _ := Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hW m) (hL m)

theorem conditional_gate_honest {M U : Type} [Fintype M] [Fintype U]
    (w : U → ℝ) (hw : ∀ u, 0 ≤ w u) (elig : M → U → Prop)
    (b : M → ℝ) (hb : ∀ m, 0 ≤ b m) (hb1 : ∀ m, b m ≤ 1) (G : M → U → ℝ)
    (W : M → ℝ) (hW : ∀ m, ∑ u, w u*(if elig m u then (1:ℝ) else 0) ≤ W m)
    (γ : ℝ) (hγ : 0 ≤ γ) (hG : ∀ m u, elig m u → γ ≤ G m u) :
    γ*((∑ u, w u*(if ∃ m, elig m u then 1 else 0)) - ∑ m, W m*(1-b m)) ≤
      ∑ u, w u*((eligibleChoice elig u).elim 0 (fun m => G m u*b m)) := by
  classical
  let ℓ := fun m => 1-b m
  have hL : ∀ m, 0 ≤ ℓ m := fun m => sub_nonneg.mpr (hb1 m)
  have he := eligibleChoice_expect_le w hw elig ℓ hL W hW
  have hh (u : U) : γ*((if ∃ m, elig m u then (1:ℝ) else 0)-(eligibleChoice elig u).elim 0 ℓ) ≤
      (eligibleChoice elig u).elim 0 (fun m => G m u*b m) := by
    cases e : eligibleChoice elig u with
    | none =>
      have hh : ¬∃ m, elig m u := by
        intro h
        obtain ⟨m,hm⟩ := (eligibleChoice_exists elig u).2 h
        rw [e] at hm
        contradiction
      simp [hh]
    | some m =>
      have hi := eligibleChoice_some elig e
      rw [if_pos ⟨m,hi⟩]
      change γ*(1-(1-b m)) ≤ G m u*b m
      rw [sub_sub_cancel]
      exact mul_le_mul_of_nonneg_right (hG m u hi) (hb m)
  have hS := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => mul_le_mul_of_nonneg_left (hh u) (hw u))
  have hEq : (∑ u, w u*(γ*((if ∃ m, elig m u then (1:ℝ) else 0)-(eligibleChoice elig u).elim 0 ℓ))) =
      γ*((∑ u, w u*(if ∃ m, elig m u then (1:ℝ) else 0)) -
        ∑ u, w u*((eligibleChoice elig u).elim 0 ℓ)) := by
    simp only [Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
    congr 1 <;> (apply Finset.sum_congr rfl; intro u _; ring)
  rw [hEq] at hS
  have hh := mul_le_mul_of_nonneg_left he hγ
  change γ*((∑ u, w u*(if ∃ m, elig m u then 1 else 0))-∑ m, W m*ℓ m) ≤ _
  nlinarith only [hS,hh]

end DPBridge

/- DPHonestGateExact -/
open DPVerify
open scoped BigOperators
namespace DPBridge

attribute [local instance] Classical.propDecidable
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem affine_hit_upper {M : Type} [Fintype M] (hM : 1 < Fintype.card M)
    (m : M) (a : ℝ) (ha : 0 ≤ a) :
    (∑ u, ((2:ℝ)^(2*Nat.clog 2 (Fintype.card M)))⁻¹ *
      hit a (protocolU M hM m u)) ≤ a := by
  let k := Nat.clog 2 (Fintype.card M)
  let F := GaloisField 2 k
  let U := Fin (2*k) → Bool
  let w : ℝ := ((2:ℝ)^(2*k))⁻¹
  have hw : w = ((Fintype.card U:ℝ)⁻¹) := by simp [U,w,Fintype.card_fun]
  have hw1 : (∑ _ : U, w) = 1 := by rw [hw]; simp [Fintype.card_ne_zero]
  have hL : 0 < Fintype.card F := Fintype.card_pos
  by_cases h : a ≤ 1
  · have hh := affine_grid_mean (affineBitSeeds k (msg_bits_ne_zero hM)) (messageCode M hM m) (hit a)
    have hG := (gridMean_hit_bounds hL ha h).2
    have hw' : ((Fintype.card (Fin (2*k) → Bool):ℝ)⁻¹) = ((2:ℝ)^(2*k))⁻¹ := hw.symm
    rw [hw'] at hh
    exact hh.le.trans hG
  · have hit1 (u : U) : hit a (protocolU M hM m u) = 1 :=
      if_pos ((protocolU_le_one hM m u).trans (le_of_not_ge h))
    change (∑ u : U, w*hit a (protocolU M hM m u)) ≤ a
    simpa [hit1,hw1] using le_of_not_ge h

/-- Finite public-seed completeness with the gate evaluated at the frozen
marginal. The score b may still depend on the sampled data. -/
theorem affine_honest_gate {M : Type} [Fintype M] (hM : 1 < Fintype.card M)
    (μ b : M → ℝ) (hμ : ∀ m, 0 ≤ μ m) (hμ1 : ∑ m, μ m = 1)
    (hb : ∀ m, 0 ≤ b m) (hb1 : ∀ m, b m ≤ 1) (m₀ : M) :
    let U := Fin (2*Nat.clog 2 (Fintype.card M)) → Bool
    let W := ((2:ℝ)^(2*Nat.clog 2 (Fintype.card M)))⁻¹
    let g : U → M := fun u => (eligibleChoice (fun m u => protocolU M hM m u ≤ 6*μ m) u).getD m₀
    (100:ℝ)/109*((5:ℝ)/6-6*(∑ m, μ m*(1-b m))) ≤
      ∑ u, W*(gateTotal ((protocolU M hM (g u) u)^2/(20:ℝ)^2) (μ (g u))*b (g u)) := by
  dsimp only
  let U := Fin (2*Nat.clog 2 (Fintype.card M)) → Bool
  let W : ℝ := ((2:ℝ)^(2*Nat.clog 2 (Fintype.card M)))⁻¹
  let e (m : M) (u : U) := protocolU M hM m u ≤ 6*μ m
  let G (m : M) (u : U) := gateTotal ((protocolU M hM m u)^2/(20:ℝ)^2) (μ m)
  have hw : 0 ≤ W := by unfold W; positivity
  have hElig (m : M) : (∑ u : U,W*(if e m u then (1:ℝ) else 0)) ≤ 6*μ m :=
    affine_hit_upper hM m (6*μ m) (mul_nonneg (by norm_num) (hμ m))
  have hg (m : M) (u : U) (hu : e m u) : (100:ℝ)/109 ≤ G m u := by
    have hh := gateTotal_large_of_threshold (κ:=20) (t:=6) (by norm_num)
      (protocolU_pos hM m u) (hμ m) (by norm_num) hu
    norm_num at hh ⊢
    convert hh using 1 <;> norm_num [G]
  have H := conditional_gate_honest (fun _ : U => W) (fun _ => hw) e b hb hb1 G
    (fun m => 6*μ m) hElig ((100:ℝ)/109) (by norm_num) hg
  have ho : (5:ℝ)/6 ≤ ∑ u : U, W*(if ∃ m,e m u then 1 else 0) := affine_honest hM μ hμ hμ1
  have h6 : (∑ m, 6*μ m*(1-b m)) = 6*(∑ m, μ m*(1-b m)) := by simp [Finset.mul_sum,mul_assoc]
  rw [h6] at H
  have H' := mul_le_mul_of_nonneg_left
    (sub_le_sub_right ho (6*(∑ m,μ m*(1-b m)))) (show (0:ℝ) ≤ 100/109 by norm_num)
  refine (H'.trans H).trans ?_
  apply Finset.sum_le_sum
  intro u _
  apply mul_le_mul_of_nonneg_left _ hw
  change (eligibleChoice e u).elim 0 (fun m => G m u*b m) ≤
    G ((eligibleChoice e u).getD m₀) u*b ((eligibleChoice e u).getD m₀)
  cases q : eligibleChoice e u with
  | none =>
    have hN := hb m₀
    have hU := protocolU_pos hM m₀ u
    simp only [Option.elim_none,Option.getD_none,G,gateTotal]
    positivity
  | some m => rfl

end DPBridge

/- DPProtocolCompleteness -/
open MeasureTheory DPVerify
open scoped ENNReal BigOperators
namespace DPBridge

variable {X : Type} [MeasurableSpace X] {s : ℕ}

theorem converted_complete_general (P : OneRoundProtocol X s) (hM : 1 < Fintype.card P.M)
    (D : ProbabilityMeasure X) (μ : P.M → ℝ)
    (hμ : ∀ m, 0 ≤ μ m) (hμ1 : ∀ m, μ m ≤ 1) (hμN : ∑ m, μ m = 1)
    (α ρ : ℝ) (f : P.M → P.Ans)
    (hR : (∫ S, ∑ m, μ m*(1-originalCond P S m (f m)) ∂
      (Measure.pi fun _ : Fin s => (D : Measure X))) ≤ α+ρ)
    (hAbs : (∫ S, ∑ m, |originalMsg P S m-μ m| ∂
      (Measure.pi fun _ : Fin s => (D : Measure X))) ≤ 2*ρ) :
    ∃ g : (Fin (2*Nat.clog 2 (Fintype.card P.M)) → Bool) → P.M×P.Ans,
      (100:ℝ)/109*((5:ℝ)/6-6*(α+ρ)) - 80*Real.pi*ρ ≤ (convertedAM P hM).accept g D := by
  classical
  let V := Measure.pi fun _ : Fin s => (D : Measure X)
  let U := Fin (2*Nat.clog 2 (Fintype.card P.M)) → Bool
  let W : ℝ := ((2:ℝ)^(2*Nat.clog 2 (Fintype.card P.M)))⁻¹
  haveI : IsProbabilityMeasure V := by unfold V; infer_instance
  let m₀ : P.M := Classical.choice (Fintype.card_pos_iff.mp (by omega))
  let m (u : U) := (eligibleChoice (fun m u => protocolU P.M hM m u ≤ 6*μ m) u).getD m₀
  let g (u : U) := (m u,f (m u))
  refine ⟨g,?_⟩
  have hC (m : P.M) : Integrable (fun S => originalCond P S m (f m)) V :=
    Integrable.of_mem_Icc (a:=0) (b:=1) (originalCond_measurable P m (f m)).aemeasurable
      (ae_of_all _ (fun S => originalCond_bounds P S m (f m)))
  let R S := ∑ m, μ m*(1-originalCond P S m (f m))
  have hiR : Integrable R V :=
    integrable_finsetSum Finset.univ (fun m _ => ((integrable_const 1).sub (hC m)).const_mul _)
  have hiF : Integrable (fun S => frozenAccProb P hM μ g S) V := by
    apply integrable_finsetSum Finset.univ
    intro u _
    exact ((hC (m u)).const_mul (gateTotal ((protocolU P.M hM (m u) u)^2/(20:ℝ)^2) (μ (m u)))).const_mul W
  have hh (S : Fin s → X) : (100:ℝ)/109*((5:ℝ)/6-6*R S) ≤ frozenAccProb P hM μ g S :=
    affine_honest_gate hM μ (fun m => originalCond P S m (f m)) hμ hμN
      (fun m => (originalCond_bounds P S m (f m)).1) (fun m => (originalCond_bounds P S m (f m)).2) m₀
  have hFrozen := integral_mono (((integrable_const ((5:ℝ)/6)).sub (hiR.const_mul 6)).const_mul (100/109))
    hiF hh
  rw [integral_const_mul] at hFrozen
  change (100:ℝ)/109*(∫ S, (5:ℝ)/6-6*R S ∂V) ≤ _ at hFrozen
  rw [integral_sub (integrable_const _) (hiR.const_mul 6),integral_const,integral_const_mul] at hFrozen
  simp at hFrozen
  have hS := (abs_le.mp (gate_freezing_integral P hM D μ hμ hμ1 g)).1
  change _ ≤ (convertedAM P hM).accept g D-(∫ S, frozenAccProb P hM μ g S ∂V) at hS
  have hAbs' := mul_le_mul_of_nonneg_left hAbs (show 0 ≤ 40*Real.pi by positivity)
  change (∫ S, R S ∂V) ≤ α+ρ at hR
  linarith only [hFrozen,hR,hS,hAbs']

end DPBridge

/- DPProtocolConstantsNew -/
namespace DPBridge

theorem conversion_constants (hp : Real.pi ≤ 3.1416) {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : ρ ≤ 1/10000) :
    (733:ℝ)/1000 ≤ (100:ℝ)/109*((5:ℝ)/6-6*((1:ℝ)/1000+ρ))-80*Real.pi*ρ ∧
    20*Real.pi*((1:ℝ)/1000+ρ)+80*Real.pi*ρ ≤ (943:ℝ)/10000 := by
  have hP := Real.pi_pos.le
  have h := mul_le_mul hp hr hρ (by norm_num)
  constructor <;> nlinarith only [h,hp,hr]

end DPBridge

/- DPProtocolMultimessage -/
open MeasureTheory DPVerify
open scoped ENNReal BigOperators
namespace DPBridge

variable {X : Type} [MeasurableSpace X] {s : ℕ}

theorem multi_message_bounds (P : OneRoundProtocol X s) (hM : 1 < Fintype.card P.M)
    (a₀ : P.Ans) (hp : Real.pi ≤ 3.1416) (D : ProbabilityMeasure X)
    (ρ : ℝ) (hr : ρ ≤ 1/10^4)
    (A : RandAlg X P.M s) (hLaw : ∀ S, A.law S = P.msgLaw S) (hRep : IsReplicableAt A D ρ) :
    ((∃ f : P.M → P.Ans, 0.999 ≤ P.accept f D) →
      ∃ g : (Fin (convertedAM P hM).nbits → Bool) → (convertedAM P hM).B,
        0.733 ≤ (convertedAM P hM).accept g D) ∧
    ((∀ f : P.M → P.Ans, P.accept f D ≤ 0.001) →
      ∀ g : (Fin (convertedAM P hM).nbits → Bool) → (convertedAM P hM).B,
        (convertedAM P hM).accept g D ≤ 0.0943) := by
  let V := Measure.pi fun _ : Fin s => (D : Measure X)
  let μ := msgMarginal P D
  have h := (DPVerify.expected_tv_le_disagreement X P.M s A D).2 ρ hRep
  simp_rw [hLaw] at h
  change (∫ S, (1/2:ℝ)*(∑ m, |originalMsg P S m-μ m|) ∂V) ≤ ρ at h
  have hPos : (∫ S, ∑ m, max (μ m-originalMsg P S m) 0 ∂V) ≤ ρ := by
    rw [msgMarginal_positive P a₀ D]; exact h
  have hr0 : 0 ≤ ρ := (integral_nonneg (fun S => by positivity)).trans h
  have hAbs : (∫ S, ∑ m, |originalMsg P S m-μ m| ∂V) ≤ 2*ρ := by
    rw [integral_const_mul] at h
    linarith
  have hc := conversion_constants hp hr0 (by norm_num at hr ⊢; exact hr)
  have hμ : ∀ m, 0 ≤ μ m := msgMarginal_nonneg P D
  have hμ1 : ∀ m, μ m ≤ 1 := msgMarginal_le_one P a₀ D
  constructor
  · intro hY
    obtain ⟨f,hf⟩ := hY
    have H := marginal_rejection_transfer P f D μ hμ1
    have hR : (∫ S, ∑ m, μ m*(1-originalCond P S m (f m)) ∂V) ≤ (1:ℝ)/1000+ρ := by
      linarith only [H,hf,hPos]
    obtain ⟨g,hg⟩ := converted_complete_general P hM D μ hμ hμ1 (msgMarginal_sum P a₀ D)
      ((1:ℝ)/1000) ρ f hR hAbs
    exact ⟨g,(by norm_num : (0.733:ℝ) = 733/1000).le.trans (hc.1.trans hg)⟩
  · intro hN g
    have H := converted_sound_general P hM D μ hμ hμ1 ((1:ℝ)/1000) ρ
      (fun f => by convert hN f using 1 <;> norm_num) hPos hAbs g
    exact H.trans (hc.2.trans_eq (by norm_num))

end DPBridge

/- DPProtocolSingleton -/
open MeasureTheory DPVerify
open scoped ENNReal BigOperators
namespace DPBridge

variable {X : Type} [MeasurableSpace X] {s : ℕ}

noncomputable abbrev singleAM (P : OneRoundProtocol X s) (m₀ : P.M) : AMProtocol X s where
  nbits := 0
  B := P.Ans
  acc S _ a := originalAtom P S m₀ a true
  acc_nonneg S _ a := originalAtom_nonneg P S m₀ a true
  acc_le_one S _ a := originalAtom_le_one P S m₀ a true
  measurable_acc _ a := originalAtom_measurable P m₀ a true

def zeroSeed : Fin 0 → Bool := fun x => Fin.elim0 x

private theorem sum_zeroSeed (f : (Fin 0 → Bool) → ℝ) : ∑ u, f u = f zeroSeed := by
  simp
  congr 1


private theorem single_atom (P : OneRoundProtocol X s) (m₀ : P.M) [Subsingleton P.M]
    (S : Fin s → X) (a : P.Ans) (z : Bool) :
    bitMass (originalAtom P S m₀ a true) z = originalAtom P S m₀ a z := by
  have hm : originalMsg P S m₀ = 1 := by
    have h := original_msg_sum P S
    rw [Finset.sum_eq_single m₀] at h
    · exact h
    · intro m _ hn
      exact (hn (Subsingleton.elim _ _)).elim
    · simp
  cases z
  · simp only [bitMass, Bool.false_eq_true, if_false]
    rw [← hm,← originalAtoms_sum P S m₀ a]
    ring
  · rfl

theorem single_accept (P : OneRoundProtocol X s) (m₀ : P.M) [Subsingleton P.M]
    (D : ProbabilityMeasure X) (f : P.M → P.Ans)
    (g : (Fin 0 → Bool) → P.Ans) (hfg : f m₀ = g zeroSeed) :
    P.accept f D = (singleAM P m₀).accept g D := by
  rw [original_accept_split P f D, Finset.sum_eq_single m₀]
  · unfold AMProtocol.accept AMProtocol.accProb
    simp [singleAM,hfg]
    apply integral_congr_ae
    exact ae_of_all _ (fun S => congrArg (fun u : Fin 0 → Bool => originalAtom P S m₀ (g u) true)
      (Subsingleton.elim _ _))
  · intro m _ hn
    exact (hn (Subsingleton.elim _ _)).elim
  · simp

theorem single_private (P : OneRoundProtocol X s) (m₀ : P.M) [Subsingleton P.M] {ε δ : ℝ}
    (he : 0 ≤ ε) (hd : 0 ≤ δ) (hp : 1 ≤ 120*Real.pi) (hP : P.IsDP ε δ) :
    (singleAM P m₀).IsDP (4*ε) (120*Real.pi*δ) := by
  classical
  intro g S T hST E
  let Q := singleAM P m₀
  let f : P.M → P.Ans := fun _ => g zeroSeed
  let R : Finset Bool := Finset.univ.filter (fun z => (zeroSeed,g zeroSeed,z) ∈ E)
  have heq (B : Fin s → X) :
      ∑ t ∈ E, Q.transcript g B t = ∑ z ∈ R, originalAtom P B m₀ (f m₀) z := by
    have h := AMProtocol_transcript_sum Q B g E
    rw [h]
    simp only [Q,singleAM,pow_zero,inv_one,one_mul,sum_zeroSeed, single_atom, R, f]

  have hS := heq S
  have hT := heq T
  rw [hS,hT]
  let e : Bool ↪ P.M×Bool := ⟨fun z => (m₀,z),fun _ _ h => congrArg (fun p : P.M×Bool => p.2) h⟩
  have h := originalDP_rows P hP hST f (R.map e)
  rw [Finset.sum_map,Finset.sum_map] at h
  change _ ≤ _ at h
  have hW : ∑ z ∈ R, originalAtom P T m₀ (f m₀) z ≥ 0 :=
    Finset.sum_nonneg fun z _ => originalAtom_nonneg P T m₀ (f m₀) z
  have hExp := mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (show ε ≤ 4*ε by linarith)) hW
  have hδ := mul_le_mul_of_nonneg_right hp hd
  change (∑ z ∈ R, originalAtom P S m₀ (f m₀) z) ≤
    Real.exp ε*(∑ z ∈ R, originalAtom P T m₀ (f m₀) z)+δ at h
  nlinarith only [h,hExp,hδ]

end DPBridge

/- DPProtocolExact -/
open MeasureTheory DPVerify DPBridge
open scoped ENNReal BigOperators

private theorem probability_nonempty {T : Type} [MeasurableSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ] : Nonempty T := by
  by_contra! h
  letI : IsEmpty T := h
  have he : (Set.univ : Set T) = ∅ := by ext x; exact isEmptyElim x
  have h := measure_univ (μ:=μ)
  rw [he,measure_empty] at h
  exact zero_ne_one h

private theorem population_has_message {X : Type} [MeasurableSpace X] {s : ℕ}
    (P : OneRoundProtocol X s) (D : ProbabilityMeasure X) : Nonempty P.M := by
  let x := Classical.choice (probability_nonempty (D:Measure X))
  let r := Classical.choice (probability_nonempty P.seedLaw)
  exact ⟨P.msg (fun _ => x) r⟩

private abbrev zeroAM {X : Type} [MeasurableSpace X] {s : ℕ}
    (P : OneRoundProtocol X s) : AMProtocol X s where
  nbits := 0
  B := P.Ans
  acc _ _ _ := 0
  acc_nonneg _ _ _ := le_rfl
  acc_le_one _ _ _ := zero_le_one
  measurable_acc _ _ := measurable_const

private theorem zeroAM_private {X : Type} [MeasurableSpace X] {s : ℕ}
    (P : OneRoundProtocol X s) {ε δ : ℝ} (he : 0 ≤ ε) (hd : 0 ≤ δ) :
    (zeroAM P).IsDP ε δ := by
  intro g S T _ E
  have req (z) : (zeroAM P).transcript g S z = (zeroAM P).transcript g T z := rfl
  simp_rw [req]
  have hN : 0 ≤ ∑ t ∈ E, (zeroAM P).transcript g T t := by
    exact Finset.sum_nonneg fun t _ => by
      unfold AMProtocol.transcript
      dsimp only [zeroAM]
      split_ifs <;> norm_num
  have h := mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr he) hN
  linarith

theorem solution :
    ∃ K : ℕ, ∀ (X : Type) [MeasurableSpace X] (s : ℕ) (P : OneRoundProtocol X s) (ε δ : ℝ),
      0 ≤ ε → 0 ≤ δ → P.IsDP ε δ →
      ∃ Q : AMProtocol X s, Q.IsDP (4 * ε) (120 * Real.pi * δ) ∧ Q.comm ≤ K * P.comm ∧
        ∀ ρ : ℝ, ρ ≤ 1 / 10 ^ 4 → ∀ D : ProbabilityMeasure X,
          (∃ A : RandAlg X P.M s, (∀ S, A.law S = P.msgLaw S) ∧ IsReplicableAt A D ρ) →
          ((∃ f : P.M → P.Ans, 0.999 ≤ P.accept f D) →
              ∃ g : (Fin Q.nbits → Bool) → Q.B, 0.733 ≤ Q.accept g D) ∧
          ((∀ f : P.M → P.Ans, P.accept f D ≤ 0.001) →
              ∀ g : (Fin Q.nbits → Bool) → Q.B, Q.accept g D ≤ 0.0943) := by
  classical
  refine ⟨3,?_⟩
  intro X _ s P ε δ he hd hDP
  have he4 : 0 ≤ 4*ε := by positivity
  have hdπ : 0 ≤ 120*Real.pi*δ := by positivity
  have hzeroC : (zeroAM P).comm ≤ 3*P.comm := by
    simp only [AMProtocol.comm,zeroAM,zero_add,OneRoundProtocol.comm]
    omega
  by_cases hm : Nonempty P.M
  · let m₀ := Classical.choice hm
    by_cases ha : Nonempty P.Ans
    · let a₀ := Classical.choice ha
      by_cases hM : 1 < Fintype.card P.M
      · refine ⟨convertedAM P hM, convertedAM_private P hM he hd hDP,
          convertedAM_comm P hM, ?_⟩
        intro ρ hr D ha
        obtain ⟨A,hLaw,hRep⟩ := ha
        exact multi_message_bounds P hM a₀ Real.pi_lt_d4.le D ρ hr A hLaw hRep
      · haveI : Subsingleton P.M := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        have hp : 1 ≤ 120*Real.pi := by linarith [Real.pi_gt_three]
        refine ⟨singleAM P m₀, single_private P m₀ he hd hp hDP, ?_, ?_⟩
        · exact hzeroC
        · intro ρ hr D ha
          constructor
          · rintro ⟨f,hf⟩
            let g : (Fin 0 → Bool) → P.Ans := fun _ => f m₀
            refine ⟨g, ?_⟩
            rw [← single_accept P m₀ D f g rfl]
            linarith
          · intro hN g
            let f : P.M → P.Ans := fun _ => g zeroSeed
            rw [← single_accept P m₀ D f g rfl]
            linarith [hN f]
    · refine ⟨zeroAM P,zeroAM_private P he4 hdπ,hzeroC,?_⟩
      intro _ _ D _
      constructor
      · rintro ⟨f,_⟩; exact (ha ⟨f m₀⟩).elim
      · intro _ g
        exact (ha ⟨g zeroSeed⟩).elim
  · refine ⟨zeroAM P,zeroAM_private P he4 hdπ,hzeroC,?_⟩
    intro _ _ D _
    exact (hm (population_has_message P D)).elim

#print axioms solution
