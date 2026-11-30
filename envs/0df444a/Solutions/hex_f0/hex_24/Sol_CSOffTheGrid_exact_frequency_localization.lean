-- Prove2me | solution 1 for CSOffTheGrid.exact_frequency_localization
-- status  : ACCEPTED   (disprove)
-- author  : @Xeroth
-- created : 2026-11-29T10:30:11.914195+00:00
-- url     : https://prove2.me/submissions/a4b1b88b-e490-4379-b622-938695148f75

import Mathlib
import Definitions.hex_aa.hex_5a.Def_CSOffTheGrid_Basic

open MeasureTheory
open scoped ENNReal ComplexOrder

namespace CSOffTheGrid

theorem _root_.solution : ¬ (∀ (J : Finset ℤ)
    (hJ : (∃ n : ℕ, 0 < n ∧ J = stdJ n) ∨ (∃ M : ℕ, 0 < M ∧ J = symJ M))
    (T : Finset ℤ) (hT : T ⊆ J) {s : ℕ} (f : Fin s → ℝ) (hf : ∀ k, f k ∈ Set.Icc (0 : ℝ) 1)
    (hdist : ∀ k j, k ≠ j → wrapDist (f k) (f j) ≠ 0) (c : Fin s → ℂ) (hc : ∀ k, c k ≠ 0)
    (hex : ∃ p ∈ dualOptimalSet J T (signal J f c),
      (∀ k, dualPoly J p.1 (f k) = csign (c k)) ∧
      ∀ g : ℝ, (∀ k, wrapDist g (f k) ≠ 0) → ‖dualPoly J p.1 g‖ < 1), ∀ p ∈ intrinsicInterior ℝ (dualOptimalSet J T (signal J f c)),
      (dualBlock J p.1 p.2).rank + s = J.card + 1 ∧
      (∀ k, dualPoly J p.1 (f k) = csign (c k)) ∧
      ∀ g : ℝ, (∀ k, wrapDist g (f k) ≠ 0) → ‖dualPoly J p.1 g‖ < 1) := by
  classical
  intro hloc
  have optInterior (K U : Finset ℤ) (x : K → ℂ)
      (hne : (dualOptimalSet K U x).Nonempty) :
      (intrinsicInterior ℝ (dualOptimalSet K U x)).Nonempty := by
    letI : NormedAddCommGroup (Matrix K K ℂ) := Matrix.normedAddCommGroup
    letI : NormedSpace ℝ (Matrix K K ℂ) := Matrix.normedSpace
    apply hne.intrinsicInterior
    intro p hp r hr a b ha hb hab
    have block : dualBlock K (a • p.1 + b • r.1) (a • p.2 + b • r.2) =
        a • dualBlock K p.1 p.2 + b • dualBlock K r.1 r.2 := by
      ext (i | i) (j | j) <;>
        simp [dualBlock, Complex.real_smul, mul_neg, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, hab, ← Complex.ofReal_add] <;> ring
    have hpsd := hp.1.1
    have hrsd := hr.1.1
    change IsDualFeasible K U (a • p.1 + b • r.1) (a • p.2 + b • r.2) ∧ _
    constructor
    · refine ⟨block ▸ (hpsd.smul ha).add (hrsd.smul hb), ?_,
        (hp.1.2.2.1.smul (.of_nonneg ha)).add (hr.1.2.2.1.smul (.of_nonneg hb)), ?_⟩
      · intro d hd
        have he (i j : K) : (if (j : ℤ) - i = (d:ℤ) then
              (a • p.2 + b • r.2) i j else 0) =
            a • (if (j : ℤ) - i = (d:ℤ) then p.2 i j else 0) +
            b • (if (j : ℤ) - i = (d:ℤ) then r.2 i j else 0) := by
          split_ifs <;> simp
        simp_rw [he,Finset.sum_add_distrib,← Finset.smul_sum]
        rw [hp.1.2.1 d hd, hr.1.2.1 d hd, ← add_smul, hab, one_smul]
      · intro j hj
        simp [hp.1.2.2.2 j hj,hr.1.2.2.2 j hj]
    · intro z hz
      have obj : dualObjective K U x (a • p.1 + b • r.1) =
          a * dualObjective K U x p.1 + b * dualObjective K U x r.1 := by
        have he (i : K) : (if (i : ℤ) ∈ U then star (x i) * ((a • p.1 + b • r.1) i) else 0) =
            a • (if (i : ℤ) ∈ U then star (x i) * p.1 i else 0) +
            b • (if (i : ℤ) ∈ U then star (x i) * r.1 i else 0) := by
          split_ifs <;> simp [mul_add, Complex.real_smul] <;> ring
        unfold dualObjective
        simp_rw [he,Finset.sum_add_distrib,← Finset.smul_sum]
        simp [Complex.real_smul]
      change _ ≤ dualObjective K U x (a • p.1 + b • r.1)
      rw [obj, le_antisymm (hp.2 r hr.1) (hr.2 p hp.1), ← add_mul, hab, one_mul]
      exact hp.2 z hz
  let P (x : ℝ) := 1 - 27/16 * (1-x)^2 * (x+1)
  have factorMinus (x : ℝ) : 1 - P x = 27/16 * (1-x)^2 * (x+1) := by
    dsimp [P]; ring
  have factorPlus (x : ℝ) : 1 + P x = (3*x+1)^2 * (5-3*x)/16 := by
    dsimp [P]; ring
  have contact (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1)
      (h₁ : x ≠ 1) (h₂ : x ≠ -1) (h₃ : x ≠ -1/3) :
      -1 < P x ∧ P x < 1 := by
    have ha : 0 < x+1 := by have := hx.1; rcases lt_or_eq_of_le this with h|h <;> grind
    have hb : 0 < 5-3*x := by have := hx.2; linarith
    have hc : 0 < (3*x+1)^2 := sq_pos_of_ne_zero (by intro e; apply h₃; linarith)
    have hd : 0 < (1-x)^2 := sq_pos_of_ne_zero (by intro e; apply h₁; linarith)
    constructor
    · have h : 0 < 1 + P x := by rw [factorPlus]; positivity
      linarith
    · have h : 0 < 1 - P x := by rw [factorMinus]; positivity
      linarith
  let J := symJ 2
  let T : Finset ℤ := Finset.Icc (-3) 3
  let A : ℤ → ℤ := fun j => match j with
    | -3 | 3 => -27
    | -2 | 2 => 54
    | -1 | 1 => 27
    | 0 => 20
    | _ => 0
  let D : ℤ → ℤ := fun j => match j with
    | -2 => -9
    | -1 => 6
    | 0 => 5
    | 1 => 4
    | 2 => 1
    | 3 => -10
    | 4 => 3
    | _ => 0
  let js : List ℤ := [-4,-3,-2,-1,0,1,2,3,4]
  have je : J = js.toFinset := by decide +kernel
  have jn : js.Nodup := by decide +kernel
  have autocorr : ∀ d : Fin 9,
      (∑ a : J, ∑ b : J, if (b : ℤ) - (a : ℤ) = (d.val : ℤ) then
        A a * A b + 27 * D a * D b else 0) = (if d.val = 0 then 16384 else 0) := by
    intro d
    let entry (a b : ℤ) := if b - a = (d.val : ℤ) then
      A a * A b + 27 * D a * D b else 0
    change (∑ a : J, ∑ b : J, entry a b) = _
    have inner (a : ℤ) : (∑ b : J, entry a b) = ∑ b ∈ J, entry a b :=
      Finset.sum_coe_sort J (entry a)
    simp_rw [inner]
    rw [Finset.sum_coe_sort J (fun a : ℤ => ∑ b ∈ J, entry a b)]
    rw [je]
    simp_rw [List.sum_toFinset _ jn]
    dsimp only [entry]
    clear inner entry
    revert d
    decide +kernel
  let q : J → ℂ := fun i => (A i : ℂ) / 128
  let v : J → ℂ := fun i => (D i : ℂ) / 128
  let H : Matrix J J ℂ := fun i j => q i * star (q j) + 27 * (v i * star (v j))
  let u : J ⊕ Unit → ℂ := Sum.elim q (fun _ => -1)
  let w : J ⊕ Unit → ℂ := Sum.elim v (fun _ => 0)
  have blockPSD : (dualBlock J q H).PosSemidef := by
    have e : dualBlock J q H = Matrix.vecMulVec u (star u) +
        (27 : ℂ) • Matrix.vecMulVec w (star w) := by
      ext (i | i) (j | j) <;> simp [dualBlock, H, u, w, Matrix.vecMulVec_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] <;> rfl
    rw [e]
    exact (Matrix.posSemidef_vecMulVec_self_star u).add
      ((Matrix.posSemidef_vecMulVec_self_star w).smul (by norm_num : (0 : ℂ) ≤ 27))
  have Hformula (i j : J) : H i j =
      ((A i * A j + 27 * D i * D j : ℤ) : ℂ) / 16384 := by
    simp [H,q,v,Complex.star_def]
    ring
  have feasible : IsDualFeasible J T q H := by
    refine ⟨blockPSD, ?_, ?_, ?_⟩
    · intro d hd
      have cardJ : J.card = 9 := by decide
      have hh := autocorr ⟨d, by omega⟩
      have lifted := congrArg (fun x : ℤ => (x : ℂ) / 16384) hh
      push_cast at lifted
      simpa [Hformula, Finset.sum_div, ite_div, apply_ite] using lifted
    · exact blockPSD.isHermitian.submatrix Sum.inl
    · have supp : ∀ i : J, (i : ℤ) ∉ T → A i = 0 := by decide
      intro i hi
      simp [q, supp i hi]
  let α := Real.arccos (-1/3) / (2 * Real.pi)
  have ha0 : 0 < α := div_pos (Real.arccos_pos.mpr (by norm_num)) (by positivity)
  have ha2 : α < 1/2 := by
    apply (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
    linarith [Real.arccos_lt_pi.mpr (by norm_num : (-1 : ℝ) < -1/3)]
  let f : Fin 4 → ℝ := ![0, 1/2, α, 1-α]
  let c : Fin 4 → ℂ := ![1,1,-1,-1]
  have hf : ∀ k, f k ∈ Set.Ico (0 : ℝ) 1 := by
    intro k
    fin_cases k <;> constructor <;> norm_num [f] <;> linarith
  have hinj : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp [f] at e <;> first | rfl | linarith
  have hdist : ∀ k j, k ≠ j → wrapDist (f k) (f j) ≠ 0 := by
    intro k j hne hz
    have he := sub_eq_zero.mp (abs_eq_zero.mp hz)
    have lo : (-1 : ℝ) < f k - f j := by linarith [(hf k).1,(hf j).2]
    have hi : f k - f j < (1 : ℝ) := by linarith [(hf k).2,(hf j).1]
    rw [he] at lo hi
    have lo' : (-1 : ℤ) < round (f k - f j) := by exact_mod_cast lo
    have hi' : round (f k - f j) < (1 : ℤ) := by exact_mod_cast hi
    have hz' : round (f k - f j) = 0 := by omega
    apply hne
    apply hinj
    apply sub_eq_zero.mp
    simpa [hz'] using he
  have Qformula (g : ℝ) : dualPoly J q g = (P (Real.cos (2*Real.pi*g)) : ℂ) := by
    let θ : ℂ := ↑(2*Real.pi*g)
    let E (j : ℤ) := Complex.exp (-(θ * j * Complex.I))
    unfold dualPoly
    have cast (j : J) : ((2*Real.pi*g*(j:ℤ) : ℝ) : ℂ) = θ * (j:ℤ) := by simp [θ]
    simp_rw [cast]
    change (∑ j : J, (A j : ℂ) / 128 * E j) = _
    rw [Finset.sum_coe_sort J (fun j : ℤ => (A j : ℂ) / 128 * E j)]
    rw [je,List.sum_toFinset _ jn]
    have pair (j : ℤ) : E (-j) + E j = 2 * Complex.cos (θ * j) := by
      rw [Complex.two_cos]
      simp only [E,Int.cast_neg,mul_neg,neg_mul,neg_neg]
    have h1 := pair 1
    have h2 := pair 2
    have h3 := pair 3
    norm_num only [Int.cast_one,Int.cast_ofNat,mul_one] at h1 h2 h3
    rw [mul_comm θ (2:ℂ),Complex.cos_two_mul] at h2
    rw [mul_comm θ (3:ℂ),Complex.cos_three_mul] at h3
    have eo : E 0 = 1 := by simp [E]
    simp only [js,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    change ((0:ℤ):ℂ)/128 * E (-4) + (((-27:ℤ):ℂ)/128 * E (-3) + (((54:ℤ):ℂ)/128 * E (-2) +
      (((27:ℤ):ℂ)/128 * E (-1) + (((20:ℤ):ℂ)/128 * E 0 + (((27:ℤ):ℂ)/128 * E 1 + (((54:ℤ):ℂ)/128 * E 2 +
      (((-27:ℤ):ℂ)/128 * E 3 + (((0:ℤ):ℂ)/128 * E 4 + 0)))))))) = _
    norm_num only [Int.cast_neg,Int.cast_ofNat,Int.cast_zero] 
    rw [eo]
    simp only [P,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_div,
      Complex.ofReal_ofNat,Complex.ofReal_pow,Complex.ofReal_add,Complex.ofReal_cos]
    rw [show (2:ℂ) * (Real.pi:ℂ) * (g:ℂ) = θ by simp [θ]]
    linear_combination (27*h1 + 54*h2 - 27*h3)/128
  have ca : Real.cos (2*Real.pi*α) = -1/3 := by
    dsimp [α]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (by positivity), Real.cos_arccos (by norm_num) (by norm_num)]
  have periodicContact (g b : ℝ)
      (e : Real.cos (2*Real.pi*b) = Real.cos (2*Real.pi*g)) :
      (∃ k : ℤ, g = k+b) ∨ (∃ k : ℤ, g = k-b) := by
    obtain ⟨k,h|h⟩ := Real.cos_eq_cos_iff.mp e
    · left
      exact ⟨k, mul_left_cancel₀ (by positivity : 2*Real.pi ≠ 0) (by rw [h]; ring)⟩
    · right
      exact ⟨k, mul_left_cancel₀ (by positivity : 2*Real.pi ≠ 0) (by rw [h]; ring)⟩
  have wrapZero (g b : ℝ) (k : ℤ) (e : g-b = k) : wrapDist g b = 0 := by
    simp [wrapDist,e]
  have strictQ (g : ℝ) (hg : ∀ k, wrapDist g (f k) ≠ 0) : ‖dualPoly J q g‖ < 1 := by
    let x := Real.cos (2*Real.pi*g)
    have h₁ : x ≠ 1 := by
      intro e
      rcases periodicContact g 0 (by simpa [x] using e.symm) with ⟨k,h⟩|⟨k,h⟩
      all_goals exact hg 0 (wrapZero _ _ k (by change g-0 = _; linarith))
    have h₂ : x ≠ -1 := by
      intro e
      have e' : Real.cos (2*Real.pi*(1/2)) = x := by
        rw [show 2*Real.pi*(1/2) = Real.pi by ring, Real.cos_pi,e]
      rcases periodicContact g (1/2) e' with ⟨k,h⟩|⟨k,h⟩
      · exact hg 1 (wrapZero _ _ k (by change g-1/2 = _; linarith))
      · exact hg 1 (wrapZero _ _ (k-1) (by change g-1/2 = _; push_cast; linarith))
    have h₃ : x ≠ -1/3 := by
      intro e
      rcases periodicContact g α (ca.trans e.symm) with ⟨k,h⟩|⟨k,h⟩
      · exact hg 2 (wrapZero _ _ k (by change g-α = _; linarith))
      · exact hg 3 (wrapZero _ _ (k-1) (by change g-(1-α) = _; push_cast; linarith))
    rw [Qformula,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    exact contact x ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ h₁ h₂ h₃
  have interp : ∀ k, dualPoly J q (f k) = csign (c k) := by
    have cb : Real.cos (2*Real.pi*(1-α)) = -1/3 := by
      rw [show 2*Real.pi*(1-α) = -(2*Real.pi*α)+2*Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_neg, ca]
    intro k
    rw [Qformula]
    fin_cases k <;> norm_num [f,c,csign,P, ca, cb, show 2*Real.pi*(1/2) = Real.pi by ring]
  have groupLags (K : Matrix J J ℂ) (F : ℤ → ℂ) :
      (∑ i : J, ∑ j : J, K i j * F ((j:ℤ) - i)) =
        ∑ d ∈ Finset.Icc (-8:ℤ) 8,
          (∑ i : J, ∑ j : J, if (j:ℤ) - i = d then K i j else 0) * F d := by
    simp_rw [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have hi : (-4:ℤ) ≤ i.val ∧ i.val ≤ 4 := Finset.mem_Icc.mp i.property
    have hj : (-4:ℤ) ≤ j.val ∧ j.val ≤ 4 := Finset.mem_Icc.mp j.property
    have hm : (j:ℤ) - i ∈ Finset.Icc (-8:ℤ) 8 := Finset.mem_Icc.mpr (by omega)
    simp [ite_mul,hm]
  have toeplitzPair (r : J → ℂ) (K : Matrix J J ℂ) (hk : IsDualFeasible J T r K)
      (F : ℤ → ℂ) : (∑ i : J, ∑ j : J, K i j * F ((j:ℤ)-i)) = F 0 := by
    let lag (d : ℤ) := ∑ i : J, ∑ j : J, if (j:ℤ)-i = d then K i j else 0
    have negLag (d : ℤ) : lag (-d) = star (lag d) := by
      unfold lag
      rw [Finset.sum_comm]
      simp only [star_sum]
      congr 1
      funext i
      apply Finset.sum_congr rfl
      intro j _
      by_cases e : (j : ℤ) - i = d
      · have he : (i : ℤ) - j = -d := by omega
        simp only [he,e,if_true,hk.2.2.1.apply]
      · have he : (i : ℤ) - j ≠ -d := by omega
        simp only [he,e,if_false,star_zero]
    have allLag (d : ℤ) (hd : d ∈ Finset.Icc (-8:ℤ) 8) :
        lag d = if d=0 then 1 else 0 := by
      have bounds := Finset.mem_Icc.mp hd
      have cardJ : J.card = 9 := by decide
      cases d with
      | ofNat n =>
        change (-8:ℤ) ≤ (n:ℤ) ∧ (n:ℤ) ≤ 8 at bounds
        simpa [lag] using hk.2.1 n (by omega)
      | negSucc n =>
        rw [show Int.negSucc n = -((n+1 : ℕ) : ℤ) by omega, negLag]
        have h : lag ((n+1 : ℕ) : ℤ) = 0 := (hk.2.1 (n+1) (by omega)).trans (by simp)
        rw [h,star_zero,if_neg (by omega)]
    rw [groupLags]
    change (∑ d ∈ Finset.Icc (-8:ℤ) 8, lag d * F d) = _
    apply Eq.trans (Finset.sum_congr rfl (fun d hd => congrArg (· * F d) (allLag d hd)))
    simp [ite_mul]
  have unitMoment (r : J → ℂ) (K : Matrix J J ℂ) (hk : IsDualFeasible J T r K) (g : ℝ) :
      dotProduct (star (atom J g 0)) (K.mulVec (atom J g 0)) = 1 := by
    let F (d : ℤ) := Complex.exp (Complex.I * ((2*Real.pi*g*d : ℝ) : ℂ))
    have diff (i j : J) : star (atom J g 0 i) * atom J g 0 j = F ((j:ℤ)-i) := by
      simp only [atom, add_zero, Complex.star_def, ← Complex.exp_conj, map_mul,
        Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add, F]
      congr 1
      push_cast
      ring
    have entry (i j : J) : star (atom J g 0 i) * (K i j * atom J g 0 j) =
        K i j * F ((j:ℤ)-i) := by rw [← diff]; ring
    simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Finset.mul_sum, entry]
    simpa [F] using toeplitzPair r K hk F
  have dualPoly_inner_atom (J : Finset ℤ) (q : J → ℂ) (f φ : ℝ) :
      (∑ j : J, star (atom J f φ j) * q j) =
        Complex.exp (-(Complex.I * (φ : ℂ))) * dualPoly J q f := by
    simp only [atom, dualPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    have h1 :
        -(Complex.I * ((2 * Real.pi * f * (j : ℝ) + φ : ℝ) : ℂ)) =
          -(Complex.I * (φ : ℂ)) +
            -(((2 * Real.pi * f * (j : ℝ) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h1, Complex.exp_add]
    ring
  have evalForm (r : J → ℂ) (K : Matrix J J ℂ) (hk : IsDualFeasible J T r K)
      (g : ℝ) (w : ℂ) :
      let z : J ⊕ Unit → ℂ := Sum.elim (atom J g 0) (fun _ => w)
      dotProduct (star z) ((dualBlock J r K).mulVec z) =
        1 - dualPoly J r g * w - star (dualPoly J r g * w) + star w*w := by
    let a := atom J g 0
    have eval : dotProduct (star a) r = dualPoly J r g := by
      simpa only [a,dotProduct,Pi.star_apply,Complex.ofReal_zero,mul_zero,neg_zero,Complex.exp_zero,one_mul] using dualPoly_inner_atom J r g 0
    have dual : (∑ j, -(star (r j)) * a j) = -star (dualPoly J r g) := by
      rw [← eval]
      simp [dotProduct,star_sum,star_mul',mul_comm]
    dsimp only
    simp only [dualBlock, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Pi.star_apply, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_unique, one_mul, mul_add, Finset.sum_add_distrib]
    change dotProduct (star a) (K.mulVec a) + star w * (∑ j, -(star (r j)) * a j) +
      ((∑ j, star (a j) * (-r j * w)) + star w*w) = _
    rw [unitMoment r K hk g,dual]
    have cross : (∑ j, star (a j) * (-r j * w)) = -(dotProduct (star a) r * w) := by
      simp only [dotProduct,Pi.star_apply,neg_mul,mul_neg,← mul_assoc,Finset.sum_neg_distrib,Finset.sum_mul]
    rw [cross]
    rw [eval,star_mul']
    ring
  have objective (r : J → ℂ) (K : Matrix J J ℂ) (hk : IsDualFeasible J T r K) :
      dualObjective J T (signal J f c) r = ∑ k, (star (c k) * dualPoly J r (f k)).re := by
    let pair (x : J → ℂ) := ∑ j, star (x j) * r j
    have obj (x : J → ℂ) : dualObjective J T x r = (pair x).re := by
      unfold dualObjective pair
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      split_ifs with h
      · rfl
      · simp [hk.2.2.2 j h]
    have pairSum {n : ℕ} (z : Fin n → ℂ) (g θ : Fin n → ℝ) :
        pair (∑ i, z i • atom J (g i) (θ i)) =
          ∑ i, star (z i) * (Complex.exp (-(Complex.I * (θ i : ℂ))) * dualPoly J r (g i)) := by
      simp only [pair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul',
        Finset.sum_mul, mul_assoc, ← dualPoly_inner_atom, Finset.mul_sum]
      exact Finset.sum_comm
    rw [obj,signal,pairSum]
    simp [Complex.re_sum]
  let z (k : Fin 4) : J ⊕ Unit → ℂ := Sum.elim (atom J (f k) 0) (fun _ => c k)
  have signs (k : Fin 4) : c k = 1 ∨ c k = -1 := by fin_cases k <;> simp [c]
  have scoreSign (k : Fin 4) : (star (c k) * csign (c k)).re = 1 := by
    rcases signs k with h|h <;> rw [h] <;> norm_num [csign]
  have valForm (r : J → ℂ) (K : Matrix J J ℂ) (hk : IsDualFeasible J T r K) (k : Fin 4) :
      dotProduct (star (z k)) ((dualBlock J r K).mulVec (z k)) =
        ((2 - 2*(star (c k) * dualPoly J r (f k)).re : ℝ) : ℂ) := by
    rw [show dotProduct (star (z k)) _ = _ from evalForm r K hk (f k) (c k)]
    rcases signs k with h|h <;> rw [h] <;> apply Complex.ext <;> simp [Complex.sub_re,Complex.sub_im] <;> ring
  let score (r : J → ℂ) (k : Fin 4) := (star (c k) * dualPoly J r (f k)).re
  have scoreLe (r : J → ℂ) (K : Matrix J J ℂ) (hk : IsDualFeasible J T r K) (k : Fin 4) :
      score r k ≤ 1 := by
    have h := hk.1.dotProduct_mulVec_nonneg (z k)
    rw [valForm r K hk] at h
    have hh := (Complex.nonneg_iff.mp h).1
    change 0 ≤ 2 - 2 * score r k at hh
    linarith
  have objFour : dualObjective J T (signal J f c) q = 4 := by
    rw [objective q H feasible]
    simp_rw [interp]
    simp_rw [scoreSign]
    norm_num
  have optimal : (q,H) ∈ dualOptimalSet J T (signal J f c) := by
    refine ⟨feasible, ?_⟩
    intro p hp
    change dualObjective J T (signal J f c) p.1 ≤ dualObjective J T (signal J f c) q
    rw [objFour,objective p.1 p.2 hp]
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun k _ => scoreLe p.1 p.2 hp k)
    simpa [score] using hh
  obtain ⟨p,hp⟩ := optInterior J T _ ⟨(q,H),optimal⟩
  have hopt := intrinsicInterior_subset hp
  have loc := hloc J (Or.inr ⟨2,by decide,rfl⟩) T (by decide) f
    (fun k => ⟨(hf k).1,(hf k).2.le⟩) hdist c (by intro k; rcases signs k with h|h <;> rw [h] <;> norm_num)
    ⟨(q,H),optimal,interp,strictQ⟩ p hp
  have rankClaim := loc.1
  have kernelContact (k : Fin 4) : (dualBlock J p.1 p.2).mulVec (z k) = 0 := by
    apply (hopt.1.1.dotProduct_mulVec_zero_iff _).mp
    rw [valForm _ _ hopt.1,loc.2.1,scoreSign]
    norm_num
  have bound := rankBound p hopt (toeplitzPair _ _ hopt.1) kernelContact ca
  change (dualBlock J p.1 p.2).rank ≤ 5 at bound
  change (dualBlock J p.1 p.2).rank + 4 = J.card + 1 at rankClaim
  rw [show J.card = 9 from by decide] at rankClaim
  exact (show ∀ n : ℕ, n ≤ 5 → n+4=9+1 → False by omega) _ bound rankClaim
where
  rankBound :
      let J := symJ 2
      let T : Finset ℤ := Finset.Icc (-3) 3
      let α := Real.arccos (-1/3) / (2 * Real.pi)
      let f : Fin 4 → ℝ := ![0,1/2,α,1-α]
      let c : Fin 4 → ℂ := ![1,1,-1,-1]
      let z (k : Fin 4) : J ⊕ Unit → ℂ := Sum.elim (atom J (f k) 0) (fun _ => c k)
      ∀ p ∈ dualOptimalSet J T (signal J f c),
        (∀ F : ℤ → ℂ, (∑ i : J, ∑ j : J, p.2 i j * F ((j:ℤ)-i)) = F 0) →
        (∀ k, (dualBlock J p.1 p.2).mulVec (z k) = 0) →
        Real.cos (2*Real.pi*α) = -1/3 → (dualBlock J p.1 p.2).rank ≤ 5 := by
    classical
    intro J T α f c z p hopt toeplitzPair kernelContact ca
    let exposing : Matrix (Fin 10) (Fin 10) ℤ :=
      fun i j =>
      match i.val with
      | 0 => match j.val with | 0 => 381024 | 1 => -471352 | 2 => -307152 | 3 => -76072 | 4 => -221184 | 5 => -726232 | 6 => 258000 | 7 => -285768 | 8 => -381024 | _ => 338688
      | 1 => match j.val with | 0 => -471352 | 1 => 214326 | 2 => -614236 | 3 => -426222 | 4 => -171328 | 5 => -292626 | 6 => -773860 | 7 => 234186 | 8 => -285768 | _ => 0
      | 2 => match j.val with | 0 => -307152 | 1 => -614236 | 2 => 95256 | 3 => -709492 | 4 => -497664 | 5 => -218956 | 6 => -316440 | 7 => -773860 | 8 => 258000 | _ => 0
      | 3 => match j.val with | 0 => -76072 | 1 => -426222 | 2 => -709492 | 3 => 23814 | 4 => -757120 | 5 => -521478 | 6 => -218956 | 7 => -292626 | 8 => -726232 | _ => 0
      | 4 => match j.val with | 0 => -221184 | 1 => -171328 | 2 => -497664 | 3 => -757120 | 4 => 0 | 5 => -757120 | 6 => -497664 | 7 => -171328 | 8 => -221184 | _ => 0
      | 5 => match j.val with | 0 => -726232 | 1 => -292626 | 2 => -218956 | 3 => -521478 | 4 => -757120 | 5 => 23814 | 6 => -709492 | 7 => -426222 | 8 => -76072 | _ => 0
      | 6 => match j.val with | 0 => 258000 | 1 => -773860 | 2 => -316440 | 3 => -218956 | 4 => -497664 | 5 => -709492 | 6 => 95256 | 7 => -614236 | 8 => -307152 | _ => 0
      | 7 => match j.val with | 0 => -285768 | 1 => 234186 | 2 => -773860 | 3 => -292626 | 4 => -171328 | 5 => -426222 | 6 => -614236 | 7 => 214326 | 8 => -471352 | _ => 0
      | 8 => match j.val with | 0 => -381024 | 1 => -285768 | 2 => 258000 | 3 => -726232 | 4 => -221184 | 5 => -76072 | 6 => -307152 | 7 => -471352 | 8 => 381024 | _ => 338688
      | _ => match j.val with | 0 => 338688 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 338688 | _ => 0
    let contactColumns : Matrix (Fin 10) (Fin 5) ℤ :=
      fun i j =>
      match i.val with
      | 0 => match j.val with | 0 => 1 | 1 => 1 | 2 => 17 | 3 => -28 | _ => -4
      | 1 => match j.val with | 0 => 1 | 1 => -1 | 2 => 69 | 3 => 15 | _ => -3
      | 2 => match j.val with | 0 => 1 | 1 => 1 | 2 => -63 | 3 => 18 | _ => -2
      | 3 => match j.val with | 0 => 1 | 1 => -1 | 2 => -27 | 3 => -27 | _ => -1
      | 4 => match j.val with | 0 => 1 | 1 => 1 | 2 => 81 | 3 => 0 | _ => 0
      | 5 => match j.val with | 0 => 1 | 1 => -1 | 2 => -27 | 3 => 27 | _ => 1
      | 6 => match j.val with | 0 => 1 | 1 => 1 | 2 => -63 | 3 => -18 | _ => 2
      | 7 => match j.val with | 0 => 1 | 1 => -1 | 2 => 69 | 3 => -15 | _ => 3
      | 8 => match j.val with | 0 => 1 | 1 => 1 | 2 => 17 | 3 => 28 | _ => 4
      | _ => match j.val with | 0 => 1 | 1 => 1 | 2 => -81 | 3 => 0 | _ => 0
    let leftRows : Matrix (Fin 5) (Fin 10) ℤ :=
      fun i j =>
      match i.val with
      | 0 => match j.val with | 0 => -729 | 1 => 0 | 2 => 810 | 3 => 1296 | 4 => 1215 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
      | 1 => match j.val with | 0 => 486 | 1 => -648 | 2 => 324 | 3 => -648 | 4 => 486 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
      | 2 => match j.val with | 0 => 3 | 1 => 8 | 2 => -14 | 3 => -8 | 4 => 11 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
      | 3 => match j.val with | 0 => -30 | 1 => 28 | 2 => 32 | 3 => -28 | 4 => -2 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
      | _ => match j.val with | 0 => -486 | 1 => -324 | 2 => 0 | 3 => 324 | 4 => 486 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
    have expandSum {n : ℕ} (g : Fin n → ℤ) :
        ∑ k, g k = (List.ofFn g).sum := (Fin.sum_ofFn g).symm
    have leftProduct : leftRows * contactColumns = (2592 : ℤ) • 1 := by
      apply Matrix.ext
      intro i j
      simp only [Matrix.mul_apply,expandSum]
      revert i j
      decide +kernel
    let coefficients : Matrix (Fin 5) (Fin 10) ℤ :=
      fun i j =>
      match i.val with
      | 0 => match j.val with | 0 => -558312 | 1 => -879801 | 2 => -1058406 | 3 => -1094127 | 4 => -1939524 | 5 => -1054437 | 6 => -1084866 | 7 => -901851 | 8 => -517152 | _ => 1439430
      | 1 => match j.val with | 0 => 575808 | 1 => -361482 | 2 => 718692 | 3 => -218598 | 4 => 480552 | 5 => -202722 | 6 => 708108 | 7 => -370302 | 8 => 592272 | _ => 19542
      | 2 => match j.val with | 0 => 4136 | 1 => 13683 | 2 => -4830 | 3 => 2277 | 4 => 18012 | 5 => -10953 | 6 => 3990 | 7 => 21033 | 8 => -9584 | _ => 18012
      | 3 => match j.val with | 0 => -37688 | 1 => 14478 | 2 => 17844 | 3 => -37350 | 4 => 18816 | 5 => 23238 | 6 => -50772 | 7 => 18450 | 8 => 43960 | _ => -20874
      | _ => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | _ => 0
    let rowEq (i : Fin 10) := ∀ j : Fin 10, 6 * exposing i j =
      (contactColumns * coefficients) i j + (contactColumns * coefficients) j i
    have exposeDirect : (6 : ℤ) • exposing = contactColumns * coefficients + (contactColumns * coefficients).transpose := by
      apply Matrix.ext
      intro i
      change rowEq i
      unfold rowEq
      simp only [Matrix.mul_apply,expandSum]
      revert i
      decide +kernel
    let V : Matrix (Fin 10) (Fin 5) ℂ := contactColumns.map (Int.cast : ℤ → ℂ)
    have rankLoss (B : Matrix (Fin 10) (Fin 10) ℂ) (hz : B * V = 0) : B.rank ≤ 5 := by
      let L : Matrix (Fin 5) (Fin 10) ℂ := leftRows.map (Int.cast : ℤ → ℂ)
      have inv : ((2592 : ℂ)⁻¹ • L) * V = 1 := by
        rw [Matrix.smul_mul]
        have e : L * V = (2592 : ℂ) • 1 := by
          ext i j
          have h := congrFun (congrFun leftProduct i) j
          by_cases hij : i = j
          · subst j
            simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, zsmul_eq_mul, mul_one] at h
            simpa [L,V,Matrix.mul_apply] using congrArg (Int.cast : ℤ → ℂ) h
          · simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero] at h
            simpa [L,V,Matrix.mul_apply,Matrix.one_apply_ne hij] using congrArg (Int.cast : ℤ → ℂ) h
        rw [e,smul_smul,inv_mul_cancel₀ (by norm_num),one_smul]
      have hr := Matrix.rank_mul_le_right ((2592 : ℂ)⁻¹ • L) V
      rw [inv,Matrix.rank_one] at hr
      have bound := Matrix.rank_add_rank_le_card_of_mul_eq_zero hz
      simp only [Fintype.card_fin] at hr bound
      omega
    let idx : Fin 10 → J ⊕ Unit := ![Sum.inl ⟨-4, by decide⟩, Sum.inl ⟨-3, by decide⟩, Sum.inl ⟨-2, by decide⟩, Sum.inl ⟨-1, by decide⟩, Sum.inl ⟨0, by decide⟩, Sum.inl ⟨1, by decide⟩, Sum.inl ⟨2, by decide⟩, Sum.inl ⟨3, by decide⟩, Sum.inl ⟨4, by decide⟩, Sum.inr ()]
    let rev : J ⊕ Unit → Fin 10 := Sum.elim
      (fun j => ⟨(j.val+4).toNat, by
        have h : (-4:ℤ) ≤ j.val ∧ j.val ≤ 4 := Finset.mem_Icc.mp j.property
        omega⟩) (fun _ => 9)
    have ei : Function.LeftInverse rev idx := by
      intro i
      fin_cases i <;> rfl
    have er : Function.RightInverse rev idx := by
      intro j
      rcases j with j | ⟨⟩
      · obtain ⟨i,hi⟩ := j
        have h : (-4:ℤ) ≤ i ∧ i ≤ 4 := Finset.mem_Icc.mp hi
        obtain ⟨hl,hu⟩ := h
        interval_cases i <;> rfl
      · rfl
    let e : Fin 10 ≃ J ⊕ Unit := ⟨idx,rev,ei,er⟩
    let B := (dualBlock J p.1 p.2).submatrix e e
    suffices hz : B * V = 0 by
      have bound := rankLoss B hz
      change ((dualBlock J p.1 p.2).submatrix e e).rank ≤ 5 at bound
      rw [Matrix.rank_submatrix] at bound
      exact bound
    have fourKernel (k : Fin 4) : B.mulVec (z k ∘ e) = 0 := by
      dsimp only [B]
      rw [Matrix.submatrix_mulVec_equiv]
      simpa [Function.comp_assoc,kernelContact] using
        congrArg (fun v => v ∘ e) (kernelContact k)
    suffices hcols : ∀ k : Fin 5, B.mulVec (V.col k) = 0 by
      ext i j
      exact congrFun (hcols j) i
    let X := exposing.map (Int.cast : ℤ → ℂ)
    let Dm := coefficients.map (Int.cast : ℤ → ℂ)
    have traceBridge (B : Matrix (Fin 10) (Fin 10) ℂ) (symB : B.IsHermitian)
        (firstFour : ∀ k : Fin 5, k ≠ 4 → B.mulVec (V.col k) = 0) :
        (B * X).trace = 0 := by
      have hBD : B * (V * Dm) = 0 := by
        rw [← Matrix.mul_assoc]
        ext i j
        rw [Matrix.mul_apply, Matrix.zero_apply]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hk : k = 4
        · subst k
          change _ * ((coefficients 4 j : ℤ) : ℂ) = 0
          have h : ∀ j, coefficients 4 j = 0 := by decide +kernel
          rw [h]; simp
        · exact mul_eq_zero_of_left (congrFun (firstFour k hk) i) _
      have eX : (6 : ℂ) • X = V*Dm + (V*Dm).conjTranspose := by
        have hm : (contactColumns * coefficients).map (Int.castRingHom ℂ) = V * Dm :=
          Matrix.map_mul
        have entry (i j : Fin 10) : (V*Dm) i j = ((contactColumns*coefficients) i j : ℤ) :=
          (congrFun (congrFun hm i) j).symm
        ext i j
        change (6:ℂ) * (exposing i j : ℂ) = (V*Dm) i j + star ((V*Dm) j i)
        rw [entry,entry,star_intCast]
        have h := congrFun (congrFun exposeDirect i) j
        change (6:ℤ) • exposing i j = (contactColumns*coefficients) i j + (contactColumns*coefficients) j i at h
        rw [zsmul_eq_mul] at h
        exact_mod_cast h
      have eH := congrArg Matrix.conjTranspose hBD
      rw [Matrix.conjTranspose_mul,symB.eq,Matrix.conjTranspose_zero] at eH
      have h := congrArg (fun A => (B*A).trace) eX
      simp only [Matrix.mul_smul,Matrix.trace_smul,Matrix.mul_add,Matrix.trace_add,hBD,Matrix.trace_zero,zero_add] at h
      rw [Matrix.trace_mul_comm B (V*Dm).conjTranspose, eH,Matrix.trace_zero] at h
      exact (smul_eq_zero.mp h).resolve_left (by norm_num)
    have fifthKernel (p : (J → ℂ) × Matrix J J ℂ) (hopt : p ∈ dualOptimalSet J T (signal J f c))
        (toeplitzPair : ∀ F : ℤ → ℂ, (∑ i : J, ∑ j : J, p.2 i j * F ((j:ℤ)-i)) = F 0)
        (traceX : (((dualBlock J p.1 p.2).submatrix e e)*X).trace = 0) :
        ((dualBlock J p.1 p.2).submatrix e e).mulVec (V.col 4) = 0 := by
      let B := (dualBlock J p.1 p.2).submatrix e e
      change (B*X).trace = 0 at traceX
      let weight (d : ℤ) : ℤ := match d.natAbs with
        | 1 => 757120 | 2 => 497664 | 3 => 171328 | 4 => 221184
        | 5 => 630976 | 6 => -448512 | _ => 0
      let edge (j : J) : ℤ := if j.val ∈ T then 0 else -338688
      let W : Matrix (J ⊕ Unit) (J ⊕ Unit) ℤ := Matrix.fromBlocks
        (fun i j : J => weight (i.val-j.val)) (fun i _ => edge i)
        (fun _ j => edge j) (fun _ _ => 0)
      have identify : ∀ i j : Fin 10, exposing i j + W (idx i) (idx j) =
          23814 * contactColumns i 4 * contactColumns j 4 := by
        intro i
        fin_cases i <;> decide +kernel
      let Wc := (W.map (Int.cast : ℤ → ℂ)).submatrix e e
      have traceW : (B*Wc).trace = 0 := by
        let U := dualBlock J p.1 p.2
        let term (i j : J ⊕ Unit) := U i j * (W j i : ℂ)
        have reindex : (B*Wc).trace = ∑ i, ∑ j, term i j := by
          change (∑ i, ∑ j, term (e i) (e j)) = _
          simp_rw [e.sum_comp (term _)]
          exact e.sum_comp (fun i => ∑ j, term i j)
        rw [reindex]
        have edgeZero (i : J) : p.1 i * (edge i : ℂ) = 0 := by
          by_cases hi : i.val ∈ T
          · simp [edge,hi]
          · rw [hopt.1.2.2.2 i hi,zero_mul]
        have edgeStar (i : J) : star (p.1 i) * (edge i : ℂ) = 0 := by
          by_cases hi : i.val ∈ T
          · simp [edge,hi]
          · simp [hopt.1.2.2.2 i hi]
        have tt (i j : J) : term (.inl i) (.inl j) =
            p.2 i j * (weight (j.val-i.val) : ℂ) := rfl
        have tb (i : J) : term (.inl i) (.inr ()) = 0 := by
          change -(p.1 i) * (edge i : ℂ) = 0
          rw [neg_mul,edgeZero,neg_zero]
        have bt (i : J) : term (.inr ()) (.inl i) = 0 := by
          change -(star (p.1 i)) * (edge i : ℂ) = 0
          rw [neg_mul,edgeStar,neg_zero]
        have bb : term (.inr ()) (.inr ()) = 0 := by
          change (1:ℂ) * ((0:ℤ):ℂ) = 0
          simp
        simp only [Fintype.sum_sum_type,Fintype.sum_unique,(show (default : Unit) = () from rfl),tt,tb,bt,bb,
          Finset.sum_const_zero,add_zero]
        simpa only [show weight 0 = 0 from rfl, Int.cast_zero] using toeplitzPair (fun d => (weight d : ℂ))
      let t := V.col 4
      have sumCert : X + Wc = (23814 : ℂ) • Matrix.vecMulVec t t := by
        ext i j
        simpa [X,Wc,t,V,e,mul_assoc,Matrix.vecMulVec_apply,Matrix.col] using congrArg (Int.cast : ℤ → ℂ) (identify i j)
      have zeroT : B.mulVec t = 0 := by
        have h := congrArg (fun M => (B*M).trace) sumCert
        simp only [Matrix.mul_add,Matrix.trace_add,traceX,traceW,add_zero,Matrix.mul_smul,Matrix.trace_smul,
          Matrix.mul_vecMulVec, Matrix.trace_vecMulVec] at h
        have he := (smul_eq_zero.mp h.symm).resolve_left (by norm_num)
        apply (hopt.1.1.submatrix e).dotProduct_mulVec_zero_iff _ |>.mp
        have ht : star t = t := by ext i; simp [t,V,Matrix.col,Complex.star_def]
        rw [ht,dotProduct_comm]
        exact he
      exact zeroT
    have hfour := contactSpan B fourKernel ca
    intro k
    by_cases hk : k = 4
    · subst k
      exact fifthKernel p hopt toeplitzPair
        (traceBridge B (hopt.1.1.submatrix e).isHermitian hfour)
    · exact hfour k hk
  contactSpan :
      let J := symJ 2
      let α := Real.arccos (-1/3) / (2 * Real.pi)
      let f : Fin 4 → ℝ := ![0,1/2,α,1-α]
      let c : Fin 4 → ℂ := ![1,1,-1,-1]
      let z (k : Fin 4) : J ⊕ Unit → ℂ := Sum.elim (atom J (f k) 0) (fun _ => c k)
      let contactColumns : Matrix (Fin 10) (Fin 5) ℤ :=
        fun i j =>
        match i.val with
        | 0 => match j.val with | 0 => 1 | 1 => 1 | 2 => 17 | 3 => -28 | _ => -4
        | 1 => match j.val with | 0 => 1 | 1 => -1 | 2 => 69 | 3 => 15 | _ => -3
        | 2 => match j.val with | 0 => 1 | 1 => 1 | 2 => -63 | 3 => 18 | _ => -2
        | 3 => match j.val with | 0 => 1 | 1 => -1 | 2 => -27 | 3 => -27 | _ => -1
        | 4 => match j.val with | 0 => 1 | 1 => 1 | 2 => 81 | 3 => 0 | _ => 0
        | 5 => match j.val with | 0 => 1 | 1 => -1 | 2 => -27 | 3 => 27 | _ => 1
        | 6 => match j.val with | 0 => 1 | 1 => 1 | 2 => -63 | 3 => -18 | _ => 2
        | 7 => match j.val with | 0 => 1 | 1 => -1 | 2 => 69 | 3 => -15 | _ => 3
        | 8 => match j.val with | 0 => 1 | 1 => 1 | 2 => 17 | 3 => 28 | _ => 4
        | _ => match j.val with | 0 => 1 | 1 => 1 | 2 => -81 | 3 => 0 | _ => 0
      let V : Matrix (Fin 10) (Fin 5) ℂ := contactColumns.map (Int.cast : ℤ → ℂ)
      let idx : Fin 10 → J ⊕ Unit := ![Sum.inl ⟨-4, by decide⟩, Sum.inl ⟨-3, by decide⟩, Sum.inl ⟨-2, by decide⟩, Sum.inl ⟨-1, by decide⟩, Sum.inl ⟨0, by decide⟩, Sum.inl ⟨1, by decide⟩, Sum.inl ⟨2, by decide⟩, Sum.inl ⟨3, by decide⟩, Sum.inl ⟨4, by decide⟩, Sum.inr ()]
      ∀ (B : Matrix (Fin 10) (Fin 10) ℂ), (∀ k, B.mulVec (z k ∘ idx) = 0) →
        Real.cos (2*Real.pi*α) = -1/3 →
        ∀ k : Fin 5, k ≠ 4 → B.mulVec (V.col k) = 0 := by
    classical
    intro J α f c z contactColumns V idx B fourKernel ca
    have firstColumn : V.col 0 = z 0 ∘ idx := by
      funext i
      have hones (k : Fin 10) : contactColumns k 0 = 1 := by revert k; decide +kernel
      change (contactColumns i 0 : ℂ) = z 0 (idx i)
      rw [hones]
      rcases idx i with j|j <;> simp [z,f,c,atom]
    have basePower (g : ℝ) (j : J) :
        atom J g 0 j = Complex.exp (((2*Real.pi*g : ℝ) : ℂ)*Complex.I) ^ (j:ℤ) := by
      rw [← Complex.exp_int_mul]
      unfold atom
      congr 1
      push_cast
      ring
    have secondColumn : V.col 1 = z 1 ∘ idx := by
      have half (j : J) : atom J (1/2) 0 j = (-1 : ℂ) ^ (j:ℤ) := by
        rw [basePower,show (2*Real.pi*(1/2) : ℝ) = Real.pi by ring,Complex.exp_pi_mul_I]
      funext i
      fin_cases i
      · change ((1 : ℤ) : ℂ) = atom J (1/2) 0 ⟨-4,by decide⟩
        rw [half]
        norm_num
      · change ((-1 : ℤ) : ℂ) = atom J (1/2) 0 ⟨-3,by decide⟩
        rw [half]
        norm_num
      · change ((1 : ℤ) : ℂ) = atom J (1/2) 0 ⟨-2,by decide⟩
        rw [half]
        norm_num
      · change ((-1 : ℤ) : ℂ) = atom J (1/2) 0 ⟨-1,by decide⟩
        rw [half]
        norm_num
      · change ((1 : ℤ) : ℂ) = atom J (1/2) 0 ⟨0,by decide⟩
        rw [half]
        norm_num
      · change ((-1 : ℤ) : ℂ) = atom J (1/2) 0 ⟨1,by decide⟩
        rw [half]
        norm_num
      · change ((1 : ℤ) : ℂ) = atom J (1/2) 0 ⟨2,by decide⟩
        rw [half]
        norm_num
      · change ((-1 : ℤ) : ℂ) = atom J (1/2) 0 ⟨3,by decide⟩
        rw [half]
        norm_num
      · change ((1 : ℤ) : ℂ) = atom J (1/2) 0 ⟨4,by decide⟩
        rw [half]
        norm_num
      · change ((1:ℤ):ℂ) = 1
        norm_num
    let θ := 2*Real.pi*α
    let u := Complex.exp ((θ : ℂ) * Complex.I)
    have un : u ≠ 0 := Complex.exp_ne_zero _
    have evalPlus (j : J) : atom J α 0 j = u ^ (j:ℤ) := basePower _ _
    have evalMinus (j : J) : atom J (1-α) 0 j = (u⁻¹) ^ (j:ℤ) := by
      rw [basePower]
      congr 1
      rw [show (2*Real.pi*(1-α)) = 2*Real.pi-θ by dsimp [θ]; ring]
      simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat,sub_mul,
        Complex.exp_sub,Complex.exp_two_pi_mul_I,one_div,u]
    have sumUV : u + u⁻¹ = -2/3 := by
      change Complex.exp ((θ:ℂ)*Complex.I) + _ = _
      rw [show u⁻¹ = Complex.exp ((-(θ:ℂ))*Complex.I) by simp [u,neg_mul,Complex.exp_neg]]
      rw [Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
      have h : Complex.cos (θ:ℂ) = -1/3 := by rw [← Complex.ofReal_cos,ca]; norm_num
      rw [h]; ring
    have rel (v : ℂ) (hv : v ≠ 0) (hs : v+v⁻¹ = -2/3) : v^2 = -2/3*v-1 := by
      have hm := congrArg (· * v) hs
      rw [add_mul,inv_mul_cancel₀ hv] at hm
      linear_combination hm
    have pu := rel u un sumUV
    have pv := rel u⁻¹ (inv_ne_zero un) (by simpa [add_comm] using sumUV)
    let a := z 2 ∘ idx
    let b := z 3 ∘ idx
    let C (i : Fin 9) : ℤ := contactColumns i.castSucc 2
    let S (i : Fin 9) : ℤ := contactColumns i.castSucc 3
    have table : ∀ i : Fin 8, C i.succ + S i.succ = -3*S i.castSucc ∧
        3*S i.succ = C i.castSucc-S i.castSucc := by decide +kernel
    let R (v : ℂ) (i : Fin 9) := (C i : ℂ) + (S i : ℂ)*(3*v+1)
    have chain (v : ℂ) (hv : v^2 = -2/3*v-1) (i : Fin 9) :
        R v i = R v 0 * v^i.val := by
      induction i using Fin.induction with
      | zero => simp
      | succ i ih =>
        rw [Fin.val_succ,pow_succ,← mul_assoc]
        change R v i.succ = (R v 0 * v^i.castSucc.val) * v
        rw [← ih]
        have hA : (C i.succ : ℂ) + S i.succ = -3*(S i.castSucc : ℂ) := by
          exact_mod_cast (table i).1
        have hB : 3*(S i.succ : ℂ) = C i.castSucc - (S i.castSucc : ℂ) := by
          exact_mod_cast (table i).2
        dsimp only [R]
        linear_combination hA + v*hB - 3*(S i.castSucc : ℂ)*hv
    have entry (v : ℂ) (hn : v ≠ 0) (hv : v^2 = -2/3*v-1) (i : Fin 9) :
        81*v^((i.val:ℤ)-4) = R v i := by
      have h := chain v hv 4
      change ((81:ℤ):ℂ) + ((0:ℤ):ℂ)*(3*v+1) = R v 0*v^4 at h
      norm_num only [Int.cast_ofNat,Int.cast_zero,zero_mul,add_zero] at h
      rw [zpow_sub₀ hn,zpow_natCast,zpow_ofNat,h,chain v hv i]
      field_simp
    let coord (i : Fin 9) : J := ⟨(i.val:ℤ)-4,Finset.mem_Icc.mpr (by have := i.isLt; constructor <;> omega)⟩
    have coords : ∀ i : Fin 9, idx i.castSucc = Sum.inl (coord i) := by decide +kernel
    have pair (i : Fin 9) : 81*a i.castSucc = R u i ∧ 81*b i.castSucc = R u⁻¹ i := by
      change 81*z 2 (idx i.castSucc) = _ ∧ 81*z 3 (idx i.castSucc) = _
      rw [coords]
      change 81*atom J α 0 (coord i) = _ ∧ 81*atom J (1-α) 0 (coord i) = _
      rw [evalPlus,evalMinus]
      exact ⟨entry u un pu i,entry _ (inv_ne_zero un) pv i⟩
    have colCos : (2:ℂ) • V.col 2 = (81:ℂ) • (a+b) := by
      funext k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · change 2 * ((-81:ℤ):ℂ) = 81 * ((-1:ℂ) + -1)
        norm_num
      · change 2*(C i : ℂ) = 81*(a i.castSucc+b i.castSucc)
        obtain ⟨ha,hb⟩ := pair i
        dsimp only [R] at ha hb
        linear_combination -ha - hb - 3*(S i : ℂ)*sumUV
    have colSin : (u-u⁻¹) • V.col 3 = (27:ℂ) • (a-b) := by
      funext k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · change _ * ((0:ℤ):ℂ) = 27 * ((-1:ℂ) - -1)
        norm_num
      · change (u-u⁻¹)*(S i : ℂ) = 27*(a i.castSucc-b i.castSucc)
        obtain ⟨ha,hb⟩ := pair i
        dsimp only [R] at ha hb
        linear_combination (hb-ha)/3
    have hu : u-u⁻¹ ≠ 0 := by
      intro he
      have h : u = -1/3 := by linear_combination (sumUV + he)/2
      norm_num [h] at pu
    have firstFour (k : Fin 5) (hk : k ≠ 4) : B.mulVec (V.col k) = 0 := by
      have ha := fourKernel 2
      have hb := fourKernel 3
      change B.mulVec a = 0 at ha
      change B.mulVec b = 0 at hb
      fin_cases k
      · change B.mulVec (V.col 0) = 0
        rw [firstColumn]; exact fourKernel 0
      · change B.mulVec (V.col 1) = 0
        rw [secondColumn]; exact fourKernel 1
      · have h := congrArg B.mulVec colCos
        simp only [Matrix.mulVec_smul,Matrix.mulVec_add, ha,hb,add_zero,smul_zero] at h
        exact (smul_eq_zero.mp h).resolve_left (by norm_num)
      · have h := congrArg B.mulVec colSin
        simp only [Matrix.mulVec_smul,Matrix.mulVec_sub, ha,hb,sub_zero,smul_zero] at h
        exact (smul_eq_zero.mp h).resolve_left hu
      · contradiction
    exact firstFour

end CSOffTheGrid
