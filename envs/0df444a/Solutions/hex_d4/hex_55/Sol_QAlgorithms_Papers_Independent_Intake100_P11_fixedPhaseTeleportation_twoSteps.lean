-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P11.fixedPhaseTeleportation_twoSteps
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:57:01.85294+00:00
-- url     : https://prove2.me/submissions/11eb9472-6b0e-4391-b623-15c630e81789

import Definitions.hex_70.hex_13.Def_QAlgorithms_Papers_Independent_Intake100_P11
set_option maxHeartbeats 1200000
noncomputable section

open scoped Matrix BigOperators

open QAlgorithms.Papers.Independent.Intake100.P11

/-- PDF p.7, Eq.(13) and Q.E.D. proof: fixed-coupling prefix plus two elementary
steps is universal, while zero or one extra step is not. Includes its exact
first-row obstruction. The equivalent parameter r ranges over all reals. -/
theorem solution :
    (∀ a b : ℝ,
      (∃ theta r : ℝ, teleportationHyperbolic theta r 0 0 = a ∧
        teleportationHyperbolic theta r 0 1 = b) ↔
        (b ≠ 0 ∨ a = 1 ∨ a = -1)) ∧
    (∀ A : Mat2, IsOneModeSymplectic A →
      ∃ thetaPlus thetaMinus kappa3 kappa4 : ℝ,
        0 < Real.cos thetaMinus ∧
        teleportationAncillas [kappa3, kappa4] = 4 ∧
        elementary kappa4 * elementary kappa3 *
          teleportationMatrix thetaPlus thetaMinus = A) ∧
    (∃ A : Mat2, IsOneModeSymplectic A ∧
      ∀ thetaPlus thetaMinus : ℝ, 0 < Real.cos thetaMinus →
        teleportationMatrix thetaPlus thetaMinus ≠ A) ∧
    (∃ A : Mat2, IsOneModeSymplectic A ∧
      ∀ thetaPlus thetaMinus kappa3 : ℝ, 0 < Real.cos thetaMinus →
        elementary kappa3 * teleportationMatrix thetaPlus thetaMinus ≠ A) := by
  have angle (x y : ℝ) (h : x^2+y^2=1) : ∃ u : ℝ, Real.cos u=x ∧ Real.sin u=y := by
    have hx : -1 ≤ x ∧ x ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg y, sq_nonneg (x+1), sq_nonneg (x-1)]
    have hr : Real.sqrt (1-x^2) = |y| := by
      rw [show 1-x^2=y^2 by linarith, Real.sqrt_sq_eq_abs]
    by_cases hy : 0 ≤ y
    · exact ⟨Real.arccos x, Real.cos_arccos hx.1 hx.2, by rw [Real.sin_arccos, hr, abs_of_nonneg hy]⟩
    · exact ⟨-Real.arccos x, by rw [Real.cos_neg, Real.cos_arccos hx.1 hx.2], by rw [Real.sin_neg, Real.sin_arccos, hr, abs_of_neg (lt_of_not_ge hy), neg_neg]⟩
  have transfer (p q s : ℝ) (h : p*p-q*s=1) : ∃ u v : ℝ, 0 < Real.cos v ∧
      teleportationMatrix u v = !![p,q;s,p] := by
    let v := Real.arctan ((q+s)/2)
    have hv : 0 < Real.cos v := Real.cos_arctan_pos _
    have ht : Real.sin v = ((q+s)/2)*Real.cos v := by
      apply (div_eq_iff hv.ne').mp
      rw [← Real.tan_eq_sin_div_cos]
      exact Real.tan_arctan _
    have hc := Real.sin_sq_add_cos_sq v
    rw [ht] at hc
    have hcircle : (p*Real.cos v)^2+((q-s)/2*Real.cos v)^2=1 := by
      linear_combination hc + (Real.cos v)^2*h
    obtain ⟨u,hu,hs⟩ := angle _ _ hcircle
    refine ⟨u,v,hv,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [teleportationMatrix, hu, hs, ht] <;>
      field_simp [hv.ne'] <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    constructor
    · rintro ⟨u,r,hu,hb⟩
      change Real.cos u * Real.cosh r = a at hu
      change Real.sin u * Real.cosh r + Real.sinh r = b at hb
      by_cases h : b = 0
      · right
        subst b
        have hs := Real.sin_sq_add_cos_sq u
        have hr := Real.cosh_sq_sub_sinh_sq r
        have hsq : a^2=1 := by grind +ring
        rcases (mul_eq_zero.mp (show (a-1)*(a+1)=0 by nlinarith [hsq])) with h | h
        · left; linarith
        · right; linarith
      · exact Or.inl h
    · intro hor
      by_cases hb : b=0
      · subst b
        rcases hor with h | h | h
        · exact (h rfl).elim
        · subst a; exact ⟨0,0,by norm_num [teleportationHyperbolic],by norm_num [teleportationHyperbolic]⟩
        · subst a; exact ⟨Real.pi,0,by norm_num [teleportationHyperbolic],by norm_num [teleportationHyperbolic]⟩
      · let z := (a^2+b^2-1)/(2*b)
        have hz : z*(2*b) = a^2+b^2-1 := div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hb)
        let r := Real.arsinh z
        have hs : Real.sinh r=z := Real.sinh_arsinh _
        have hc := Real.cosh_pos r
        have hr := Real.cosh_sq_sub_sinh_sq r
        rw [hs] at hr
        have hcircle : (a/Real.cosh r)^2+((b-z)/Real.cosh r)^2=1 := by
          field_simp [hc.ne']
          nlinarith only [hz,hr]
        obtain ⟨u,hu,hv⟩ := angle _ _ hcircle
        refine ⟨u,r,?_,?_⟩
        · change Real.cos u * Real.cosh r=a
          rw [hu, div_mul_cancel₀ _ hc.ne']
        · change Real.sin u * Real.cosh r + Real.sinh r=b
          rw [hv, hs, div_mul_cancel₀ _ hc.ne']; ring
  · intro A hA
    let a := A 0 0
    let b := A 0 1
    let c := A 1 0
    let d := A 1 1
    change a*d-b*c=1 at hA
    have hw : ∃ w : ℝ, b+w*d ≠ 0 := by
      by_cases hb : b=0
      · have hd : d≠0 := by intro H; rw [H, hb] at hA; norm_num at hA
        exact ⟨1, by simpa [hb] using hd⟩
      · exact ⟨0, by simpa using hb⟩
    obtain ⟨w,hw⟩ := hw
    obtain ⟨k,hk⟩ : ∃ k : ℝ, k*(b+w*d)=d-a-w*c := ⟨_,div_mul_cancel₀ _ hw⟩
    let p := -a-w*c
    let q := -b-w*d
    let s := -c+k*(a+w*c)
    have he : p*p-q*s=1 := by dsimp [p,q,s]; grind +ring
    obtain ⟨u,v,hv,ht⟩ := transfer _ _ _ he
    refine ⟨u,v,k,w,hv,rfl,?_⟩
    rw [ht]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [elementary, Matrix.mul_apply, Fin.sum_univ_two, p,q,s] <;>
      dsimp [a,b,c,d] at * <;> grind +ring
  · refine ⟨!![2,0;0,1/2],by norm_num [IsOneModeSymplectic],?_⟩
    intro u v hv eq
    have ha := congrArg (fun L : Mat2 => L 0 0) eq
    have hd := congrArg (fun L : Mat2 => L 1 1) eq
    norm_num [teleportationMatrix] at ha hd
    linarith
  · refine ⟨!![0,-1/2;2,0],by norm_num [IsOneModeSymplectic],?_⟩
    intro u v k hv eq
    have ha := congrArg (fun L : Mat2 => L 1 0) eq
    have hb := congrArg (fun L : Mat2 => L 1 1) eq
    have hzero : (Real.sin v + Real.sin u)/Real.cos v = 0 := by
      simpa [elementary, teleportationMatrix, Matrix.mul_apply, Fin.sum_univ_two] using hb
    norm_num [elementary, teleportationMatrix, Matrix.mul_apply, Fin.sum_univ_two] at ha
    field_simp [hv.ne'] at ha
    have hsum := (div_eq_iff hv.ne').mp hzero
    have hs := Real.sin_sq_add_cos_sq u
    have ht := Real.sin_sq_add_cos_sq v
    grind +ring
