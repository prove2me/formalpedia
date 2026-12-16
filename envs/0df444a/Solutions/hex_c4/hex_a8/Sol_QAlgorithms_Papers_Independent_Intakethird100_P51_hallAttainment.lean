-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P51.hallAttainment
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-16T22:32:24.861763+00:00
-- url     : https://prove2.me/submissions/09e79da3-4b9d-46b6-b777-033995ce53a3

import Definitions.hex_ff.hex_41.Def_QAlgorithms_Papers_Independent_Intakethird100_P51
import Theorems.hex_87.hex_3c.Thm_QAlgorithms_Papers_Independent_Intakethird100_P51_holevoAttainment
noncomputable section
open Matrix QAlgorithms
open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator MatrixOrder Kronecker
open QAlgorithms.Papers.Independent.Intakethird100.P51
open QAlgorithms.Papers.Independent.Information100.P63 (Mat)
open QAlgorithms.Papers.Independent.Information100.P56 (entropy holevo IsLaw)
open QAlgorithms.Papers.Independent.Information100.P27 (average shannon)
open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy marginalAB channelAdjoint IsSupported)
open QAlgorithms.Papers.Independent.Dependency50.P35 (marginalAC)
open QAlgorithms.Papers.Independent.Gap48.P19 (shannonNats)
open QAlgorithms.Papers.Independent.Gap48.P33 (measurementInformation)
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false

variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
  [DecidableEq A] [DecidableEq B]

private lemma mix_pos {w : J → ℝ} (hw : IsLaw w) {X : J → Mat A}
    (hx : ∀ j, (X j).PosSemidef) : (average w X).PosSemidef :=
  posSemidef_sum _ fun j _ => (hx j).smul
    (show 0 ≤ (w j : ℂ) from Complex.nonneg_iff.mpr ⟨hw.1 j,rfl⟩)

private lemma mix_null {w : J → ℝ} (hw : IsLaw w) {X : J → Mat A}
    (hx : ∀ j, (X j).PosSemidef) (v : A → ℂ) :
    average w X *ᵥ v = 0 ↔ ∀ j, 0 < w j → X j *ᵥ v = 0 := by
  have cn (j) : 0 ≤ (w j : ℂ) := Complex.nonneg_iff.mpr ⟨hw.1 j,rfl⟩
  rw [← (mix_pos hw hx).dotProduct_mulVec_zero_iff, average, Matrix.sum_mulVec, dotProduct_sum]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg (cn j) ((hx j).dotProduct_mulVec_nonneg _))]
  constructor
  · intro e j hj
    exact ((hx j).dotProduct_mulVec_zero_iff v).mp
      ((mul_eq_zero.mp (e j (Finset.mem_univ _))).resolve_left (Complex.ofReal_ne_zero.mpr hj.ne'))
  intro h j _
  rcases (hw.1 j).eq_or_lt with e|e
  · simp [← e]
  simp [h j e]

private lemma mix_sup {w : J → ℝ} (hw : IsLaw w) {X : J → Mat A}
    (hx : ∀ j, (X j).PosSemidef) (j : J) (hj : 0 < w j) :
    IsSupported (X j) (average w X) := by
  intro v hv
  exact (mix_null hw hx v).mp hv j hj

variable {I : Type} [Fintype I] [DecidableEq I]

private lemma rootHerm (X : Mat I) : (cfc Real.sqrt X).IsHermitian :=
  cfc_predicate _ _

private lemma rootSq {X : Mat I} (h : X.PosSemidef) :
    cfc Real.sqrt X * cfc Real.sqrt X = X := by
  rw [h.1.cfc_eq]
  conv => rhs; rw [h.1.spectral_theorem]
  simp only [Matrix.IsHermitian.cfc, ← map_mul, diagonal_mul_diagonal]
  congr 2
  ext i
  simp [← Complex.ofReal_mul, Real.mul_self_sqrt (h.eigenvalues_nonneg i)]
private lemma invHerm (X : Mat I) : (inverseRoot X).IsHermitian :=
  cfc_predicate _ _
private lemma dualProb {O : Type} {X : Mat I} (h : X.PosSemidef) (E : O → Mat I) (b : O) :
    effectProb (E b) X = (dualUnnormalized X E b).trace.re := by
  unfold effectProb dualUnnormalized
  rw [trace_mul_cycle, rootSq h, trace_mul_comm]
variable {O : Type} [Fintype O] [DecidableEq O]

private def Partner (R : Mat A) (w : J → ℝ) (X E : J → Mat A) :=
  ∀ j, (w j : ℂ) • X j = dualUnnormalized R E j

private lemma avg_density {w : J → ℝ} (hw : IsLaw w) {X : J → Mat A}
    (hx : ∀ j, IsDensityMatrix (X j)) : IsDensityMatrix (average w X) := by
  refine ⟨mix_pos hw (fun j => (hx j).1),?_⟩
  simp only [average,trace_sum,trace_smul,smul_eq_mul,fun j => (hx j).2,mul_one,← Complex.ofReal_sum,
    hw.2,Complex.ofReal_one]

private lemma partner_avg {R : Mat A} (hr : R.PosSemidef) {w : J → ℝ} {X E : J → Mat A}
    (he : IsPOVM E) (h : Partner R w X E) : average w X = R := by
  unfold Partner at h
  simp only [average,h,dualUnnormalized,← Matrix.sum_mul,← Matrix.mul_sum,he.2,Matrix.mul_one,rootSq hr]

private lemma partner_states {R : Mat A} (hr : IsDensityMatrix R) {E : O → Mat A} (he : IsPOVM E) :
    ∃ w : O → ℝ, IsLaw w ∧ ∃ X : O → Mat A, (∀ b, IsDensityMatrix (X b)) ∧ Partner R w X E := by
  let D := dualUnnormalized R E
  let w := fun b => effectProb (E b) R
  let X := fun b => if 0 < w b then dualStates R E b else R
  have d (b) : (D b).PosSemidef := by
    have p := (he.1 b).mul_mul_conjTranspose_same (cfc Real.sqrt R)
    rw [(rootHerm R).eq] at p
    exact p
  have tr (b) : (D b).trace = (w b : ℂ) :=
    Complex.ext (dualProb hr.1 E b).symm (Complex.nonneg_iff.mp (d b).trace_nonneg).2.symm
  have nn (b) : 0 ≤ w b := by
    have t := (d b).trace_nonneg
    rw [tr] at t
    exact (Complex.nonneg_iff.mp t).1
  have tot : ∑ b, D b = R := by
    simp only [D,dualUnnormalized,← Matrix.sum_mul,← Matrix.mul_sum,he.2,Matrix.mul_one,rootSq hr.1]
  refine ⟨w,⟨nn,?_⟩,X,fun b => ?_,fun b => ?_⟩
  · apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, ← tr, ← Matrix.trace_sum, tot, hr.2, Complex.ofReal_one]
  · unfold X
    split
    next h =>
      refine ⟨(d b).smul (show 0 ≤ (w b : ℂ)⁻¹ by
        rw [← Complex.ofReal_inv]; exact Complex.nonneg_iff.mpr ⟨(inv_pos.mpr h).le,rfl⟩),?_⟩
      change ((w b : ℂ)⁻¹ • D b).trace = _
      rw [trace_smul, smul_eq_mul,tr,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h.ne')]
    exact hr
  · rcases (nn b).eq_or_lt with h|h
    · have z := (d b).trace_eq_zero_iff.mp (by rw [tr,← h,Complex.ofReal_zero])
      change (w b : ℂ) • X b = D b
      rw [z,← h,Complex.ofReal_zero,zero_smul]
    rw [show X b = _ from if_pos h]
    exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr h.ne') _

private lemma outer (R : Mat A) :
    cfc Real.sqrt R * inverseRoot R = inverseRoot R * cfc Real.sqrt R ∧
    cfc Real.sqrt R * inverseRoot R * cfc Real.sqrt R = cfc Real.sqrt R := by
  by_cases h : R.IsHermitian
  · unfold inverseRoot
    rw [h.cfc_eq,h.cfc_eq]
    constructor
    · simp only [Matrix.IsHermitian.cfc,← map_mul,diagonal_mul_diagonal]
      congr 2
      ext i
      exact mul_comm _ _
    simp only [Matrix.IsHermitian.cfc,← map_mul,diagonal_mul_diagonal]
    congr 2
    ext i
    simp [mul_inv_cancel_left₀, mul_inv_mul_cancel]
  have hh : ¬ IsSelfAdjoint R := h
  rw [cfc_apply_of_not_predicate _ hh]
  simp

private lemma partner_effects {R : Mat A} (hr : IsDensityMatrix R)
    {w : J → ℝ} (hw : IsLaw w) {X : J → Mat A} (hx : ∀ j, IsDensityMatrix (X j))
    (ha : average w X = R) : ∃ E : J → Mat A, IsPOVM E ∧ Partner R w X E := by
  let S := cfc Real.sqrt R
  let T := inverseRoot R
  let P := S * T
  let Q := 1 - P
  have st : S * T = T * S := (outer R).1
  have ps : P * S = S := (outer R).2
  have ph : Pᴴ = P := by
    unfold P
    rw [conjTranspose_mul,show Sᴴ = S from (rootHerm _).eq,show Tᴴ = T from (invHerm _).eq,st]
  have qh : Qᴴ = Q := by rw [show Q = 1 - P from rfl,conjTranspose_sub,ph,conjTranspose_one]
  have pp : P * P = P := by change P * (S*T) = _;rw [← Matrix.mul_assoc,ps]
  have qs : Q * S = 0 := by unfold Q; rw [Matrix.sub_mul,Matrix.one_mul,ps,sub_self]
  have sq : S * Q = 0 := by
    have h := congrArg conjTranspose qs
    rwa [conjTranspose_mul,qh,show Sᴴ = S from (rootHerm _).eq,conjTranspose_zero] at h
  have r : S * S = R := rootSq hr.1
  have tq : T * R * T = P := by
    rw [← r,← Matrix.mul_assoc,← st,show S * T = P from rfl,ps]
  let E j := (w j : ℂ) • (T * X j * T + Q * Q)
  refine ⟨E,⟨fun j => ?_,?_⟩,fun j => ?_⟩
  · have a := (hx j).1.mul_mul_conjTranspose_same T
    have b := posSemidef_conjTranspose_mul_self Q
    rw [show Tᴴ = T from (invHerm _).eq] at a
    rw [qh] at b
    exact (a.add b).smul (show 0 ≤ (w j : ℂ) from Complex.nonneg_iff.mpr ⟨hw.1 j,rfl⟩)
  · have sum : ∑ j, E j = T * average w X * T + ((∑ j,w j : ℝ) : ℂ) • (Q*Q) := by
      simp only [E,smul_add,Finset.sum_add_distrib,average,Matrix.mul_sum,Matrix.sum_mul,
        Matrix.mul_smul,Matrix.smul_mul,Complex.ofReal_sum,Finset.sum_smul]
    rw [sum,ha,tq,hw.2,Complex.ofReal_one,one_smul]
    unfold Q
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,pp]
    abel
  · change _ = S * E j * S
    rcases (hw.1 j).eq_or_lt with e|e
    · simp [E,← e]
    have ns := mix_sup hw (fun i => (hx i).1) j e
    rw [ha] at ns
    have u : X j * Q = 0 := by
      have m : R * Q = 0 := by rw [← r,Matrix.mul_assoc,sq,Matrix.mul_zero]
      ext a b
      have v : R *ᵥ (fun i => Q i b) = 0 := funext fun i => congrArg (fun Z : Mat A => Z i b) m
      exact congrFun (show X j *ᵥ (fun i => Q i b) = 0 from ns v) a
    have xp : X j * P = X j := by
      unfold Q at u
      rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at u
      exact u.symm
    have px : P * X j = X j := by
      have t := congrArg conjTranspose xp
      rwa [conjTranspose_mul,ph,(hx j).1.1.eq] at t
    unfold E
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,← Matrix.mul_assoc S Q Q,sq,
      Matrix.zero_mul,add_zero,← Matrix.mul_assoc,← Matrix.mul_assoc,
      show S * T = P from rfl,px,Matrix.mul_assoc,← st,xp]
private def xl (u : ℝ) := u * Real.logb 2 u

private lemma xl_mul (x y : ℝ) : xl (x*y) = xl x * y + x * xl y := by
  by_cases hx : x = 0
  · simp [hx,xl]
  by_cases hy : y = 0
  · simp [hy,xl]
  unfold xl Real.logb
  rw [Real.log_mul hx hy]
  ring

private lemma info_exp {w : J → ℝ} {X : J → Mat A} {E : O → Mat A}
    (hx : ∀ j, IsDensityMatrix (X j)) (he : IsPOVM E) {u : O → ℝ}
    (hu : ∀ b, ∑ j, w j * effectProb (E b) (X j) = u b) :
    measurementInformation w X E = shannon u + shannon w +
      ∑ j, ∑ b, xl (w j * effectProb (E b) (X j)) := by
  have p (j) : ∑ b, effectProb (E b) (X j) = 1 := by
    simp only [effectProb,← Complex.re_sum,← trace_sum,← Matrix.sum_mul,he.2,Matrix.one_mul,
      (hx j).2,Complex.one_re]
  have e (j) : ∑ b, xl (w j * effectProb (E b) (X j)) = xl (w j) -
      w j * shannon (fun b => effectProb (E b) (X j)) := by
    simp only [xl_mul,Finset.sum_add_distrib,← Finset.mul_sum,p,mul_one]
    simp [shannon,xl]
  simp only [measurementInformation, hu, e, Finset.sum_sub_distrib]
  have z : shannon w = -∑ j, xl (w j) := rfl
  rw [z]
  ring

private lemma prob_of {R : Mat A} (hr : IsDensityMatrix R) {w : J → ℝ}
    {X E : J → Mat A} (hx : ∀ j, IsDensityMatrix (X j))
    (h : Partner R w X E) (j) : effectProb (E j) R = w j := by
  rw [dualProb hr.1 E,← h j,trace_smul,(hx j).2,smul_eq_mul,mul_one,Complex.ofReal_re]

private lemma marg_of {R : Mat A} {w : J → ℝ} {X : J → Mat A}
    (ha : average w X = R) (M : Mat A) :
    ∑ j, w j * effectProb M (X j) = effectProb M R := by
  rw [← ha]
  simp only [average,effectProb,Matrix.mul_sum, Matrix.mul_smul,trace_sum,Complex.re_sum,
    trace_smul,smul_eq_mul,Complex.re_ofReal_mul]

private lemma partner_info [DecidableEq J] {R : Mat A} (hr : IsDensityMatrix R) {w : J → ℝ}
    {X F : J → Mat A} (hx : ∀ j, IsDensityMatrix (X j)) (hf : IsPOVM F) (h : Partner R w X F)
    {u : O → ℝ} {Y E : O → Mat A} (hy : ∀ b, IsDensityMatrix (Y b)) (he : IsPOVM E)
    (k : Partner R u Y E) : measurementInformation w X E = measurementInformation u Y F := by
  have a (b) := (marg_of (partner_avg hr.1 hf h) (E b)).trans (prob_of hr hy k b)
  have d (j) := (marg_of (partner_avg hr.1 he k) (F j)).trans (prob_of hr hx h j)
  have p (j b) : w j * effectProb (E b) (X j) = u b * effectProb (F j) (Y b) := by
    unfold effectProb
    rw [← Complex.re_ofReal_mul,← Complex.re_ofReal_mul,← smul_eq_mul (w j : ℂ),← smul_eq_mul (u b : ℂ),
      ← trace_smul,← trace_smul,← Matrix.mul_smul,← Matrix.mul_smul,h j,k b]
    unfold dualUnnormalized
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc (F j),← Matrix.mul_assoc (F j),
      Matrix.mul_assoc (E b * _) (F j),trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [info_exp hx he a,info_exp hy hf d,add_comm (shannon u),Finset.sum_comm]
  simp only [p]

private lemma partner_holevo {R : Mat A} (hr : IsDensityMatrix R)
    {u : O → ℝ} (hu : IsLaw u) {Y E : O → Mat A} (hy : ∀ b, IsDensityMatrix (Y b))
    (he : IsPOVM E) (k : Partner R u Y E) :
    hallBound R E = holevo u Y ∧
    hallRelative R E = ∑ b, if 0 < u b then u b *
      (relativeEntropy (Y b) (average u Y)).toReal else 0 := by
  have z b (p : 0 < u b) : dualStates R E b = Y b := by
    rw [dualStates,prob_of hr hy k,← k b,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr p.ne')]
  have h := partner_avg hr.1 he k
  constructor
  · change hallBound R E = entropy (average u Y) - ∑ b, u b * entropy (Y b)
    rw [hallBound,h]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    rw [prob_of hr hy k]
    rcases (hu.1 b).eq_or_lt with e|e
    · simp [← e]
    rw [if_pos e,z b e]
  · rw [hallRelative,h]
    apply Finset.sum_congr rfl
    intro b _
    rw [prob_of hr hy k]
    split
    next h => rw [z b h]
    rfl
private lemma comm_partner {R : Mat A} {u : O → ℝ} (hu : IsLaw u) {Y E : O → Mat A}
    (k : Partner R u Y E) :
    (∀ b c, dualUnnormalized R E b * dualUnnormalized R E c =
      dualUnnormalized R E c * dualUnnormalized R E b) ↔
    ∀ b c, 0 < u b → 0 < u c → Y b * Y c = Y c * Y b := by
  have e (b c) : dualUnnormalized R E b * dualUnnormalized R E c =
      ((u b : ℂ) * u c) • (Y b * Y c) := by
    rw [← k b,← k c,Matrix.smul_mul, Matrix.mul_smul,smul_smul]
  constructor
  · intro h b c hb hc
    have z := h b c
    rw [e,e,mul_comm (u c : ℂ)] at z
    exact smul_right_injective _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne')
      (Complex.ofReal_ne_zero.mpr hc.ne')) z
  intro h b c
  rw [e,e,mul_comm (u c : ℂ)]
  rcases (hu.1 b).eq_or_lt with hb|hb
  · simp [← hb]
  rcases (hu.1 c).eq_or_lt with hc|hc
  · simp [← hc]
  rw [h b c hb hc]

private lemma comm_effects {R : Mat A} (hr : FaithfulDensity R) {E : O → Mat A} (he : IsPOVM E)
    (h : ∀ b c, dualUnnormalized R E b * dualUnnormalized R E c =
      dualUnnormalized R E c * dualUnnormalized R E b) (b : O) :
    R * E b = E b * R := by
  let S := cfc Real.sqrt R
  let D := dualUnnormalized R E
  have s : S * S = R := rootSq hr.1.posSemidef
  have e : ∑ c, D c = R := by
    change ∑ c, S * E c * S = _
    rw [← Matrix.sum_mul,← Matrix.mul_sum,he.2,Matrix.mul_one,s]
  have t : R * D b = D b * R := by
    conv => lhs; lhs; rw [← e]
    conv => rhs; rhs; rw [← e]
    rw [Matrix.sum_mul,Matrix.mul_sum]
    exact Finset.sum_congr rfl fun c _ => h c b
  have u : IsUnit S := isUnit_of_mul_isUnit_left (show IsUnit (S * S) by rw [s]; exact hr.1.isUnit)
  apply u.mul_left_cancel
  apply u.mul_right_cancel
  change R * (S * E b * S) = S * E b * S * R at t
  rw [← s] at t ⊢
  simpa only [Matrix.mul_assoc] using t

theorem solution {A O : Type}
    [Fintype A] [Fintype O]
    [DecidableEq A] [DecidableEq O]
    [Nonempty A] [Nonempty O] (rho : Mat A) (hr : FaithfulDensity rho) (E : O → Mat A) (hE : IsPOVM E) :
    let commuting := ∀ b c, dualUnnormalized rho E b * dualUnnormalized rho E c =
      dualUnnormalized rho E c * dualUnnormalized rho E b
    ((∃ m : ℕ, 0 < m ∧ ∃ w : Fin m → ℝ, IsLaw w ∧
      ∃ sigma : Fin m → Mat A, (∀ j, IsDensityMatrix (sigma j)) ∧ average w sigma = rho ∧
        (Real.log 2 * measurementInformation w sigma E) = hallBound rho E) ↔ commuting) ∧
    (commuting → ∀ b, rho * E b = E b * rho) := by
  have d : IsDensityMatrix rho := ⟨hr.1.posSemidef,hr.2⟩
  obtain ⟨u,hu,Y,hy,k⟩ := partner_states d hE
  have b := (partner_holevo d hu hy hE k).1
  have att := (holevoAttainment u hu Y hy).1
  refine ⟨?_, comm_effects hr hE⟩
  rw [comm_partner hu k, ← att]
  constructor
  · rintro ⟨m,hm,w,hw,X,hx,ha,h⟩
    obtain ⟨F,hf,g⟩ := partner_effects d hw hx ha
    rw [partner_info d hx hf g hy hE k,b] at h
    exact ⟨m,hm,F,hf,h⟩
  rintro ⟨m,hm,F,hf,h⟩
  obtain ⟨w,hw,X,hx,g⟩ := partner_states d hf
  refine ⟨m,hm,w,hw,X,hx,partner_avg d.1 hf g,?_⟩
  rw [partner_info d hx hf g hy hE k,b,h]

end
