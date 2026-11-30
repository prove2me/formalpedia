-- Prove2me | solution 1 for GRH.fixed_modulus_moebius_cancellation_iff_finite_dyadic_binomial_tests
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T15:46:40.245055+00:00
-- url     : https://prove2.me/submissions/6fe5b0a8-6533-4295-8dab-c7919b558972

import Definitions.hex_7a.hex_57.Def_GRH_BinomialMoebius
import Definitions.hex_74.hex_43.Def_GRH_FactorialMoebius
import Definitions.hex_a7.hex_a6.Def_OAI_NumberTheory_DirichletL_Mellin_ExponentialSmoothing
import Theorems.hex_9b.hex_c4.Thm_GRH_finite_dyadic_binomial_reconstruction_of_a_bounded_generating_function
import Theorems.hex_7c.hex_77.Thm_GRH_uniform_abel_bound_for_finite_binomial_moments
import Theorems.hex_04.hex_e8.Thm_GRH_centered_moebius_at_modulus_iff_dirichlet_zero_free
import Theorems.hex_df.hex_e1.Thm_OAI_ShortDraftMellin_dirichlet_exp_zero_free_of_power_bound_only
import Theorems.hex_26.hex_9b.Thm_OAI_ShortDraftMellin_principal_dirichlet_exp_zero_free_of_power_bound_only
import Theorems.hex_5a.hex_cd.Thm_GRH_one_sided_moebius_square_cutoffs_iff_all_cutoffs
import Theorems.hex_d5.hex_ab.Thm_GRH_reduced_moebius_principal_bounds_of_dirichlet_prefixes
import Theorems.hex_46.hex_54.Thm_moebius_summatory_rpow_bound_of_riemannHypothesis
import Theorems.hex_17.hex_c4.Thm_moebius_dirichlet_partialSum_tendsto_of_moebius_bound
import Theorems.hex_18.hex_f7.Thm_GRH_riemannHypothesis_iff_upper_mertens_at_squares
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter Asymptotics Topology GRH.BinomialMoebius GRH.OneSidedMoebius GRH.FactorialMoebius OAI.ShortDraftMellin

private theorem classNorm {q : ℕ} (a : ZMod q) (n : ℕ) :
    ‖∑ k ∈ range (n+1), classCoeff a k‖ = |residue a n| := by
  have h : (∑ k ∈ range (n+1), classCoeff a k) = ((residue a n:ℝ):ℂ) := by
    unfold residue
    push_cast
    apply sum_congr rfl
    intro k _
    by_cases e : (k:ZMod q)=a <;> simp [classCoeff,e]
  rw [h,Complex.norm_real,Real.norm_eq_abs]

private noncomputable def units (q : ℕ) [NeZero q] := (univ : Finset (ZMod q)).filter IsUnit

/- The conversion from upper bounds to two-sided residue bounds uses the principal
mass argument in the accepted proof of
https://prove2.me/theorems/735514d1-0005-5a34-92cf-cf4af71a4b43 . -/
private theorem classPower (q : ℕ) [NeZero q] (h : centered q) (σ : ℝ)
    (hl : 1/2 < σ) (hr : σ < 1) (a : ZMod q) (ha : IsUnit a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, ‖∑ k ∈ range m, classCoeff a k‖ ≤ B*(m:ℝ)^σ := by
  classical
  have loc := GRH.centered_moebius_at_modulus_iff_dirichlet_zero_free q
  have up := loc.1.mp h
  have rh := loc.2.2 (loc.2.1.mp up)
  obtain ⟨L,hL⟩ := moebius_dirichlet_partialSum_tendsto_of_moebius_bound σ hl
    (moebius_summatory_rpow_bound_of_riemannHypothesis rh)
  let f := fun n : ℕ => (ArithmeticFunction.moebius n:ℝ)*(n:ℝ)^(-σ)
  obtain ⟨T,hT⟩ := (Metric.isBounded_range_of_tendsto _ hL.abs).bddAbove
  have hp (n : ℕ) : |∑ k ∈ range n, f k| ≤ max 0 T := by
    cases n with
    | zero => simp
    | succ n =>
      have he : range (n+1)=insert 0 (Icc 1 n) := by ext k;simp;omega
      rw [he,sum_insert (by simp),show f 0=0 by simp [f],zero_add]
      exact (hT ⟨n,rfl⟩).trans (le_max_right ..)
  obtain ⟨K,hK,_,total⟩ := GRH.reduced_moebius_principal_bounds_of_dirichlet_prefixes q σ (max 0 T) hl hr (le_max_left ..) hp
  have hall (b : ZMod q) : ∃ C : ℝ, 0 ≤ C ∧ (IsUnit b → ∀ n : ℕ, residue b n ≤ C*((n:ℝ)+1)^σ) := by
    by_cases hb : IsUnit b
    · obtain ⟨C,hC,H⟩ := (GRH.one_sided_moebius_square_cutoffs_iff_all_cutoffs b σ hl.le).1 (up σ hl hr b hb)
      exact ⟨C,hC,fun _ => H⟩
    · exact ⟨0,le_rfl,fun f => (hb f).elim⟩
  choose C hC H using hall
  let D := ∑ b ∈ units q, C b
  have hD : 0 ≤ D := sum_nonneg fun b _ => hC b
  refine ⟨C a+D+3*K,by linarith only [hC a,hD,hK],?_⟩
  intro m
  cases m with
  | zero => simp [show σ ≠ 0 by linarith]
  | succ n =>
    rw [classNorm,Nat.cast_succ]
    let X := ((n:ℝ)+1)^σ
    have hX : 0 ≤ X := Real.rpow_nonneg (by positivity) _
    have incl : a ∈ units q := mem_filter.mpr ⟨mem_univ _,ha⟩
    have mass : (∑ b ∈ units q, residue b n) =
        ∑ k ∈ range (n+1), if IsUnit (k:ZMod q) then (ArithmeticFunction.moebius k:ℝ) else 0 := by
      unfold residue
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      by_cases hk : IsUnit (k:ZMod q)
      · rw [if_pos hk,sum_eq_single (k:ZMod q)]
        · simp
        · intro b _ hb;exact if_neg (Ne.symm hb)
        · intro hh;exact (hh (mem_filter.mpr ⟨mem_univ _,hk⟩)).elim
      · rw [if_neg hk]
        apply sum_eq_zero
        intro b hb
        apply if_neg
        intro e
        exact hk (e ▸ (mem_filter.mp hb).2)
    have others : (∑ b ∈ (units q).erase a, residue b n) ≤ D*X := by
      calc
        _ ≤ ∑ b ∈ (units q).erase a, C b*X :=
          sum_le_sum (fun b hb => H b (mem_filter.mp (mem_of_mem_erase hb)).2 n)
        _ = (∑ b ∈ (units q).erase a, C b)*X := (sum_mul ..).symm
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hX
          dsimp only [D]
          rw [←sum_erase_add (units q) C incl]
          exact le_add_of_nonneg_right (hC a)
    have parts := sum_erase_add (units q) (fun b => residue b n) incl
    rw [mass] at parts
    have low : -(3*K*X) ≤ _ := (abs_le.mp (total n)).1
    have top : residue a n ≤ C a*X := H a ha n
    change |residue a n| ≤ (C a+D+3*K)*X
    apply abs_le.mpr
    constructor <;> nlinarith only [low,parts,others,top,mul_nonneg (hC a) hX,mul_nonneg hD hX,mul_nonneg hK hX]

private theorem finiteOfPower {q : ℕ} (a : ZMod q) (σ : ℝ) (hl : 0 ≤ σ) (hr : σ ≤ 1)
    (h : ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, ‖∑ k ∈ range m, classCoeff a k‖ ≤ B*(m:ℝ)^σ) :
    classTests a σ := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨40*B,by positivity,?_⟩
  intro j k _hk
  let D : ℝ := scale j
  have hD : 0 < D := by dsimp [D,scale];positivity
  let A := B*D^σ
  have hA : 0 ≤ A := mul_nonneg hB (Real.rpow_nonneg hD.le _)
  have envelope (m : ℕ) : ‖∑ n ∈ range m, classCoeff a n‖ ≤ A+(A/D)*m := by
    let t := (m:ℝ)/D
    have ht : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hD.le
    have hsmall : t^σ ≤ 1+t := by
      by_cases h1 : t ≤ 1
      · linarith only [Real.rpow_le_one ht h1 hl,ht]
      · have e := (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h1) hr).trans_eq (Real.rpow_one t)
        linarith
    have he : (m:ℝ)=D*t := by dsimp only [t];field_simp
    calc
      _ ≤ B*(m:ℝ)^σ := h m
      _ = A*t^σ := by rw [he,Real.mul_rpow hD.le ht];dsimp only [A];ring
      _ ≤ A*(1+t) := mul_le_mul_of_nonneg_left hsmall hA
      _ = _ := by dsimp only [t];ring
  have ht := GRH.uniform_abel_bound_for_finite_binomial_moments (classCoeff a) j k (length j) A (A/D)
    hA (div_nonneg hA hD.le) (fun m _ => envelope m)
  change ‖moment (classCoeff a) j k‖ ≤ 8*A+32*D*(A/D) at ht
  refine ht.trans_eq ?_
  change 8*A+32*D*(A/D) = (40*B)*D^σ
  dsimp only [A]
  field_simp
  ring

private theorem smoothing (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (σ : ℝ) (hs : 0 ≤ σ)
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ j k : ℕ, k<lowOrders j σ → ‖moment a j k‖ ≤ C*(scale j:ℝ)^σ) :
    (fun U : ℝ => ∑' n : ℕ, a n*Real.exp (-(n:ℝ)*U⁻¹)) =O[atTop] (fun U : ℝ => U^σ) := by
  refine Asymptotics.isBigO_iff.mpr ⟨(3*C+2)*(2:ℝ)^σ+3,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with U hU
  have hU0 : 0<U := zero_lt_one.trans_le hU
  let z := Real.exp (-U⁻¹)
  have z0 : 0<z := Real.exp_pos _
  have z1 : z<1 := by dsimp only [z];rw [Real.exp_lt_one_iff];exact neg_lt_zero.mpr (inv_pos.mpr hU0)
  have hgap : 0<1-z := sub_pos.mpr z1
  let H := 1/(1-z)
  have hH : 1 ≤ H := (one_le_div hgap).mpr (by linarith only [z0])
  have hHcap : H ≤ U+1 := by
    have hexp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp U⁻¹) z0.le
    change (U⁻¹+1)*z ≤ Real.exp U⁻¹*Real.exp (-U⁻¹) at hexp
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at hexp
    have hh := mul_le_mul_of_nonneg_right hexp hU0.le
    rw [show (U⁻¹+1)*z*U=z*(1+U) by field_simp,one_mul] at hh
    apply (div_le_iff₀ hgap).mpr
    nlinarith only [hh]
  obtain ⟨j,hlo,hhi⟩ := exists_nat_pow_near hH (by norm_num : (1:ℝ)<2)
  let D : ℝ := scale j
  have hd : D=(2:ℝ)^j := by dsimp only [D,scale];norm_cast
  have d0 : 0<D := by rw [hd];positivity
  have hnear : D ≤ H := hd ▸ hlo
  have upper : H < 2*D := by rw [hd];simpa [pow_succ,mul_comm] using hhi
  have hzg : 1-1/D ≤ z := by
    have m := (le_div_iff₀ hgap).mp hnear
    have n : 1-z ≤ 1/D := (le_div_iff₀ d0).mpr (by linarith only [m,mul_comm D (1-z)])
    linarith
  have hzhi : z ≤ 1-1/(2*D) := by
    have m := (div_lt_iff₀ hgap).mp upper
    have n : 1/(2*D) ≤ 1-z := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [m])
    linarith
  let x := center j
  let r := radius j
  let t := (z-x)/r
  have rp : 0<r := by change 0<3/(4*D);positivity
  have ht : 0≤t := div_nonneg (sub_nonneg.mpr hzg) rp.le
  have ht' : t ≤ 2/3 := by
    apply (div_le_iff₀ rp).mpr
    have he : x+(2/3)*r=1-1/(2*D) := by dsimp only [x,r,center,radius,D];ring
    linarith only [he,hzhi]
  have hzt : x+r*t=z := by dsimp only [t];field_simp;ring
  let M := lowOrders j σ
  have mcap : M ≤ orders j := by
    have small : M ≤ j := Nat.ceil_le.mpr (by nlinarith only [mul_nonneg hs (Nat.cast_nonneg j : (0:ℝ)≤j)])
    dsimp only [orders]
    omega
  have price : D*(1/2:ℝ)^M ≤ D^σ := by
    have ex : (1-σ)*(j:ℝ) ≤ (M:ℝ) := Nat.le_ceil _
    have bound := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) ex
    have val : (2:ℝ)^((1-σ)*(j:ℝ))=D/D^σ := by
      rw [show (1-σ)*(j:ℝ)=(j:ℝ)-(j:ℝ)*σ by ring,Real.rpow_sub (by norm_num),Real.rpow_mul (by norm_num),Real.rpow_natCast,←hd]
    rw [val,Real.rpow_natCast] at bound
    rw [div_pow,one_pow,mul_one_div]
    apply (div_le_iff₀ (by positivity)).mpr
    simpa [mul_comm] using (div_le_iff₀ (Real.rpow_pos_of_pos d0 _)).mp bound
  have b := (GRH.finite_dyadic_binomial_reconstruction_of_a_bounded_generating_function a ha j t ht ht').2.2 M mcap
    (C*D^σ) (mul_nonneg hC (Real.rpow_nonneg d0.le _)) (fun k hk => h j k hk)
  change ‖∑' n : ℕ, a n*((x+r*t)^n:ℝ)‖ ≤ 3*(C*D^σ)+2*D*(1/2:ℝ)^M+3 at b
  rw [hzt] at b
  have term (n : ℕ) : Real.exp (-(n:ℝ)*U⁻¹)=z^n := by
    dsimp only [z]
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  change ‖∑' n : ℕ, a n*Real.exp (-(n:ℝ)*U⁻¹)‖ ≤ _*‖U^σ‖
  simp_rw [term]
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hU0.le _)]
  have dU : D ≤ 2*U := by linarith only [hnear,hHcap,hU]
  have rate := Real.rpow_le_rpow d0.le dU hs
  rw [Real.mul_rpow (by norm_num) hU0.le] at rate
  nlinarith only [b,price,rate,mul_le_mul_of_nonneg_left rate hC,Real.one_le_rpow hU hs]

private theorem smoothOfClasses (q : ℕ) [NeZero q] (σ : ℝ) (hs : 0 ≤ σ)
    (checks : ∀ a : ZMod q, IsUnit a → classTests a σ) (χ : DirichletCharacter ℂ q) :
    (fun D : ℝ => mobiusExpSum χ D⁻¹) =O[atTop] (fun D : ℝ => D^σ) := by
  classical
  let f := fun n : ℕ => χ n*(ArithmeticFunction.moebius n:ℂ)
  have hf (n : ℕ) : ‖f n‖ ≤ 1 := by
    have hm : ‖(ArithmeticFunction.moebius n:ℂ)‖ ≤ 1 := by rw [Complex.norm_intCast];exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n)
    rw [show f n=χ n*(ArithmeticFunction.moebius n:ℂ) by rfl,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans hm
  have split (n : ℕ) : f n=∑ a ∈ units q, χ a*classCoeff a n := by
    by_cases hn : IsUnit (n:ZMod q)
    · rw [sum_eq_single (n:ZMod q)]
      · simp [f,classCoeff]
      · intro b _ hh;simp [classCoeff,Ne.symm hh]
      · intro h;exact (h (mem_filter.mpr ⟨mem_univ _,hn⟩)).elim
    · have zero : (∑ a ∈ units q, χ a*classCoeff a n)=0 := by
        apply sum_eq_zero
        intro b hb
        have hne : (n:ZMod q)≠b := by intro he;exact hn (he ▸ (mem_filter.mp hb).2)
        simp [classCoeff,hne]
      rw [zero]
      simp [f,MulChar.map_nonunit _ hn]
  have each (a : ZMod q) : ∃ C : ℝ, 0 ≤ C ∧ (IsUnit a → ∀ j k, k<lowOrders j σ →
      ‖moment (classCoeff a) j k‖ ≤ C*(scale j:ℝ)^σ) := by
    by_cases ha : IsUnit a
    · obtain ⟨C,hC,H⟩ := checks a ha
      exact ⟨C,hC,fun _ => H⟩
    · exact ⟨0,le_rfl,fun f => (ha f).elim⟩
  choose C hC H using each
  let B := ∑ a ∈ units q, C a
  apply smoothing f hf σ hs B (sum_nonneg fun a _ => hC a)
  intro j k hk
  have lin : moment f j k=∑ a ∈ units q, χ a*moment (classCoeff a) j k := by
    unfold moment momentAt
    simp_rw [split,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    exact sum_congr rfl (fun n _ => mul_assoc _ _ _)
  rw [lin]
  calc
    _ ≤ ∑ a ∈ units q, C a*(scale j:ℝ)^σ := (norm_sum_le ..).trans (sum_le_sum (fun a ha => by
      rw [norm_mul]
      exact ((mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _))).trans (H a (mem_filter.mp ha).2 j k hk)))
    _ = _ := (sum_mul ..).symm

private theorem localCriterion (q : ℕ) [NeZero q] :
    centered q ↔ ∀ σ : ℝ, 1/2 < σ → σ < 1 → ∀ a : ZMod q, IsUnit a → classTests a σ := by
  have loc := GRH.centered_moebius_at_modulus_iff_dirichlet_zero_free q
  constructor
  · intro h σ hl hr a ha
    exact finiteOfPower a σ (by linarith) hr.le (classPower q h σ hl hr a ha)
  · intro tests
    apply loc.1.mpr
    apply loc.2.1.mpr
    intro χ s hs pole
    by_cases high : 1 ≤ s.re
    · exact χ.LFunction_ne_zero_of_one_le_re (not_and_or.mp pole) high
    let θ := (1/2+s.re)/2
    have hl : 1/2 < θ := by dsimp only [θ];linarith
    have lt : θ < s.re := by dsimp only [θ];linarith
    have hr := lt.trans (lt_of_not_ge high)
    have H := smoothOfClasses q θ (by linarith) (tests θ hl hr) χ
    by_cases hp : χ=1
    · subst χ
      exact OAI.ShortDraftMellin.principal_dirichlet_exp_zero_free_of_power_bound_only q θ
        (by linarith) hr H s lt (fun h => pole ⟨rfl,h⟩)
    · exact OAI.ShortDraftMellin.dirichlet_exp_zero_free_of_power_bound_only χ hp θ (by linarith) hr H s lt

private theorem ordinary (a : ZMod 1) (n : ℕ) : residue a n=mertens n := by
  unfold residue mertens
  have he : range (n+1)=insert 0 (Icc 1 n) := by ext k;simp;omega
  have h (k : ℕ) : (k:ZMod 1)=a := Subsingleton.elim _ _
  simp_rw [if_pos (h _)]
  rw [he,sum_insert (by simp)];simp

theorem solution :
    (∀ (q : ℕ) [NeZero q],
      (centered q ↔ ∀ σ : ℝ, 1/2 < σ → σ < 1 → ∀ a : ZMod q, IsUnit a → classTests a σ) ∧
      (∀ σ : ℝ, 0 ≤ σ → (∀ a : ZMod q, IsUnit a → classTests a σ) →
        ∀ χ : DirichletCharacter ℂ q, (fun D : ℝ => mobiusExpSum χ D⁻¹) =O[atTop] (fun D : ℝ => D^σ))) ∧
    (RiemannHypothesis ↔ ∀ σ : ℝ, 1/2 < σ → σ < 1 → classTests (0:ZMod 1) σ) := by
  refine ⟨fun q _ => ⟨localCriterion q,smoothOfClasses q⟩,?_⟩
  have loc := GRH.centered_moebius_at_modulus_iff_dirichlet_zero_free 1
  constructor
  · intro rh σ hl hr
    have up : ∀ θ : ℝ, 1/2 < θ → θ < 1 → upper 1 θ := by
      intro θ hθ hθ' a _
      obtain ⟨C,hC,H⟩ := GRH.riemannHypothesis_iff_upper_mertens_at_squares.mp rh θ hθ hθ'
      exact ⟨C,hC,fun u => by rw [ordinary];exact H u⟩
    have hu : IsUnit (0:ZMod 1) := by rw [Subsingleton.elim (0:ZMod 1) 1];exact isUnit_one
    exact (localCriterion 1).mp (loc.1.mpr up) σ hl hr 0 hu
  · intro tests
    have h := (localCriterion 1).mpr (fun σ hl hr a _ => by rw [Subsingleton.elim a 0];exact tests σ hl hr)
    exact loc.2.2 (loc.2.1.mp (loc.1.mp h))
