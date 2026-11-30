-- Prove2me | solution 1 for APSCounting893.Main.weighted_parameter_specialization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T16:23:22.751544+00:00
-- url     : https://prove2.me/submissions/313f263c-377b-440b-8539-2f82e7d6961d

import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
import Definitions.hex_c5.hex_8f.Def_APSCounting893_Main_WeightedParameterSystem
import Theorems.hex_aa.hex_af.Thm_APSCounting893_Main_algebraic_parameter_specialization
import Theorems.hex_80.hex_50.Thm_APSCounting893_Main_approximate_vanishing_iff
import Theorems.hex_ab.hex_e0.Thm_HahnSeries_hasRamBound_natDegree_factorial_of_isRoot
import Theorems.hex_bb.hex_dc.Thm_HahnSeries_isAlgClosed_rat
import Theorems.hex_81.hex_fd.Thm_HahnSeries_mem_puiseuxRamSubfield_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma polynomial_parameter_hahn_evaluation {n : ℕ} (g : Polynomial ℂ) (j : Fin n)
    (y : Fin n → PuiseuxAmbient) :
    MvPolynomial.eval₂ HahnSeries.C y (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X j) g)=
      Polynomial.eval₂ HahnSeries.C (y j) g := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval₂_add,MvPolynomial.eval₂_add,hp,hq]
  | monomial k a => simp [Polynomial.eval₂_monomial]
lemma weighted_parameter_evaluation {n m : ℕ} (F : PolynomialMap ℂ n m)
    (g : Polynomial ℂ) (j : Fin n) (D : ℕ) (y : Fin n → PuiseuxAmbient) :
    (∀ k,0 < (MvPolynomial.eval₂ HahnSeries.C y (weightedParameterSystem F g j D k)).orderTop) ↔
      (∀ k,0 < (MvPolynomial.eval₂ HahnSeries.C y (F k)).orderTop) ∧
      0 < (Polynomial.eval₂ HahnSeries.C (y j) g).orderTop ∧
      ∀ i,0 < ((Polynomial.eval₂ HahnSeries.C (y j) g)*y i^(g.natDegree*D)).orderTop := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro k
      simpa only [weightedParameterSystem,Fin.addCases_left] using h (Fin.castAdd (1+n) k)
    · have he := h (Fin.natAdd m (Fin.castAdd n (0 : Fin 1)))
      simpa only [weightedParameterSystem,Fin.addCases_right,Fin.addCases_left,
        polynomial_parameter_hahn_evaluation] using he
    · intro i
      have he := h (Fin.natAdd m (Fin.natAdd 1 i))
      simpa only [weightedParameterSystem,Fin.addCases_right,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_pow,
        MvPolynomial.eval₂_X,polynomial_parameter_hahn_evaluation] using he
  · rintro ⟨hF,hG,hWeighted⟩ k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simpa only [weightedParameterSystem,Fin.addCases_left] using hF k
    · refine Fin.addCases (fun k => ?_) (fun i => ?_) k
      · simpa only [weightedParameterSystem,Fin.addCases_right,Fin.addCases_left,
          polynomial_parameter_hahn_evaluation] using hG
      · simpa only [weightedParameterSystem,Fin.addCases_right,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_pow,
          MvPolynomial.eval₂_X,polynomial_parameter_hahn_evaluation] using hWeighted i
lemma specialize_parameter_hahn_evaluation {n m : ℕ} (F : PolynomialMap ℂ n m)
    (j : Fin n) (β : ℂ) (y : Fin n → PuiseuxAmbient) (k : Fin m) :
    MvPolynomial.eval₂ HahnSeries.C y (specializeParameterMap F j β k)=
      MvPolynomial.eval₂ HahnSeries.C (Function.update y j (HahnSeries.C β)) (F k) := by
  classical
  have he : (MvPolynomial.eval₂Hom HahnSeries.C y).comp
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (Function.update (MvPolynomial.X : Fin n → Polynomials ℂ n) j (MvPolynomial.C β)))=
      MvPolynomial.eval₂Hom HahnSeries.C (Function.update y j (HahnSeries.C β)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      by_cases hi : i=j
      · subst i; simp
      · simp [hi,Ne.symm hi]
  exact RingHom.congr_fun he (F k)
end APSCounting893.Main
end Component_0

section Component_1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
open Polynomial HahnSeries
open scoped LaurentSeries RatFunc
namespace APSCounting893.Main

noncomputable def seriesValuationRing : ValuationSubring PuiseuxAmbient :=
  (AddValuation.toValuation (HahnSeries.addVal ℚ ℂ)).valuationSubring

lemma mem_seriesValuationRing (z : PuiseuxAmbient) :
    z ∈ seriesValuationRing ↔ 0 ≤ z.orderTop := Iff.rfl

lemma orderTop_nonnegative_of_monic_root (z : PuiseuxAmbient)
    (p : Polynomial PuiseuxAmbient) (hp : p.Monic)
    (hcoeff : ∀ i, 0 ≤ (p.coeff i).orderTop) (hz : p.eval z = 0) :
    0 ≤ z.orderTop := by
  classical
  let T := seriesValuationRing.toSubring
  have hT : (↑p.coeffs : Set PuiseuxAmbient) ⊆ T := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Polynomial.mem_coeffs_iff.mp ha
    exact hcoeff i
  letI : IsFractionRing T PuiseuxAmbient :=
    inferInstanceAs (IsFractionRing seriesValuationRing PuiseuxAmbient)
  letI : IsIntegrallyClosed T := inferInstanceAs (IsIntegrallyClosed seriesValuationRing)
  have hint : IsIntegral T z := by
    refine ⟨p.toSubring T hT, (Polynomial.monic_toSubring _ _ _).mpr hp, ?_⟩
    change Polynomial.eval₂ T.subtype z (p.toSubring T hT) = 0
    rw [← Polynomial.eval_map, Polynomial.map_toSubring]
    exact hz
  obtain ⟨u, hu⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hu]
  exact u.property

noncomputable def ramOneAlgHom : LaurentSeries ℂ →ₐ[ℂ] PuiseuxAmbient where
  toRingHom := HahnSeries.puiseuxRamEmb (by decide : 0 < 1)
  commutes' c := by
    simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, HahnSeries.ofPowerSeries_C]
    exact HahnSeries.embDomainRingHom_C (R := ℂ)

noncomputable def rationalSeriesHom : RatFunc ℂ →ₐ[ℂ] PuiseuxAmbient where
  toRingHom := ramOneAlgHom.toRingHom.comp (algebraMap (RatFunc ℂ) (LaurentSeries ℂ))
  commutes' c := by
    change ramOneAlgHom (algebraMap (RatFunc ℂ) (LaurentSeries ℂ) (algebraMap ℂ (RatFunc ℂ) c)) = _
    rw [IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (RatFunc ℂ),
      ← IsScalarTower.algebraMap_apply (Polynomial ℂ) (RatFunc ℂ) (LaurentSeries ℂ)]
    have hL : algebraMap (Polynomial ℂ) (LaurentSeries ℂ) (algebraMap ℂ (Polynomial ℂ) c) =
        algebraMap ℂ (LaurentSeries ℂ) c := by
      rw [HahnSeries.algebraMap_apply',
        ← IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (PowerSeries ℂ)]
      simp [HahnSeries.algebraMap_apply', HahnSeries.ofPowerSeries_C]
    rw [hL]
    exact ramOneAlgHom.commutes c

lemma rationalSeriesHom_X :
    rationalSeriesHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X) =
      HahnSeries.single (1 : ℚ) (1 : ℂ) := by
  change ramOneAlgHom (algebraMap (RatFunc ℂ) (LaurentSeries ℂ) RatFunc.X) = _
  rw [RatFunc.coe_X]
  change HahnSeries.embDomain _ (HahnSeries.single (1 : ℤ) (1 : ℂ)) = _
  rw [HahnSeries.embDomain_single]
  simp [HahnSeries.ramScale]

lemma rationalSeriesHom_puiseux (r : RatFunc ℂ) :
    HahnSeries.HasRamBound 1 (rationalSeriesHom r) := by
  apply (HahnSeries.mem_puiseuxRamSubfield_iff (by decide : 0 < 1)).mp
  exact ⟨algebraMap (RatFunc ℂ) (LaurentSeries ℂ) r, rfl⟩

lemma rationalSeriesHom_unique {M : Type} [Field M] [Algebra ℂ M] [Algebra (RatFunc ℂ) M]
    [IsScalarTower ℂ (RatFunc ℂ) M] (rho : M →ₐ[ℂ] PuiseuxAmbient)
    (ht : rho (algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X)) =
      HahnSeries.single (1 : ℚ) (1 : ℂ)) :
    rho.toRingHom.comp (algebraMap (RatFunc ℂ) M) = rationalSeriesHom.toRingHom := by
  apply IsFractionRing.ringHom_ext (A := Polynomial ℂ)
  have hpoly : (rho.toRingHom.comp (algebraMap (RatFunc ℂ) M)).comp
        (algebraMap (Polynomial ℂ) (RatFunc ℂ)) =
      rationalSeriesHom.toRingHom.comp (algebraMap (Polynomial ℂ) (RatFunc ℂ)) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply]
      change rho (algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ)
        (algebraMap ℂ (Polynomial ℂ) c))) =
        rationalSeriesHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) (algebraMap ℂ (Polynomial ℂ) c))
      rw [← IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (RatFunc ℂ),
        ← IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) M]
      exact (rho.commutes c).trans (rationalSeriesHom.commutes c).symm
    · change rho (algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ) X)) =
        rationalSeriesHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) X)
      rw [rationalSeriesHom_X]
      exact ht
  exact fun p => RingHom.congr_fun hpoly p

lemma algebraic_image_puiseux {M : Type} [Field M] [Algebra ℂ M] [Algebra (RatFunc ℂ) M]
    [IsScalarTower ℂ (RatFunc ℂ) M] [Algebra.IsAlgebraic (RatFunc ℂ) M]
    (rho : M →ₐ[ℂ] PuiseuxAmbient)
    (ht : rho (algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X)) =
      HahnSeries.single (1 : ℚ) (1 : ℂ)) (z : M) : IsPuiseux (rho z) := by
  classical
  have hz : IsIntegral (RatFunc ℂ) z := (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  let q := (minpoly (RatFunc ℂ) z).map rationalSeriesHom.toRingHom
  have hq : q ≠ 0 := (minpoly.monic hz).map rationalSeriesHom.toRingHom |>.ne_zero
  have hcoeff : ∀ i, HahnSeries.HasRamBound 1 (q.coeff i) := by
    intro i
    simpa [q] using rationalSeriesHom_puiseux ((minpoly (RatFunc ℂ) z).coeff i)
  have hroot : q.IsRoot (rho z) := by
    have heq := rationalSeriesHom_unique rho ht
    change q.eval (rho z) = 0
    dsimp only [q]
    rw [Polynomial.eval_map]
    rw [← heq]
    rw [← Polynomial.eval₂_map]
    change Polynomial.eval₂ rho.toRingHom (rho.toRingHom z)
      ((minpoly (RatFunc ℂ) z).map (algebraMap (RatFunc ℂ) M)) = 0
    rw [Polynomial.eval₂_at_apply]
    simpa using congrArg rho (minpoly.aeval (RatFunc ℂ) z)
  exact ⟨q.natDegree.factorial, Nat.factorial_pos _,
    (HahnSeries.mem_puiseuxRamSubfield_iff (Nat.factorial_pos _)).mpr
      (HahnSeries.hasRamBound_natDegree_factorial_of_isRoot hq hcoeff hroot)⟩

lemma polynomial_image_nonnegative {M : Type} [Field M] [Algebra ℂ M] [Algebra (RatFunc ℂ) M]
    [IsScalarTower ℂ (RatFunc ℂ) M] (rho : M →ₐ[ℂ] PuiseuxAmbient)
    (ht : rho (algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X)) =
      HahnSeries.single (1 : ℚ) (1 : ℂ)) (p : Polynomial ℂ) :
    0 ≤ (rho (algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ) p))).orderTop := by
  let f : Polynomial ℂ →+* PuiseuxAmbient :=
    rho.toRingHom.comp ((algebraMap (RatFunc ℂ) M).comp (algebraMap (Polynomial ℂ) (RatFunc ℂ)))
  have hc (c : ℂ) : f (Polynomial.C c) ∈ seriesValuationRing := by
    change rho (algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ)
      (algebraMap ℂ (Polynomial ℂ) c))) ∈ seriesValuationRing
    rw [← IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (RatFunc ℂ),
      ← IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) M, rho.commutes]
    rw [mem_seriesValuationRing]
    simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
    by_cases hc : c = 0
    · simp [hc]
    · rw [HahnSeries.orderTop_single hc]
      exact le_rfl
  have hX : f Polynomial.X ∈ seriesValuationRing := by
    change (HahnSeries.addVal ℚ ℂ) (f Polynomial.X) ≥ 0
    change 0 ≤ (f Polynomial.X).orderTop
    change 0 ≤ (rho (algebraMap (RatFunc ℂ) M
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X))).orderTop
    rw [ht]
    simp
  have hf : f p ∈ seriesValuationRing := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [map_add] using seriesValuationRing.add_mem _ _ hp hq
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact seriesValuationRing.mul_mem _ _ (hc c) (seriesValuationRing.pow_mem hX n)
  exact hf

end APSCounting893.Main



end Component_1

section Component_2

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open HahnSeries
namespace APSCounting893.Main

lemma ramBound_mul_right {e f : ℕ} (he : 0 < e) (hf : 0 < f)
    {s : PuiseuxAmbient} (hs : HahnSeries.HasRamBound e s) :
    HahnSeries.HasRamBound (e * f) s := by
  intro q hq
  obtain ⟨k, hk⟩ := hs hq
  refine ⟨k * (f : ℤ), ?_⟩
  rw [← hk]
  have he0 : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  have hf0 : (f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne'
  push_cast
  field_simp

lemma isPuiseux_zero : IsPuiseux (0 : PuiseuxAmbient) := by
  exact ⟨1, by decide, (HahnSeries.puiseuxRamSubfield ℂ (by decide : 0 < 1)).zero_mem⟩

lemma isPuiseux_one : IsPuiseux (1 : PuiseuxAmbient) := by
  exact ⟨1, by decide, (HahnSeries.puiseuxRamSubfield ℂ (by decide : 0 < 1)).one_mem⟩

lemma isPuiseux_single (q : ℚ) (c : ℂ) : IsPuiseux (HahnSeries.single q c) := by
  refine ⟨q.den, q.den_pos, (HahnSeries.mem_puiseuxRamSubfield_iff q.den_pos).mpr ?_⟩
  intro r hr
  have hrq : r = q := by
    by_contra h
    exact hr (HahnSeries.coeff_single_of_ne h)
  subst r
  exact ⟨q.num, Rat.num_div_den q⟩

lemma isPuiseux_inv {s : PuiseuxAmbient} (hs : IsPuiseux s) : IsPuiseux s⁻¹ := by
  obtain ⟨e, he, hs⟩ := hs
  exact ⟨e, he, (HahnSeries.puiseuxRamSubfield ℂ he).inv_mem hs⟩

lemma isPuiseux_mul {s t : PuiseuxAmbient} (hs : IsPuiseux s) (ht : IsPuiseux t) :
    IsPuiseux (s * t) := by
  obtain ⟨e, he, hs⟩ := hs
  obtain ⟨f, hf, ht⟩ := ht
  refine ⟨e * f, Nat.mul_pos he hf, ?_⟩
  have hs' := ramBound_mul_right he hf ((HahnSeries.mem_puiseuxRamSubfield_iff he).mp hs)
  have ht' := ramBound_mul_right hf he ((HahnSeries.mem_puiseuxRamSubfield_iff hf).mp ht)
  rw [Nat.mul_comm f e] at ht'
  exact (HahnSeries.puiseuxRamSubfield ℂ (Nat.mul_pos he hf)).mul_mem
    ((HahnSeries.mem_puiseuxRamSubfield_iff (Nat.mul_pos he hf)).mpr hs')
    ((HahnSeries.mem_puiseuxRamSubfield_iff (Nat.mul_pos he hf)).mpr ht')

lemma isPuiseux_div {s t : PuiseuxAmbient} (hs : IsPuiseux s) (ht : IsPuiseux t) :
    IsPuiseux (s / t) := by
  rw [div_eq_mul_inv]
  exact isPuiseux_mul hs (isPuiseux_inv ht)

lemma positive_orderTop_of_integral_residue_zero (s : PuiseuxAmbient)
    (hs : 0 ≤ s.orderTop) (hres : s.coeff 0 = 0) : 0 < s.orderTop := by
  by_cases hzero : s = 0
  · simp [hzero]
  have horder : 0 ≤ s.order := HahnSeries.zero_le_orderTop_iff.mp hs
  have hne : s.order ≠ 0 := by
    intro h
    have hlead := HahnSeries.leadingCoeff_ne_zero.mpr hzero
    rw [HahnSeries.leadingCoeff_eq, h] at hlead
    exact hlead hres
  exact HahnSeries.zero_lt_orderTop_of_order (lt_of_le_of_ne horder (Ne.symm hne))

lemma normalize_puiseux_coordinates {n : ℕ} (w : Fin n → PuiseuxAmbient)
    (hw : ∀ j, IsPuiseux (w j)) (hn : ∃ j, w j ≠ 0) :
    ∃ a : PuiseuxAmbient, a ≠ 0 ∧ IsPuiseux a ∧
      (∀ j, 0 ≤ (a * w j).orderTop) ∧ ∃ j, (a * w j).orderTop = 0 := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun j => w j ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := hn
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image S (fun i => (w i).order) hS
  have hj0 : w j ≠ 0 := (Finset.mem_filter.mp hj).2
  let a : PuiseuxAmbient := HahnSeries.single (-(w j).order) (1 : ℂ)
  have ha : a ≠ 0 := by simp [a]
  have hao : a.order = -(w j).order := HahnSeries.order_single one_ne_zero
  refine ⟨a, ha, isPuiseux_single _ _, ?_, j, ?_⟩
  · intro i
    by_cases hi : w i = 0
    · simp [hi]
    · have hle : (w j).order ≤ (w i).order :=
        hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (mul_ne_zero ha hi), HahnSeries.order_mul ha hi, hao]
      have hh : 0 ≤ -(w j).order + (w i).order := by linarith
      exact_mod_cast hh
  · rw [← HahnSeries.order_eq_orderTop_of_ne_zero (mul_ne_zero ha hj0), HahnSeries.order_mul ha hj0, hao]
    simp

end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma isPuiseux_update_constant {n : ℕ} (y : Fin n → PuiseuxAmbient)
    (hy : ∀ i,IsPuiseux (y i)) (j : Fin n) (β : ℂ) :
    ∀ i,IsPuiseux (Function.update y j (HahnSeries.C β) i) := by
  classical
  intro i
  by_cases h : i=j
  · subst i
    simpa only [Function.update_self,HahnSeries.C_apply] using isPuiseux_single (0 : ℚ) β
  · simpa [h,Ne.symm h] using hy i
lemma weighted_parameter_specialization_proof {n m : ℕ}
    (F : PolynomialMap ℂ n m) (g : Polynomial ℂ) (j : Fin n) (D : ℕ)
    (hDegreeG : 0 < g.natDegree) (hDegree : ∀ k,(F k).totalDegree ≤ D) :
    hasAPS (weightedParameterSystem F g j D) ↔
      ∃ β : ℂ,g.eval β=0 ∧ hasAPS (specializeParameterMap F j β) := by
  classical
  constructor
  · intro hAPS
    obtain ⟨y,hy,hValues⟩ :=
      (approximate_vanishing_iff n (m+(1+n)) (weightedParameterSystem F g j D)).1.mpr hAPS
    obtain ⟨hF,hG,hWeighted⟩ := (weighted_parameter_evaluation F g j D y).mp hValues
    let β := (y j).coeff 0
    have hRoot : g.eval β=0 := by
      have h := algebraic_parameter_specialization g hDegreeG y j
        (0 : MvPolynomial (Fin n) ℂ) D (by simp) hG hWeighted (by simp)
      exact h.1
    refine ⟨β,hRoot,?_⟩
    apply (approximate_vanishing_iff n m (specializeParameterMap F j β)).1.mp
    refine ⟨y,hy,?_⟩
    intro k
    rw [specialize_parameter_hahn_evaluation]
    exact (algebraic_parameter_specialization g hDegreeG y j (F k) D
      (hDegree k) hG hWeighted (hF k)).2
  · rintro ⟨β,hRoot,hAPS⟩
    obtain ⟨y,hy,hF⟩ := (approximate_vanishing_iff n m (specializeParameterMap F j β)).1.mpr hAPS
    let y' := Function.update y j (HahnSeries.C β)
    apply (approximate_vanishing_iff n (m+(1+n)) (weightedParameterSystem F g j D)).1.mp
    refine ⟨y',isPuiseux_update_constant y hy j β,?_⟩
    apply (weighted_parameter_evaluation F g j D y').mpr
    have hGZero : Polynomial.eval₂ HahnSeries.C (y' j) g=0 := by
      simp only [y',Function.update_self,Polynomial.eval₂_at_apply,hRoot,map_zero]
    refine ⟨?_,?_,?_⟩
    · intro k
      have h := hF k
      rw [specialize_parameter_hahn_evaluation] at h
      exact h
    · simp [hGZero]
    · intro i
      simp [hGZero]
end APSCounting893.Main
end Component_3

open APSCounting893.Main
theorem solution {n m : ℕ}
    (F : PolynomialMap ℂ n m) (g : Polynomial ℂ) (j : Fin n) (D : ℕ)
    (hDegreeG : 0 < g.natDegree) (hDegree : ∀ k,(F k).totalDegree ≤ D) :
    hasAPS (weightedParameterSystem F g j D) ↔
      ∃ β : ℂ,g.eval β=0 ∧ hasAPS (specializeParameterMap F j β) := by
  exact APSCounting893.Main.weighted_parameter_specialization_proof F g j D hDegreeG hDegree
