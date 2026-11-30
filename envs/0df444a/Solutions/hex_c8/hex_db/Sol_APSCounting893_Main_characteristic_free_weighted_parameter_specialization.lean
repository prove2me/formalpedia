-- Prove2me | solution 1 for APSCounting893.Main.characteristic_free_weighted_parameter_specialization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T17:54:59.588315+00:00
-- url     : https://prove2.me/submissions/d51c89e2-20a5-41d8-88d2-660c242e9df0

import Definitions.hex_c5.hex_8f.Def_APSCounting893_Main_WeightedParameterSystem
import Mathlib
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Valuation.LocalSubring
import Theorems.hex_53.hex_e6.Thm_APSCounting893_Main_algebraic_laurent_valuation_residue_model
import Theorems.hex_df.hex_ac.Thm_APSCounting893_Main_characteristic_free_valuative_aps
import Theorems.hex_02.hex_26.Thm_APSCounting893_Main_origin_relations_descent
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open HahnSeries
namespace APSCounting893.Main

noncomputable def nonnegativeHahnRing (K : Type) [Field K] : ValuationSubring (HahnSeries ℚ K) :=
  (AddValuation.toValuation (HahnSeries.addVal ℚ K)).valuationSubring

lemma hahn_coeff_zero_mul_nonnegative {K : Type} [Field K] (x y : HahnSeries ℚ K)
    (hx : 0 ≤ x.orderTop) (hy : 0 ≤ y.orderTop) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hy0 : y = 0
  · simp [hy0]
  have hxo : 0 ≤ x.order := HahnSeries.zero_le_orderTop_iff.mp hx
  have hyo : 0 ≤ y.order := HahnSeries.zero_le_orderTop_iff.mp hy
  by_cases hxord : x.order = 0
  · by_cases hyord : y.order = 0
    · simpa only [HahnSeries.leadingCoeff_eq, hxord, hyord, add_zero] using HahnSeries.coeff_mul_order_add_order x y
    · have hpos : 0 < y.order := lt_of_le_of_ne hyo (Ne.symm hyord)
      rw [HahnSeries.coeff_eq_zero_of_lt_order hpos, mul_zero]
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [HahnSeries.order_mul hx0 hy0, hxord, zero_add]
      exact hpos
  · have hpos : 0 < x.order := lt_of_le_of_ne hxo (Ne.symm hxord)
    rw [HahnSeries.coeff_eq_zero_of_lt_order hpos, zero_mul]
    apply HahnSeries.coeff_eq_zero_of_lt_order
    rw [HahnSeries.order_mul hx0 hy0]
    exact lt_of_lt_of_le hpos (le_add_of_nonneg_right hyo)

noncomputable def hahnResidueHom (K : Type) [Field K] : nonnegativeHahnRing K →+* K where
  toFun x := x.val.coeff 0
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp
  map_mul' x y := hahn_coeff_zero_mul_nonnegative x.val y.val x.property y.property

noncomputable def hahnConstantLift (K : Type) [Field K] : K →+* nonnegativeHahnRing K where
  toFun c := ⟨HahnSeries.C c, by
    change 0 ≤ (HahnSeries.C c : HahnSeries ℚ K).orderTop
    rw [HahnSeries.zero_le_orderTop_iff, HahnSeries.order_C]⟩
  map_zero' := Subtype.ext HahnSeries.C.map_zero
  map_one' := Subtype.ext HahnSeries.C.map_one
  map_add' a b := Subtype.ext (HahnSeries.C.map_add a b)
  map_mul' a b := Subtype.ext (HahnSeries.C.map_mul a b)

lemma hahnResidue_constant {K : Type} [Field K] (c : K) :
    hahnResidueHom K (hahnConstantLift K c) = c := by simp [hahnResidueHom, hahnConstantLift]

lemma hahnResidue_single_one {K : Type} [Field K] :
    ∃ x : nonnegativeHahnRing K, x.val = HahnSeries.single (1 : ℚ) (1 : K) ∧ hahnResidueHom K x = 0 := by
  refine ⟨⟨HahnSeries.single (1 : ℚ) (1 : K), ?_⟩, rfl, ?_⟩
  · change 0 ≤ (HahnSeries.single (1 : ℚ) (1 : K)).orderTop
    rw [HahnSeries.orderTop_single]
    · norm_num
    · exact one_ne_zero
  · simp [hahnResidueHom, HahnSeries.coeff_single_of_ne]

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma hahn_positive_order_iff_residue_zero {K : Type} [Field K] (x : HahnSeries ℚ K)
    (hx : 0≤x.orderTop) : 0<x.orderTop ↔ x.coeff 0=0 := by
  constructor
  · intro h
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop h
  · intro hres
    by_cases hzero : x=0
    · simp [hzero]
    have hOrder : 0≤x.order := HahnSeries.zero_le_orderTop_iff.mp hx
    have hNe : x.order≠0 := by
      intro h
      have hLead := HahnSeries.leadingCoeff_ne_zero.mpr hzero
      rw [HahnSeries.leadingCoeff_eq,h] at hLead
      exact hLead hres
    exact HahnSeries.zero_lt_orderTop_of_order (lt_of_le_of_ne hOrder (Ne.symm hNe))
lemma hahn_residue_on_valuation_subring {K E : Type} [Field K] [Field E]
    (ψ : E →+* HahnSeries ℚ K) (ι : K →+* E)
    (hConstants : ∀ c : K,ψ (ι c)=HahnSeries.C c)
    (V : ValuationSubring E) (hV : ∀ z : E,z∈V ↔ 0≤(ψ z).orderTop) :
    ∃ ρ : V →+* K,Function.Surjective ρ ∧
      (∀ x : V,ρ x=(ψ x.val).coeff 0) ∧
      (∀ x : V,ρ x=0 ↔ 0<(ψ x.val).orderTop) := by
  let into : V →+* nonnegativeHahnRing K := {
    toFun x := ⟨ψ x.val,(hV x.val).mp x.property⟩
    map_zero' := Subtype.ext ψ.map_zero
    map_one' := Subtype.ext ψ.map_one
    map_add' a b := Subtype.ext (ψ.map_add a b)
    map_mul' a b := Subtype.ext (ψ.map_mul a b) }
  let ρ := (hahnResidueHom K).comp into
  refine ⟨ρ,?_,fun _ => rfl,?_⟩
  · intro c
    have hMember : ι c∈V := by
      apply (hV (ι c)).mpr
      rw [hConstants]
      exact HahnSeries.zero_le_orderTop_iff.mpr (by rw [HahnSeries.order_C])
    refine ⟨⟨ι c,hMember⟩,?_⟩
    change (ψ (ι c)).coeff 0=c
    rw [hConstants,HahnSeries.C_apply,HahnSeries.coeff_single_same]
  · intro x
    change (ψ x.val).coeff 0=0 ↔ 0<(ψ x.val).orderTop
    exact (hahn_positive_order_iff_residue_zero _ ((hV x.val).mp x.property)).symm
lemma hahn_pullback_residue {K E : Type} [Field K] [Field E]
    (ψ : E →+* HahnSeries ℚ K) (ι : K →+* E)
    (hConstants : ∀ c : K,ψ (ι c)=HahnSeries.C c) :
    let V := (nonnegativeHahnRing K).comap ψ
    ∃ ρ : V →+* K,Function.Surjective ρ ∧
      (∀ x : V,ρ x=(ψ x.val).coeff 0) ∧
      (∀ x : V,ρ x=0 ↔ 0<(ψ x.val).orderTop) := by
  exact hahn_residue_on_valuation_subring ψ ι hConstants _ (fun _ => Iff.rfl)
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 400000
open MvPolynomial
namespace APSCounting893.Main
lemma totalDegree_eval₂_bounded_general {K L σ : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (g : Fin n → MvPolynomial σ L) (D : ℕ)
    (hg : ∀ i, (g i).totalDegree ≤ D) (p : MvPolynomial (Fin n) K) :
    (eval₂Hom (MvPolynomial.C.comp f) g p).totalDegree ≤ D * p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [eval₂Hom_monomial]
  apply (totalDegree_mul _ _).trans
  simp only [RingHom.coe_comp, Function.comp_apply, totalDegree_C, zero_add]
  rw [Finsupp.prod_pow]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans (Finset.sum_le_sum (fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg i))))
  rw [← Finset.sum_mul]
  simpa [Finsupp.sum_fintype, Nat.mul_comm] using Nat.mul_le_mul_right D (le_totalDegree he)

end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma polynomial_variable_specialization_factor {K : Type} [Field K] {n : ℕ}
    (p : MvPolynomial (Fin n) K) (j : Fin n) (c : K) :
    ∃ H : MvPolynomial (Fin n) K,
      p-MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => if i=j then MvPolynomial.C c else MvPolynomial.X i) p=
          (MvPolynomial.X j-MvPolynomial.C c)*H ∧ H.totalDegree ≤ p.totalDegree := by
  classical
  let phi : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) K :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => if i=j then MvPolynomial.C c else MvPolynomial.X i)
  have hPhiDegree : (phi p).totalDegree ≤ p.totalDegree := by
    have h := totalDegree_eval₂_bounded_general (RingHom.id K)
      (fun i : Fin n => if i=j then MvPolynomial.C c else MvPolynomial.X i) 1
      (fun i => by split_ifs <;> simp) p
    simpa only [phi,RingHom.comp_id,one_mul] using h
  have hDifferenceDegree : (p-phi p).totalDegree ≤ p.totalDegree :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le le_rfl hPhiDegree)
  by_cases hZero : p-phi p=0
  · exact ⟨0,by simpa only [mul_zero] using hZero,by simp⟩
  let I : Ideal (MvPolynomial (Fin n) K) :=
    Ideal.span {MvPolynomial.X j-MvPolynomial.C c}
  let quotient := Ideal.Quotient.mk I
  have hRelation : quotient (MvPolynomial.X j)=quotient (MvPolynomial.C c) := by
    apply sub_eq_zero.mp
    rw [←map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [I]))
  have hComposition : quotient.comp phi=quotient := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change quotient (phi (MvPolynomial.C a))=quotient (MvPolynomial.C a)
      simp only [phi,MvPolynomial.eval₂Hom_C]
    · intro i
      change quotient (phi (MvPolynomial.X i))=quotient (MvPolynomial.X i)
      by_cases hi : i=j
      · subst i
        simpa only [phi,MvPolynomial.eval₂Hom_X',if_pos rfl,ite_true] using hRelation.symm
      · simp only [phi,MvPolynomial.eval₂Hom_X',if_neg hi]
  have hMemory : p-phi p∈I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change quotient (p-phi p)=0
    rw [map_sub]
    have h := RingHom.congr_fun hComposition p
    simp only [RingHom.comp_apply] at h
    rw [h,sub_self]
  have hDivides : MvPolynomial.X j-MvPolynomial.C c ∣ p-phi p :=
    Ideal.mem_span_singleton.mp hMemory
  obtain ⟨H,hFactor⟩ := hDivides
  refine ⟨H,hFactor,?_⟩
  have hHDivides : H ∣ p-phi p :=
    ⟨MvPolynomial.X j-MvPolynomial.C c,by simpa only [mul_comm] using hFactor⟩
  exact (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hHDivides hZero).trans hDifferenceDegree
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main.CharacteristicFree
variable {K : Type} [Field K] [IsAlgClosed K]
lemma coordinate_order_minimum {n : ℕ} (x : Fin n → (HahnSeries ℚ K)) :
    ∃ q : ℚ,q ≤ 0 ∧ (∀ i,q ≤ (x i).order) ∧
      (q=0 ∨ ∃ i,x i ≠ 0 ∧ q=(x i).order) := by
  classical
  let S : Finset ℚ := insert 0 (Finset.univ.image (fun i => (x i).order))
  have hS : S.Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  let q := S.min' hS
  have hZero : q ≤ 0 := Finset.min'_le S 0 (Finset.mem_insert_self _ _)
  have hCoordinate : ∀ i,q ≤ (x i).order := by
    intro i
    apply Finset.min'_le
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  refine ⟨q,hZero,hCoordinate,?_⟩
  by_cases hq : q=0
  · exact Or.inl hq
  · right
    have hqMem : q∈S := Finset.min'_mem S hS
    have hImage : q∈Finset.univ.image (fun i => (x i).order) :=
      (Finset.mem_insert.mp hqMem).resolve_left hq
    obtain ⟨i,hi,hOrder⟩ := Finset.mem_image.mp hImage
    refine ⟨i,?_,hOrder.symm⟩
    intro hx
    apply hq
    simpa only [hx,HahnSeries.order_zero] using hOrder.symm
end APSCounting893.Main.CharacteristicFree
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main.CharacteristicFree
variable {K : Type} [Field K] [IsAlgClosed K]
lemma series_power_product_order_bound {n : ℕ} (x : Fin n → (HahnSeries ℚ K)) (e : Fin n → ℕ)
    (q : ℚ) (hX : ∀ i,(q : WithTop ℚ) ≤ (x i).orderTop) (s : Finset (Fin n)) :
    (∑ i∈s,e i) • (q : WithTop ℚ) ≤ (∏ i∈s,x i^e i).orderTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,add_nsmul,HahnSeries.orderTop_mul]
    apply add_le_add _ ih
    exact (nsmul_le_nsmul_right (hX i) (e i)).trans HahnSeries.orderTop_nsmul_le_orderTop_pow
lemma series_polynomial_order_lower_bound {n : ℕ} (p : MvPolynomial (Fin n) K)
    (x : Fin n → (HahnSeries ℚ K)) (q : ℚ) (D : ℕ) (hq : q ≤ 0)
    (hX : ∀ i,(q : WithTop ℚ) ≤ (x i).orderTop)
    (hDegree : p.totalDegree ≤ D) :
    D • (q : WithTop ℚ) ≤ (MvPolynomial.eval₂ HahnSeries.C x p).orderTop := by
  classical
  rw [MvPolynomial.eval₂_eq']
  apply (HahnSeries.addVal ℚ K).map_le_sum
  intro e he
  have hMonomial : (∑ i : Fin n,e i) ≤ D := by
    have h := (MvPolynomial.le_totalDegree he).trans hDegree
    simpa [Finsupp.sum_fintype] using h
  have hq' : (q : WithTop ℚ) ≤ 0 := by exact_mod_cast hq
  have hSmall := nsmul_le_nsmul_left_of_nonpos hq' hMonomial
  have hProduct := series_power_product_order_bound x (fun i => e i) q hX Finset.univ
  have hProd : D • (q : WithTop ℚ) ≤ (∏ i : Fin n,x i^e i).orderTop :=
    hSmall.trans hProduct
  have hCoefficient : 0 ≤ (HahnSeries.C (p.coeff e) : (HahnSeries ℚ K)).orderTop :=
    HahnSeries.orderTop_single_le
  change D • (q : WithTop ℚ) ≤
    (HahnSeries.C (p.coeff e)*(∏ i : Fin n,x i^e i)).orderTop
  rw [HahnSeries.orderTop_mul]
  exact hProd.trans (le_add_of_nonneg_left hCoefficient)
end APSCounting893.Main.CharacteristicFree
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main.CharacteristicFree
variable {K : Type} [Field K] [IsAlgClosed K]
lemma weighted_order_pos (alpha delta v : ℚ) (d D : ℕ) (hd : 0 < d)
    (hBound : alpha ≤ d • delta) (hPositive : 0 < alpha+(d*D) • v) :
    0 < delta+D • v := by
  have hLarger : 0 < d • delta+(d*D) • v :=
    lt_of_lt_of_le hPositive (add_le_add hBound (le_refl ((d*D) • v)))
  apply (nsmul_pos_iff hd.ne').mp
  simpa only [smul_add,mul_smul] using hLarger
lemma series_weighted_polynomial_suppression {n : ℕ} (p : MvPolynomial (Fin n) K)
    (x : Fin n → (HahnSeries ℚ K)) (a b : (HahnSeries ℚ K)) (d D : ℕ)
    (hd : 0 < d) (hDegree : p.totalDegree ≤ D) (hA : 0 < a.orderTop)
    (hBound : b.orderTop ≤ d • a.orderTop)
    (hX : ∀ i,0 < (b*x i^(d*D)).orderTop) :
    0 < (a*MvPolynomial.eval₂ HahnSeries.C x p).orderTop := by
  classical
  by_cases ha0 : a=0
  · simp [ha0]
  have hb0 : b ≠ 0 := by
    intro hb
    have hFinite : d • a.orderTop ≠ ⊤ := by
      rw [←HahnSeries.order_eq_orderTop_of_ne_zero ha0,←WithTop.coe_nsmul]
      exact WithTop.coe_ne_top
    apply hFinite
    apply top_le_iff.mp
    simpa only [hb,HahnSeries.orderTop_zero] using hBound
  have haOrder : 0 < a.order := by
    have h := hA
    rw [←HahnSeries.order_eq_orderTop_of_ne_zero ha0] at h
    exact_mod_cast h
  have hBoundOrder : b.order ≤ d • a.order := by
    have h := hBound
    rw [←HahnSeries.order_eq_orderTop_of_ne_zero hb0,←HahnSeries.order_eq_orderTop_of_ne_zero ha0,
      ←WithTop.coe_nsmul] at h
    exact_mod_cast h
  have hCoordinate (i : Fin n) (hi : x i ≠ 0) : 0 < a.order+D • (x i).order := by
    have h := hX i
    have hPower : (x i^(d*D)).orderTop=(d*D) • (x i).orderTop :=
      (HahnSeries.addVal ℚ K).map_pow _ _
    rw [HahnSeries.orderTop_mul,hPower,←HahnSeries.order_eq_orderTop_of_ne_zero hb0,
      ←HahnSeries.order_eq_orderTop_of_ne_zero hi,←WithTop.coe_nsmul,←WithTop.coe_add] at h
    have hQ : 0 < b.order+(d*D) • (x i).order := by exact_mod_cast h
    exact weighted_order_pos b.order a.order (x i).order d D hd hBoundOrder hQ
  obtain ⟨q,hq,hqCoordinate,hqAttained⟩ := coordinate_order_minimum x
  have hXTop : ∀ i,(q : WithTop ℚ) ≤ (x i).orderTop := by
    intro i
    by_cases hi : x i=0
    · simp only [hi,HahnSeries.orderTop_zero,le_top]
    · rw [←HahnSeries.order_eq_orderTop_of_ne_zero hi]
      exact_mod_cast hqCoordinate i
  have hCombined : 0 < a.order+D • q := by
    rcases hqAttained with hqZero|⟨i,hi,hqi⟩
    · simpa only [hqZero,smul_zero,add_zero] using haOrder
    · rw [hqi]
      exact hCoordinate i hi
  have hPolynomial := series_polynomial_order_lower_bound p x q D hq hXTop hDegree
  rw [HahnSeries.orderTop_mul,←HahnSeries.order_eq_orderTop_of_ne_zero ha0]
  have hPositive : (0 : WithTop ℚ) < (a.order : WithTop ℚ)+D • (q : WithTop ℚ) := by
    exact_mod_cast hCombined
  exact hPositive.trans_le (add_le_add (le_refl (a.order : WithTop ℚ)) hPolynomial)
end APSCounting893.Main.CharacteristicFree
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main.CharacteristicFree
variable {K : Type} [Field K] [IsAlgClosed K]
lemma series_sub_constant_nonnegative (z : (HahnSeries ℚ K)) (hz : 0 ≤ z.orderTop) (c : K) :
    0 ≤ (z-HahnSeries.C c).orderTop := by
  apply le_trans _ HahnSeries.min_orderTop_le_orderTop_sub
  apply le_min hz
  exact HahnSeries.orderTop_single_le
lemma series_residue_distance_positive (z : (HahnSeries ℚ K)) (hz : 0 ≤ z.orderTop) :
    0 < (z-HahnSeries.C (z.coeff 0)).orderTop := by
  apply (hahn_positive_order_iff_residue_zero _
    (series_sub_constant_nonnegative z hz (z.coeff 0))).mpr
  simp
lemma series_away_residue_order_zero (z : (HahnSeries ℚ K)) (hz : 0 ≤ z.orderTop) (c : K)
    (hc : c ≠ z.coeff 0) : (z-HahnSeries.C c).orderTop=0 := by
  have hNonneg := series_sub_constant_nonnegative z hz c
  have hCoeff : (z-HahnSeries.C c).coeff 0 ≠ 0 := by
    simpa using (sub_ne_zero.mpr hc.symm : z.coeff 0-c ≠ 0)
  apply le_antisymm _ hNonneg
  apply le_of_not_gt
  intro hPos
  exact hCoeff (HahnSeries.coeff_eq_zero_of_lt_orderTop hPos)
lemma series_factor_order_le_residue_distance (z : (HahnSeries ℚ K)) (hz : 0 ≤ z.orderTop)
    (c : K) : (z-HahnSeries.C c).orderTop ≤
      (z-HahnSeries.C (z.coeff 0)).orderTop := by
  by_cases hc : c=z.coeff 0
  · rw [hc]
  · rw [series_away_residue_order_zero z hz c hc]
    exact le_of_lt (series_residue_distance_positive z hz)
lemma series_product_order_le_residue_distance (z : (HahnSeries ℚ K)) (hz : 0 ≤ z.orderTop)
    (s : Multiset K) :
    ((s.map (fun c => z-HahnSeries.C c)).prod).orderTop ≤
      s.card • (z-HahnSeries.C (z.coeff 0)).orderTop := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons c s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,HahnSeries.orderTop_mul,Multiset.card_cons,
      add_nsmul,one_nsmul]
    exact (add_le_add (series_factor_order_le_residue_distance z hz c) ih).trans_eq (add_comm _ _)
lemma monic_polynomial_order_le_residue_distance (p : Polynomial K) (hp : p.Monic)
    (z : (HahnSeries ℚ K)) (hz : 0 ≤ z.orderTop) :
    (Polynomial.eval₂ HahnSeries.C z p).orderTop ≤
      p.natDegree • (z-HahnSeries.C (z.coeff 0)).orderTop := by
  have hSplits : p.Splits := IsAlgClosed.splits p
  have hFactor : Polynomial.eval₂ HahnSeries.C z p=
      ((p.roots.map (fun c => z-HahnSeries.C c)).prod) := by
    have h := congrArg (fun q : Polynomial K =>
      Polynomial.eval₂ (HahnSeries.C : K →+* (HahnSeries ℚ K)) z q)
      (hSplits.eq_prod_roots_of_monic hp)
    simpa only [Polynomial.eval₂_multiset_prod,Multiset.map_map,Function.comp_def,
      Polynomial.eval₂_sub,Polynomial.eval₂_X,Polynomial.eval₂_C] using h
  rw [hFactor,hSplits.natDegree_eq_card_roots]
  exact series_product_order_le_residue_distance z hz p.roots
end APSCounting893.Main.CharacteristicFree
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main.CharacteristicFree
variable {K : Type} [Field K] [IsAlgClosed K]
lemma series_eval_substitution {n m : ℕ} (F : PolynomialMap K n m)
    (p : Polynomials K m) (x : Fin n → HahnSeries ℚ K) :
    MvPolynomial.eval₂ HahnSeries.C x (MvPolynomial.eval₂Hom MvPolynomial.C F p)=
      MvPolynomial.eval₂ HahnSeries.C
        (fun j => MvPolynomial.eval₂ HahnSeries.C x (F j)) p := by
  have h := MvPolynomial.map_eval₂Hom
    (MvPolynomial.C : K →+* MvPolynomial (Fin n) K) F
    (MvPolynomial.eval₂Hom (HahnSeries.C : K →+* HahnSeries ℚ K) x) p
  simp only [MvPolynomial.eval₂Hom_comp_C] at h
  convert h using 1 <;> rfl
lemma series_variable_specialization {n : ℕ} (p : MvPolynomial (Fin n) K)
    (y : Fin n → (HahnSeries ℚ K)) (j : Fin n) (c : K) :
    MvPolynomial.eval₂ HahnSeries.C y
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => if i=j then MvPolynomial.C c else MvPolynomial.X i) p)=
    MvPolynomial.eval₂ HahnSeries.C (Function.update y j (HahnSeries.C c)) p := by
  classical
  have h := series_eval_substitution
    (fun i : Fin n => if i=j then MvPolynomial.C c else MvPolynomial.X i) p y
  have hFunction : (fun i : Fin n =>
      MvPolynomial.eval₂ HahnSeries.C y (if i=j then MvPolynomial.C c else MvPolynomial.X i))=
      Function.update y j (HahnSeries.C c) := by
    funext i
    by_cases hi : i=j
    · subst i
      simp
    · simp [hi,Ne.symm hi]
  simpa only [hFunction] using h
lemma suppressed_variable_specialization {n : ℕ} (p : MvPolynomial (Fin n) K)
    (y : Fin n → (HahnSeries ℚ K)) (j : Fin n) (c : K) (b : (HahnSeries ℚ K)) (d D : ℕ)
    (hd : 0 < d) (hDegree : p.totalDegree ≤ D)
    (hDistance : 0 < (y j-HahnSeries.C c).orderTop)
    (hBound : b.orderTop ≤ d • (y j-HahnSeries.C c).orderTop)
    (hWeighted : ∀ i,0 < (b*y i^(d*D)).orderTop)
    (hValue : 0 < (MvPolynomial.eval₂ HahnSeries.C y p).orderTop) :
    0 < (MvPolynomial.eval₂ HahnSeries.C (Function.update y j (HahnSeries.C c)) p).orderTop := by
  classical
  obtain ⟨H,hFactor,hHDegree⟩ := polynomial_variable_specialization_factor p j c
  have hEvalFactor :
      MvPolynomial.eval₂ HahnSeries.C y p-
        MvPolynomial.eval₂ HahnSeries.C (Function.update y j (HahnSeries.C c)) p=
      (y j-HahnSeries.C c)*MvPolynomial.eval₂ HahnSeries.C y H := by
    have h := congrArg (MvPolynomial.eval₂Hom HahnSeries.C y) hFactor
    change MvPolynomial.eval₂ HahnSeries.C y
      (p-MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => if i=j then MvPolynomial.C c else MvPolynomial.X i) p)=
      MvPolynomial.eval₂ HahnSeries.C y ((MvPolynomial.X j-MvPolynomial.C c)*H) at h
    simpa only [MvPolynomial.eval₂_sub,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X,
      MvPolynomial.eval₂_C,series_variable_specialization] using h
  have hSuppression := series_weighted_polynomial_suppression H y
    (y j-HahnSeries.C c) b d D hd (hHDegree.trans hDegree) hDistance hBound hWeighted
  have hDifference : 0 < (MvPolynomial.eval₂ HahnSeries.C y p-
      MvPolynomial.eval₂ HahnSeries.C (Function.update y j (HahnSeries.C c)) p).orderTop := by
    rw [hEvalFactor]
    exact hSuppression
  have hPositive := (lt_min hValue hDifference).trans_le
    (HahnSeries.min_orderTop_le_orderTop_sub (x:=MvPolynomial.eval₂ HahnSeries.C y p)
      (y:=MvPolynomial.eval₂ HahnSeries.C y p-
        MvPolynomial.eval₂ HahnSeries.C (Function.update y j (HahnSeries.C c)) p))
  simpa only [sub_sub_cancel] using hPositive
end APSCounting893.Main.CharacteristicFree
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main.CharacteristicFree
variable {K : Type} [Field K] [IsAlgClosed K]
lemma polynomial_parameter_hahn_evaluation {n : ℕ} (g : Polynomial K) (j : Fin n)
    (y : Fin n → (HahnSeries ℚ K)) :
    MvPolynomial.eval₂ HahnSeries.C y (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X j) g)=
      Polynomial.eval₂ HahnSeries.C (y j) g := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval₂_add,MvPolynomial.eval₂_add,hp,hq]
  | monomial k a => simp [Polynomial.eval₂_monomial]
lemma weighted_parameter_evaluation {n m : ℕ} (F : PolynomialMap K n m)
    (g : Polynomial K) (j : Fin n) (D : ℕ) (y : Fin n → (HahnSeries ℚ K)) :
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
lemma specialize_parameter_hahn_evaluation {n m : ℕ} (F : PolynomialMap K n m)
    (j : Fin n) (β : K) (y : Fin n → (HahnSeries ℚ K)) (k : Fin m) :
    MvPolynomial.eval₂ HahnSeries.C y (specializeParameterMap F j β k)=
      MvPolynomial.eval₂ HahnSeries.C (Function.update y j (HahnSeries.C β)) (F k) := by
  classical
  have he : (MvPolynomial.eval₂Hom HahnSeries.C y).comp
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (Function.update (MvPolynomial.X : Fin n → Polynomials K n) j (MvPolynomial.C β)))=
      MvPolynomial.eval₂Hom HahnSeries.C (Function.update y j (HahnSeries.C β)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      by_cases hi : i=j
      · subst i; simp
      · simp [hi,Ne.symm hi]
  exact RingHom.congr_fun he (F k)
end APSCounting893.Main.CharacteristicFree
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma valuation_subring_mem_of_monic_eval_mem {K : Type} [Field K]
    (V : ValuationSubring K) (p : Polynomial K) (hp : p.Monic)
    (hDegree : 0 < p.natDegree) (hCoefficients : ∀ i,p.coeff i∈V)
    (z : K) (hEval : p.eval z∈V) : z∈V := by
  classical
  let q := p-Polynomial.C (p.eval z)
  have hQ : q.Monic := hp.sub_of_left
    ((Polynomial.degree_C_le : (Polynomial.C (p.eval z)).degree ≤ 0).trans_lt
      (Polynomial.natDegree_pos_iff_degree_pos.mp hDegree))
  have hCoefficientsQ : ∀ i,q.coeff i∈V := by
    intro i
    simp only [q,Polynomial.coeff_sub]
    apply V.sub_mem (hCoefficients i)
    by_cases hi : i=0
    · subst i
      rw [Polynomial.coeff_C_zero]
      exact hEval
    · simp only [Polynomial.coeff_C,if_neg hi]
      exact V.zero_mem
  have hSubset : (↑q.coeffs : Set K) ⊆ V.toSubring := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Polynomial.mem_coeffs_iff.mp ha
    exact hCoefficientsQ i
  letI : IsFractionRing V.toSubring K := inferInstanceAs (IsFractionRing V K)
  letI : IsIntegrallyClosed V.toSubring := inferInstance
  have hIntegral : IsIntegral V.toSubring z := by
    refine ⟨q.toSubring V.toSubring hSubset,(Polynomial.monic_toSubring _ _ _).mpr hQ,?_⟩
    change Polynomial.eval₂ V.toSubring.subtype z (q.toSubring V.toSubring hSubset)=0
    rw [←Polynomial.eval_map,Polynomial.map_toSubring]
    simp only [q,Polynomial.eval_sub,Polynomial.eval_C,sub_self]
  obtain ⟨u,hu⟩ := IsIntegrallyClosed.isIntegral_iff.mp hIntegral
  rw [←hu]
  exact u.property
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main.CharacteristicFree
lemma approximate_monic_hahn_residue {K : Type} [Field K]
    (p : Polynomial K) (hp : p.Monic) (hDegree : 0<p.natDegree)
    (z : HahnSeries ℚ K) (hEval : 0<(Polynomial.eval₂ HahnSeries.C z p).orderTop) :
    0≤z.orderTop ∧ p.eval (z.coeff 0)=0 := by
  classical
  let V := nonnegativeHahnRing K
  let q := p.map (HahnSeries.C : K →+* HahnSeries ℚ K)
  have hCoefficients : ∀ i,q.coeff i∈V := by
    intro i
    change 0≤(q.coeff i).orderTop
    rw [Polynomial.coeff_map]
    exact HahnSeries.orderTop_single_le
  have hDegreeQ : 0<q.natDegree := by
    simpa only [q,Polynomial.natDegree_map] using hDegree
  have hEvalQ : q.eval z∈V := by
    change 0≤(q.eval z).orderTop
    rw [Polynomial.eval_map]
    exact le_of_lt hEval
  have hz : z∈V :=
    valuation_subring_mem_of_monic_eval_mem V q (hp.map _) hDegreeQ hCoefficients z hEvalQ
  refine ⟨hz,?_⟩
  let u : V := ⟨z,hz⟩
  let v : V := Polynomial.eval₂ (hahnConstantLift K) u p
  have hValue : v.val=Polynomial.eval₂ HahnSeries.C z p := by
    change V.subtype (Polynomial.eval₂ (hahnConstantLift K) u p)=_
    rw [Polynomial.hom_eval₂]
    rfl
  have hPos : 0<v.val.orderTop := by
    rw [hValue]
    exact hEval
  have hRes : hahnResidueHom K v=0 :=
    HahnSeries.coeff_eq_zero_of_lt_orderTop hPos
  have hComp : (hahnResidueHom K).comp (hahnConstantLift K)=RingHom.id K := by
    ext c
    exact hahnResidue_constant c
  have h := Polynomial.hom_eval₂ (p:=p) (f:=hahnConstantLift K) (g:=hahnResidueHom K) u
  rw [hComp] at h
  change hahnResidueHom K v=p.eval (z.coeff 0) at h
  exact h.symm.trans hRes
end APSCounting893.Main.CharacteristicFree
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main.CharacteristicFree
variable {K : Type} [Field K] [IsAlgClosed K]
lemma monic_parameter_specialization_proof {n : ℕ} (g : Polynomial K) (hg : g.Monic)
    (hDegreeG : 0 < g.natDegree) (y : Fin n → (HahnSeries ℚ K)) (j : Fin n)
    (p : MvPolynomial (Fin n) K) (D : ℕ) (hDegree : p.totalDegree ≤ D)
    (hG : 0 < (Polynomial.eval₂ HahnSeries.C (y j) g).orderTop)
    (hWeighted : ∀ i,0 <
      ((Polynomial.eval₂ HahnSeries.C (y j) g)*y i^(g.natDegree*D)).orderTop)
    (hValue : 0 < (MvPolynomial.eval₂ HahnSeries.C y p).orderTop) :
    g.eval ((y j).coeff 0)=0 ∧
      0 < (MvPolynomial.eval₂ HahnSeries.C
        (Function.update y j (HahnSeries.C ((y j).coeff 0))) p).orderTop := by
  obtain ⟨hIntegral,hRoot⟩ := approximate_monic_hahn_residue g hg hDegreeG (y j) hG
  refine ⟨hRoot,?_⟩
  exact suppressed_variable_specialization p y j ((y j).coeff 0)
    (Polynomial.eval₂ HahnSeries.C (y j) g) g.natDegree D hDegreeG hDegree
    (series_residue_distance_positive (y j) hIntegral)
    (monic_polynomial_order_le_residue_distance g hg (y j) hIntegral) hWeighted hValue
end APSCounting893.Main.CharacteristicFree
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main.CharacteristicFree
variable {K : Type} [Field K] [IsAlgClosed K]
lemma algebraic_parameter_specialization_proof {n : ℕ} (g : Polynomial K)
    (hDegreeG : 0 < g.natDegree) (y : Fin n → (HahnSeries ℚ K)) (j : Fin n)
    (p : MvPolynomial (Fin n) K) (D : ℕ) (hDegree : p.totalDegree ≤ D)
    (hG : 0 < (Polynomial.eval₂ HahnSeries.C (y j) g).orderTop)
    (hWeighted : ∀ i,0 <
      ((Polynomial.eval₂ HahnSeries.C (y j) g)*y i^(g.natDegree*D)).orderTop)
    (hValue : 0 < (MvPolynomial.eval₂ HahnSeries.C y p).orderTop) :
    g.eval ((y j).coeff 0)=0 ∧
      0 < (MvPolynomial.eval₂ HahnSeries.C
        (Function.update y j (HahnSeries.C ((y j).coeff 0))) p).orderTop := by
  have hg0 : g ≠ 0 := by
    intro h
    simpa only [h,Polynomial.natDegree_zero,Nat.lt_irrefl] using hDegreeG
  have hLeading : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
  let normalized := g*Polynomial.C (g.leadingCoeff⁻¹)
  have hMonic : normalized.Monic := Polynomial.monic_mul_leadingCoeff_inv hg0
  have hDegreeNormalized : normalized.natDegree=g.natDegree :=
    Polynomial.natDegree_mul_C (inv_ne_zero hLeading)
  have hConstant : (HahnSeries.C (g.leadingCoeff⁻¹) : (HahnSeries ℚ K)).orderTop=0 := by
    change (HahnSeries.single (0 : ℚ) (g.leadingCoeff⁻¹)).orderTop=0
    exact HahnSeries.orderTop_single (inv_ne_zero hLeading)
  have hEvalOrder (z : (HahnSeries ℚ K)) :
      (Polynomial.eval₂ HahnSeries.C z normalized).orderTop=
        (Polynomial.eval₂ HahnSeries.C z g).orderTop := by
    simp only [normalized,Polynomial.eval₂_mul,Polynomial.eval₂_C,
      HahnSeries.orderTop_mul,hConstant,add_zero]
  have hGNormalized : 0 < (Polynomial.eval₂ HahnSeries.C (y j) normalized).orderTop := by
    rw [hEvalOrder]
    exact hG
  have hWeightedNormalized : ∀ i,0 <
      ((Polynomial.eval₂ HahnSeries.C (y j) normalized)*y i^(normalized.natDegree*D)).orderTop := by
    intro i
    simpa only [HahnSeries.orderTop_mul,hEvalOrder,hDegreeNormalized] using hWeighted i
  obtain ⟨hRoot,hSpecialized⟩ := monic_parameter_specialization_proof normalized hMonic
    (by rw [hDegreeNormalized];exact hDegreeG) y j p D hDegree hGNormalized hWeightedNormalized hValue
  refine ⟨?_,hSpecialized⟩
  change Polynomial.eval ((y j).coeff 0) (g*Polynomial.C (g.leadingCoeff⁻¹))=0 at hRoot
  rw [Polynomial.eval_mul,Polynomial.eval_C] at hRoot
  exact (mul_eq_zero.mp hRoot).resolve_right (inv_ne_zero hLeading)
end APSCounting893.Main.CharacteristicFree
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main.CharacteristicFree
lemma hahn_witness_implies_origin_closure {K : Type} [Field K] [IsAlgClosed K]
    {n m : ℕ} (F : PolynomialMap K n m) (x : Fin n → HahnSeries ℚ K)
    (hValues : ∀ j,0<(MvPolynomial.eval₂ HahnSeries.C x (F j)).orderTop) :
    (0 : Affine K m)∈imageClosure F := by
  classical
  let V := nonnegativeHahnRing K
  let κ : K →+* HahnSeries ℚ K := HahnSeries.C
  let y : Fin m → V := fun j => ⟨MvPolynomial.eval₂ κ x (F j),le_of_lt (hValues j)⟩
  have hCoefficient : V.subtype.comp (hahnConstantLift K)=κ := by
    apply RingHom.ext
    intro c
    rfl
  have hResidueCoefficient : (hahnResidueHom K).comp (hahnConstantLift K)=RingHom.id K := by
    apply RingHom.ext
    intro c
    exact hahnResidue_constant c
  have hResidueY : (fun j => hahnResidueHom K (y j))=(0 : Fin m → K) := by
    funext j
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (hValues j)
  have hCriterion := origin_relations_descent (E:=K) F
  simp only [Algebra.algebraMap_self,MvPolynomial.map_id] at hCriterion
  apply hCriterion.mpr
  intro p hAnn
  have hActual := congrArg (MvPolynomial.eval₂Hom κ x) hAnn
  simp only [map_zero] at hActual
  have hSub := MvPolynomial.map_eval₂Hom
    (MvPolynomial.C : K →+* MvPolynomial (Fin n) K) F (MvPolynomial.eval₂Hom κ x) p
  simp only [MvPolynomial.eval₂Hom_comp_C] at hSub
  have hZero := hSub.symm.trans hActual
  have hValuationZero : MvPolynomial.eval₂Hom (hahnConstantLift K) y p=0 := by
    apply Subtype.val_injective
    change V.subtype (MvPolynomial.eval₂Hom (hahnConstantLift K) y p)=V.subtype 0
    rw [MvPolynomial.map_eval₂Hom,hCoefficient,map_zero]
    exact hZero
  have hResidue := congrArg (hahnResidueHom K) hValuationZero
  simp only [map_zero] at hResidue
  have hEvalResidue := MvPolynomial.map_eval₂Hom (hahnConstantLift K) y (hahnResidueHom K) p
  rw [hResidueCoefficient,hResidueY] at hEvalResidue
  exact hEvalResidue.symm.trans hResidue

lemma origin_closure_has_hahn_witness {K : Type} [Field K] [IsAlgClosed K]
    {n m : ℕ} (F : PolynomialMap K n m) (hAPS : (0 : Affine K m)∈imageClosure F) :
    ∃ x : Fin n → HahnSeries ℚ K,
      ∀ j,0<(MvPolynomial.eval₂ HahnSeries.C x (F j)).orderTop := by
  obtain ⟨ψ,v,ρ,hInjective,hBase,hOrder,hBaseOrder,hSurj,hValue,hPositive,hConstants⟩ :=
    algebraic_laurent_valuation_residue_model K
  let D : LaurentValuationData K := ⟨v,ρ,hBaseOrder,hSurj,hPositive,hConstants⟩
  obtain ⟨x,hx⟩ := (characteristic_free_valuative_aps K D n m F).1.mpr hAPS
  have hC : ψ.comp (LaurentValuationData.constantEmbedding K)=(HahnSeries.C : K →+* HahnSeries ℚ K) := by
    apply RingHom.ext
    intro c
    change ψ (algebraMap (LaurentSeries K) (AlgebraicLaurentField K) (HahnSeries.C c))=_
    rw [hBase]
    exact HahnSeries.embDomainRingHom_C
  refine ⟨fun i => ψ (x i),?_⟩
  intro j
  have hMap := MvPolynomial.map_eval₂Hom
    (LaurentValuationData.constantEmbedding K) x ψ (F j)
  rw [hC] at hMap
  have hVal := hx j
  change 0<v _ at hVal
  rw [hOrder] at hVal
  change 0<(ψ (MvPolynomial.eval₂Hom (LaurentValuationData.constantEmbedding K) x (F j))).orderTop at hVal
  rw [hMap] at hVal
  exact hVal
end APSCounting893.Main.CharacteristicFree
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma characteristic_free_weighted_parameter_specialization_proof
    (K : Type) [Field K] [IsAlgClosed K] {n m : ℕ}
    (F : PolynomialMap K n m) (g : Polynomial K) (j : Fin n) (D : ℕ)
    (hDegreeG : 0<g.natDegree) (hDegree : ∀ k,(F k).totalDegree≤D) :
    ((0 : Affine K (m+(1+n)))∈imageClosure (weightedParameterSystem F g j D)) ↔
      ∃ β : K,g.eval β=0 ∧
        (0 : Affine K m)∈imageClosure (specializeParameterMap F j β) := by
  classical
  constructor
  · intro hAPS
    obtain ⟨y,hValues⟩ := CharacteristicFree.origin_closure_has_hahn_witness
      (weightedParameterSystem F g j D) hAPS
    obtain ⟨hF,hG,hWeighted⟩ := (CharacteristicFree.weighted_parameter_evaluation F g j D y).mp hValues
    let β := (y j).coeff 0
    have hRoot : g.eval β=0 := by
      have h := CharacteristicFree.algebraic_parameter_specialization_proof g hDegreeG y j
        (0 : MvPolynomial (Fin n) K) D (by simp) hG hWeighted (by simp)
      exact h.1
    refine ⟨β,hRoot,?_⟩
    apply CharacteristicFree.hahn_witness_implies_origin_closure
      (specializeParameterMap F j β) y
    intro k
    rw [CharacteristicFree.specialize_parameter_hahn_evaluation]
    exact (CharacteristicFree.algebraic_parameter_specialization_proof g hDegreeG y j (F k) D
      (hDegree k) hG hWeighted (hF k)).2
  · rintro ⟨β,hRoot,hAPS⟩
    obtain ⟨y,hF⟩ := CharacteristicFree.origin_closure_has_hahn_witness
      (specializeParameterMap F j β) hAPS
    let y' := Function.update y j (HahnSeries.C β)
    apply CharacteristicFree.hahn_witness_implies_origin_closure (weightedParameterSystem F g j D) y'
    apply (CharacteristicFree.weighted_parameter_evaluation F g j D y').mpr
    have hGZero : Polynomial.eval₂ HahnSeries.C (y' j) g=0 := by
      simp only [y',Function.update_self,Polynomial.eval₂_at_apply,hRoot,map_zero]
    refine ⟨?_,?_,?_⟩
    · intro k
      have h := hF k
      rw [CharacteristicFree.specialize_parameter_hahn_evaluation] at h
      change 0<(MvPolynomial.eval₂ HahnSeries.C y' (F k)).orderTop
      exact h
    · rw [hGZero,HahnSeries.orderTop_zero]
      exact WithTop.coe_lt_top 0
    · intro i
      rw [hGZero,zero_mul,HahnSeries.orderTop_zero]
      exact WithTop.coe_lt_top 0
end APSCounting893.Main
end Component_9

open APSCounting893.Main
theorem solution
    (K : Type) [Field K] [IsAlgClosed K] {n m : ℕ}
    (F : PolynomialMap K n m) (g : Polynomial K) (j : Fin n) (D : ℕ)
    (hDegreeG : 0<g.natDegree) (hDegree : ∀ k,(F k).totalDegree≤D) :
    ((0 : Affine K (m+(1+n)))∈imageClosure (weightedParameterSystem F g j D)) ↔
      ∃ β : K,g.eval β=0 ∧
        (0 : Affine K m)∈imageClosure (specializeParameterMap F j β) := by
  exact APSCounting893.Main.characteristic_free_weighted_parameter_specialization_proof K F g j D hDegreeG hDegree
