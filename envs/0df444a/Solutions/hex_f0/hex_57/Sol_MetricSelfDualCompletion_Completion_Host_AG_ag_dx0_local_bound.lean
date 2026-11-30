-- Prove2me | solution 1 for MetricSelfDualCompletion.Completion.Host.AG.ag_dx0_local_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:44:20.3724+00:00
-- url     : https://prove2.me/submissions/9c812898-aa6d-48f4-9be6-c239ac675cb7

import Mathlib
import Definitions.hex_6f.hex_81.Def_MetricSelfDualCompletion_Completion_Host_AGModel
import Definitions.hex_1b.hex_95.Def_QEC_Coding_AlgebraicGeometry_RiemannRoch_Genus
import Theorems.hex_82.hex_52.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_sourceCoordinates_normalized
import Theorems.hex_ad.hex_e8.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_NormalizedRefinement_integralClosure_differentialGeneratorOrder
import Theorems.hex_17.hex_da.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_RegularRefinement_integralClosure_ramificationIdx_eq_one
import Theorems.hex_09.hex_4f.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_RegularRefinement_of_restrictScalars
import Theorems.hex_99.hex_21.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_embeddedSourceW_regularRefinement
import Theorems.hex_8d.hex_d8.Thm_QEC_Coding_AlgebraicGeometry_FunctionFieldDifferential_differentialGenerator_order_eq_of_order_eq
import Theorems.hex_b8.hex_9e.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_heightOne_valuationRing_order
import Theorems.hex_39.hex_87.Thm_QEC_Coding_AlgebraicGeometry_FunctionFieldDifferential_differentialGenerator_order_rationalEquiv
import Theorems.hex_8f.hex_4d.Thm_QEC_Coding_AlgebraicGeometry_Differential_differentialOrder_generator_rationalAdic
import Theorems.hex_28.hex_45.Thm_QEC_Coding_AlgebraicGeometry_Differential_differentialOrder_generator_rationalInfinity
import Theorems.hex_66.hex_a1.Thm_QEC_Coding_AlgebraicGeometry_heightOnePlace_order_algebraMap
import Theorems.hex_ed.hex_92.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_rationalPlaceEquiv_apply_none
import Theorems.hex_dc.hex_b9.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_rationalPlaceEquiv_apply_some
import Theorems.hex_c7.hex_4d.Thm_QEC_Coding_AlgebraicGeometry_RationalBaseInfinityCancellation_rationalInfinity_order_eq_neg_intDegree
import Theorems.hex_4c.hex_c6.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_coe_rationalAdicPolynomialToValuationRing
import Theorems.hex_c7.hex_44.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_comapAlgEquiv_order
set_option autoImplicit false
open IntermediateField
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
open QEC.Coding.AlgebraicGeometry.FunctionFieldDifferential
open scoped QEC.Coding.AlgebraicGeometry.AmbientPlaceModels
noncomputable section
attribute [local instance 2500] Algebra.toSMul Algebra.toModule
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
namespace GenusProof
abbrev W (h : ℕ) : IntermediateField F256 (SourceField h) := F256⟮sourceCoordinates h 0⟯
theorem algebraMap_mem_W (h : ℕ) (r : RatFunc F256) :
    algebraMap (RatFunc F256) (SourceField h) r ∈ W h := by
  let j := IsScalarTower.toAlgHom F256 (RatFunc F256) (SourceField h)
  have hK : j.fieldRange = W h := by
    show j.fieldRange = F256⟮sourceCoordinates h 0⟯
    rw [sourceCoordinates_zero]
    change j.fieldRange = F256⟮j RatFunc.X⟯
    rw [AlgHom.fieldRange_eq_map, ← RatFunc.adjoin_X,
      IntermediateField.adjoin_map, Set.image_singleton]
  rw [← hK]
  exact ⟨r, rfl⟩
def zMap (h : ℕ) : RatFunc F256 →ₐ[F256] W h :=
  (IsScalarTower.toAlgHom F256 (RatFunc F256) (SourceField h)).codRestrict (W h).toSubalgebra
    (fun r => algebraMap_mem_W h r)
local instance wAlg (h : ℕ) : Algebra (RatFunc F256) (W h) := (zMap h).toRingHom.toAlgebra
local instance wConstTower (h : ℕ) : IsScalarTower F256 (RatFunc F256) (W h) :=
  IsScalarTower.of_algebraMap_eq' (by
    apply RingHom.ext
    intro c
    apply Subtype.ext
    exact IsScalarTower.algebraMap_apply F256 (RatFunc F256) (SourceField h) c)
local instance wAmbTower (h : ℕ) : IsScalarTower (RatFunc F256) (W h) (SourceField h) :=
  IsScalarTower.of_algebraMap_eq' rfl
local instance wFinite (h : ℕ) : FiniteDimensional (RatFunc F256) (W h) :=
  FiniteDimensional.left (RatFunc F256) (W h) (SourceField h)
local instance wSep (h : ℕ) : Algebra.IsSeparable (RatFunc F256) (W h) :=
  Algebra.isSeparable_tower_bot_of_isSeparable (RatFunc F256) (W h) (SourceField h)
theorem zMap_bijective (h : ℕ) : Function.Bijective (zMap h) := by
  refine ⟨(zMap h).toRingHom.injective, ?_⟩
  rintro ⟨y, hy⟩
  have hK : (IsScalarTower.toAlgHom F256 (RatFunc F256) (SourceField h)).fieldRange = W h := by
    show _ = F256⟮sourceCoordinates h 0⟯
    rw [sourceCoordinates_zero]
    change (IsScalarTower.toAlgHom F256 (RatFunc F256) (SourceField h)).fieldRange =
      F256⟮(IsScalarTower.toAlgHom F256 (RatFunc F256) (SourceField h)) RatFunc.X⟯
    rw [AlgHom.fieldRange_eq_map, ← RatFunc.adjoin_X,
      IntermediateField.adjoin_map, Set.image_singleton]
  rw [← hK] at hy
  obtain ⟨r, rfl⟩ := hy
  exact ⟨r, rfl⟩
def zEquiv (h : ℕ) : RatFunc F256 ≃ₐ[F256] W h := AlgEquiv.ofBijective (zMap h) (zMap_bijective h)
theorem zEquiv_apply (h : ℕ) (r : RatFunc F256) : zEquiv h r = algebraMap (RatFunc F256) (W h) r := rfl
section Base
variable (h : ℕ) (Q : GlobalPlace F256 (SourceField h))
def eIdx : ℕ :=
  ((AmbientPlaceModels.prime (W h) Q).under (AmbientPlaceModels.baseRing (W h) Q)).asIdeal.ramificationIdx'
    (AmbientPlaceModels.prime (W h) Q).asIdeal
theorem primeOrd :
    (heightOnePlace (k := F256) (K := SourceField h) (AmbientPlaceModels.prime (W h) Q)).order =
      Q.order :=
  (Classical.choose_spec (AmbientPlaceModels.exists_prime (W h) Q)).2
theorem normRef : NormalizedRefinement (AmbientPlaceModels.baseRing (W h) Q) (W h) (SourceField h)
    (AmbientPlaceModels.prime (W h) Q) ⊥ ⊤ := by
  obtain ⟨hle, hr⟩ := sourceCoordinates_normalized h Q
  rw [IntermediateField.extendScalars_top] at hr
  exact hr
theorem order_formula :
    differentialOrder Q (functionFieldDifferentialGenerator (k := F256) (F := SourceField h))
      functionFieldDifferentialGenerator_ne_zero =
    (eIdx h Q : ℤ) * differentialOrder (Q.restrict (F := W h))
      (functionFieldDifferentialGenerator (k := F256) (F := W h))
      functionFieldDifferentialGenerator_ne_zero + 2 * ((eIdx h Q : ℤ) - 1) := by
  have h1 := NormalizedRefinement.integralClosure_differentialGeneratorOrder
    (AmbientPlaceModels.baseRing (W h) Q) (W h) (SourceField h)
    (AmbientPlaceModels.prime (W h) Q) (normRef h Q)
  have hg := differentialGenerator_order_eq_of_order_eq
    (heightOnePlace (k := F256) (K := SourceField h) (AmbientPlaceModels.prime (W h) Q)) Q
    (primeOrd h Q)
  have hb := differentialGenerator_order_eq_of_order_eq
    (heightOnePlace (k := F256) (K := W h)
      ((AmbientPlaceModels.prime (W h) Q).under (AmbientPlaceModels.baseRing (W h) Q)))
    (Q.restrict (F := W h))
    (GlobalPlace.heightOne_valuationRing_order (Q.restrict (F := W h))
      ((AmbientPlaceModels.prime (W h) Q).under (AmbientPlaceModels.baseRing (W h) Q)))
  rw [← hg, h1, hb]
  rfl
theorem order_scale (y : W h) (hy : y ≠ 0) :
    Q.order (algebraMap (W h) (SourceField h) y) =
      (eIdx h Q : ℤ) * (Q.restrict (F := W h)).order y := by
  let _ : (AmbientPlaceModels.prime (W h) Q).asIdeal.LiesOver
      ((AmbientPlaceModels.prime (W h) Q).under (AmbientPlaceModels.baseRing (W h) Q)).asIdeal :=
    ⟨rfl⟩
  have h1 := heightOnePlace_order_algebraMap (k := F256) (K := W h) (L := SourceField h)
    ((AmbientPlaceModels.prime (W h) Q).under (AmbientPlaceModels.baseRing (W h) Q))
    (AmbientPlaceModels.prime (W h) Q) y hy
  have h2 := congrFun (primeOrd h Q) (algebraMap (W h) (SourceField h) y)
  have h3 := congrFun (GlobalPlace.heightOne_valuationRing_order (Q.restrict (F := W h))
      ((AmbientPlaceModels.prime (W h) Q).under (AmbientPlaceModels.baseRing (W h) Q))) y
  rw [← h2, h1]
  exact congrArg (fun t => (eIdx h Q : ℤ) * t) h3
theorem w_ne_zero : galoisBaseW ≠ 0 := by
  unfold galoisBaseW
  have : (RatFunc.X : RatFunc F256) ^ 16 + RatFunc.X = RatFunc.X * (RatFunc.X ^ 15 + 1) := by ring
  rw [this]
  refine mul_ne_zero RatFunc.X_ne_zero ?_
  intro h0
  have h1 : (RatFunc.X : RatFunc F256) ^ 15 + 1 =
      algebraMap (Polynomial F256) (RatFunc F256) (Polynomial.X ^ 15 + 1) := by
    simp [RatFunc.algebraMap_X]
  rw [h1, map_eq_zero_iff _ (IsFractionRing.injective (Polynomial F256) (RatFunc F256))] at h0
  have h2 := congrArg (Polynomial.coeff · 0) h0
  simp at h2
theorem e_eq_one
    (hw : Q.order (algebraMap (RatFunc F256) (SourceField h) galoisBaseW) = 0) : eIdx h Q = 1 := by
  let H := AmbientPlaceModels.prime (W h) Q
  let R := heightOnePlace (k := F256) (K := SourceField h) H
  have hne : algebraMap (RatFunc F256) (SourceField h) galoisBaseW ≠ 0 :=
    (map_ne_zero _).mpr (w_ne_zero)
  have hRo : R.order (algebraMap (RatFunc F256) (SourceField h) galoisBaseW) = 0 := by
    have h2 := congrFun (primeOrd h Q)
      (algebraMap (RatFunc F256) (SourceField h) galoisBaseW)
    exact h2.trans hw
  have hv : R.valuation ((AlgHom.id F256 (SourceField h))
      (algebraMap (RatFunc F256) (SourceField h) galoisBaseW)) = 1 := by
    have hlog : WithZero.log (R.valuation (algebraMap (RatFunc F256) (SourceField h) galoisBaseW)) = 0 := by
      change -WithZero.log (R.valuation (algebraMap (RatFunc F256) (SourceField h) galoisBaseW)) = 0 at hRo
      omega
    have hn := R.valuation.ne_zero_iff.mpr hne
    change R.valuation (algebraMap (RatFunc F256) (SourceField h) galoisBaseW) = 1
    rw [← WithZero.exp_log hn, hlog]
    simp
  have h1 := embeddedSourceW_regularRefinement h (AlgHom.id F256 (SourceField h)) R (W h)
    (algebraMap_mem_W h _) hv
  have htop : W h ⊔ (AlgHom.id F256 (SourceField h)).fieldRange = ⊤ :=
    top_unique (fun x _ => le_sup_right (a := W h) (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩))
  rw [htop] at h1
  have h2 : RegularRefinement R ((⊥ : IntermediateField (W h) (SourceField h)).restrictScalars F256)
      ((⊤ : IntermediateField (W h) (SourceField h)).restrictScalars F256) := by
    rw [IntermediateField.restrictScalars_bot_eq_self, IntermediateField.restrictScalars_top]
    exact h1
  exact RegularRefinement.integralClosure_ramificationIdx_eq_one
    (AmbientPlaceModels.baseRing (W h) Q) (W h) (SourceField h) H
    (RegularRefinement.of_restrictScalars R h2)
def ratP : GlobalPlace F256 (RatFunc F256) :=
  GlobalPlace.comapAlgEquiv (zEquiv h) (Q.restrict (F := W h))
theorem order_rat (r : RatFunc F256) (hr : r ≠ 0) :
    Q.order (algebraMap (RatFunc F256) (SourceField h) r) = (eIdx h Q : ℤ) * (ratP h Q).order r := by
  have h1 := order_scale h Q (zEquiv h r) ((map_ne_zero _).mpr hr)
  rw [ratP, GlobalPlace.comapAlgEquiv_order]
  exact h1
theorem base_dorder :
    differentialOrder (Q.restrict (F := W h))
      (functionFieldDifferentialGenerator (k := F256) (F := W h))
      functionFieldDifferentialGenerator_ne_zero =
    differentialOrder (ratP h Q)
      (functionFieldDifferentialGenerator (k := F256) (F := RatFunc F256))
      functionFieldDifferentialGenerator_ne_zero := by
  obtain ⟨_, hd⟩ := differentialGenerator_order_rationalEquiv (zEquiv h) (Q.restrict (F := W h))
    (ratP h Q) (fun f => (GlobalPlace.comapAlgEquiv_order _ _ f).symm)
  rw [hd]
  have h1 : functionFieldDerivation (k := F256) (F := W h) (zEquiv h RatFunc.X) = 1 := by
    rw [zEquiv_apply]
    exact functionFieldDerivation_apply_X
  rw [h1]
  have : (Q.restrict (F := W h)).order 1 = 0 := by simp [GlobalPlace.order]
  rw [this, sub_zero]
end Base
theorem adic_poly_nonneg (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F256))
    (b : Polynomial F256) (hb : b ≠ 0) :
    0 ≤ (GlobalPlace.rationalAdic p).order (algebraMap (Polynomial F256) (RatFunc F256) b) := by
  have hmem : algebraMap (Polynomial F256) (RatFunc F256) b ∈
      (GlobalPlace.rationalAdic p).valuationRing := by
    rw [← GlobalPlace.coe_rationalAdicPolynomialToValuationRing p b]
    exact SetLike.coe_mem _
  have hne : algebraMap (Polynomial F256) (RatFunc F256) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial F256) (RatFunc F256))).mpr hb
  exact (GlobalPlace.regularAt_iff_order_nonnegative _ hne).mp
    ((GlobalPlace.regularAt_iff_mem_valuationRing _ _).mpr hmem)
theorem w_poly : galoisBaseW = algebraMap (Polynomial F256) (RatFunc F256)
    (Polynomial.X ^ 16 + Polynomial.X) := by
  unfold galoisBaseW
  simp [RatFunc.algebraMap_X]
theorem rat_class (R : GlobalPlace F256 (RatFunc F256)) :
    (0 ≤ R.order RatFunc.X ∧ 0 ≤ R.order galoisBaseW ∧
      differentialOrder R (functionFieldDifferentialGenerator (k := F256) (F := RatFunc F256))
        functionFieldDifferentialGenerator_ne_zero = 0) ∨
    (R.order RatFunc.X = -1 ∧ R.order galoisBaseW = -16 ∧
      differentialOrder R (functionFieldDifferentialGenerator (k := F256) (F := RatFunc F256))
        functionFieldDifferentialGenerator_ne_zero = -2) := by
  obtain ⟨p, rfl⟩ := (GlobalPlace.rationalPlaceEquiv (k := F256)).surjective R
  cases p with
  | none =>
    right
    rw [GlobalPlace.rationalPlaceEquiv_apply_none]
    refine ⟨?_, ?_, Differential.differentialOrder_generator_rationalInfinity⟩
    · rw [RationalBaseInfinityCancellation.rationalInfinity_order_eq_neg_intDegree F256 RatFunc.X
        RatFunc.X_ne_zero, RatFunc.intDegree_X]
    · rw [RationalBaseInfinityCancellation.rationalInfinity_order_eq_neg_intDegree F256 _
        w_ne_zero, w_poly, RatFunc.intDegree_polynomial]
      have : (Polynomial.X ^ 16 + Polynomial.X : Polynomial F256).natDegree = 16 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
      rw [this]
      norm_num
  | some p =>
    left
    rw [GlobalPlace.rationalPlaceEquiv_apply_some]
    refine ⟨?_, ?_, Differential.differentialOrder_generator_rationalAdic p⟩
    · rw [← RatFunc.algebraMap_X]
      exact adic_poly_nonneg p _ Polynomial.X_ne_zero
    · rw [w_poly]
      refine adic_poly_nonneg p _ ?_
      intro h0
      have h2 := congrArg (Polynomial.coeff · 1) h0
      simp at h2
end GenusProof
namespace GenusProof
theorem local_bound (h : ℕ) (Q : GlobalPlace F256 (SourceField h)) :
    (0 ≤ Q.order (algebraMap (RatFunc F256) (SourceField h) RatFunc.X) ∧
      differentialOrder Q (functionFieldDifferentialGenerator (k := F256) (F := SourceField h))
        functionFieldDifferentialGenerator_ne_zero ≤
        2 * Q.order (algebraMap (RatFunc F256) (SourceField h) galoisBaseW)) ∨
    (Q.order (algebraMap (RatFunc F256) (SourceField h) RatFunc.X) ≤ 0 ∧
      Q.order (algebraMap (RatFunc F256) (SourceField h) galoisBaseW) =
        16 * Q.order (algebraMap (RatFunc F256) (SourceField h) RatFunc.X) ∧
      differentialOrder Q (functionFieldDifferentialGenerator (k := F256) (F := SourceField h))
        functionFieldDifferentialGenerator_ne_zero = -2) := by
  have hK := order_formula h Q
  rw [base_dorder] at hK
  have hx := order_rat h Q RatFunc.X RatFunc.X_ne_zero
  have hw := order_rat h Q galoisBaseW w_ne_zero
  have he0 : (0 : ℤ) ≤ (eIdx h Q : ℤ) := Nat.cast_nonneg _
  rcases rat_class (ratP h Q) with ⟨hX, hW, hd⟩ | ⟨hX, hW, hd⟩
  · left
    rw [hd] at hK
    refine ⟨by rw [hx]; exact mul_nonneg he0 hX, ?_⟩
    rcases eq_or_lt_of_le hW with h0 | hpos
    · have h1 : eIdx h Q = 1 := e_eq_one h Q (by rw [hw, ← h0, mul_zero])
      rw [hK, hw, h1, ← h0]
      norm_num
    · rw [hK, hw]
      nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ (ratP h Q).order galoisBaseW by omega) he0]
  · right
    rw [hd] at hK
    refine ⟨by rw [hx, hX]; linarith, by rw [hw, hx, hW, hX]; ring, by rw [hK]; ring⟩
end GenusProof
theorem solution (h : ℕ) (Q : GlobalPlace F256 (SourceField h)) :
    (0 ≤ Q.order (algebraMap (RatFunc F256) (SourceField h) RatFunc.X) ∧
      differentialOrder Q (functionFieldDifferentialGenerator (k := F256) (F := SourceField h))
        functionFieldDifferentialGenerator_ne_zero ≤
        2 * Q.order (algebraMap (RatFunc F256) (SourceField h) galoisBaseW)) ∨
    (Q.order (algebraMap (RatFunc F256) (SourceField h) RatFunc.X) ≤ 0 ∧
      Q.order (algebraMap (RatFunc F256) (SourceField h) galoisBaseW) =
        16 * Q.order (algebraMap (RatFunc F256) (SourceField h) RatFunc.X) ∧
      differentialOrder Q (functionFieldDifferentialGenerator (k := F256) (F := SourceField h))
        functionFieldDifferentialGenerator_ne_zero = -2) :=
  GenusProof.local_bound h Q
