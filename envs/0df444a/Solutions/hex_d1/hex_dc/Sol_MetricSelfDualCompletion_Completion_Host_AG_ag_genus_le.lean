-- Prove2me | solution 1 for MetricSelfDualCompletion.Completion.Host.AG.ag_genus_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:44:20.362131+00:00
-- url     : https://prove2.me/submissions/8dfc7056-2612-45e2-b490-d60a74e0ff99

import Mathlib
import Definitions.hex_6f.hex_81.Def_MetricSelfDualCompletion_Completion_Host_AGModel
import Definitions.hex_1b.hex_95.Def_QEC_Coding_AlgebraicGeometry_RiemannRoch_Genus
import Theorems.hex_31.hex_05.Thm_MetricSelfDualCompletion_Completion_Host_AG_ag_dx0_divisor_degree
import Theorems.hex_f0.hex_57.Thm_MetricSelfDualCompletion_Completion_Host_AG_ag_dx0_local_bound
import Theorems.hex_f2.hex_52.Thm_QEC_Coding_AlgebraicGeometry_FunctionFieldDifferential_differentialDivisor_apply
import Theorems.hex_47.hex_87.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_principalDivisor_degree_zero
import Theorems.hex_22.hex_6a.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_principalDivisor_apply
import Theorems.hex_62.hex_af.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_polarDivisor_chartVariable_degree_eq_finrank
import Theorems.hex_b7.hex_0c.Thm_QEC_Coding_AlgebraicGeometry_Divisor_degree_nonnegative
import Theorems.hex_34.hex_0c.Thm_QEC_Coding_AlgebraicGeometry_Divisor_degree_add
import Theorems.hex_26.hex_c6.Thm_QEC_Coding_AlgebraicGeometry_Divisor_degree_sub
import Theorems.hex_b9.hex_47.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_sourceField_finrank
import Theorems.hex_2e.hex_99.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_placeDivisor_degree
import Theorems.hex_5f.hex_ec.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_residueDegree_eq_finrank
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
theorem x_ne (h : ℕ) : algebraMap (RatFunc F256) (SourceField h) RatFunc.X ≠ 0 :=
  (map_ne_zero _).mpr RatFunc.X_ne_zero
def Px (h : ℕ) : Divisor (GlobalPlace F256 (SourceField h)) :=
  (-GlobalPlace.principalDivisor (k := F256) (F := SourceField h) (Units.mk0 _ (x_ne h))) ⊔ 0
theorem polar_apply (h : ℕ) (Q : GlobalPlace F256 (SourceField h)) :
    Px h Q = max (-Q.order (algebraMap (RatFunc F256) (SourceField h) RatFunc.X)) 0 := by
  simp only [Px, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply,
    GlobalPlace.principalDivisor_apply, Units.val_mk0]
theorem polar_deg (h : ℕ) :
    Divisor.degree (GlobalPlace.residueDegree (k := F256) (F := SourceField h)) (Px h) =
      (16 ^ h : ℕ) := by
  have key : ∀ [κ : Algebra F256 (SourceField h)],
      κ = @AffinePlace.constantAlgebra F256 (SourceField h) _ _
        (MetricSelfDualCompletion.Completion.Host.AG.agPolyAlgebra h) →
      Divisor.degree (GlobalPlace.residueDegree (k := F256) (F := SourceField h))
        ((-GlobalPlace.principalDivisor (k := F256) (F := SourceField h)
          (Units.mk0 _ (x_ne h))) ⊔ 0) = (16 ^ h : ℕ) := by
    intro κ hκ
    subst hκ
    have h1 := GlobalPlace.polarDivisor_chartVariable_degree_eq_finrank F256 (SourceField h)
    rw [sourceField_finrank] at h1
    have hx : GlobalPlace.chartVariable (k := F256) (F := SourceField h) ≠ 0 := x_ne h
    simp only [GlobalPlace.polarDivisor, dif_neg hx] at h1
    exact h1
  exact key (MetricSelfDualCompletion.Completion.Host.AG.agDirectConstant_eq h).symm
theorem residueDegree_pos (h : ℕ) (P : GlobalPlace F256 (SourceField h)) :
    0 < GlobalPlace.residueDegree (k := F256) (F := SourceField h) P := by
  letI : Algebra F256 (GlobalPlace.residueField P) := GlobalPlace.residueAlgebra P
  letI : FiniteDimensional F256 (GlobalPlace.residueField P) :=
    GlobalPlace.residueField_finiteDimensional P
  rw [GlobalPlace.residueDegree_eq_finrank P]
  exact Module.finrank_pos
theorem genus_bound (h : ℕ)
    [@IsFullConstantField F256 (SourceField h) _ _
      (@AffinePlace.constantAlgebra F256 (SourceField h) _ _ (MetricSelfDualCompletion.Completion.Host.AG.agPolyAlgebra h))] :
    GlobalPlace.functionFieldGenus F256 (SourceField h) ≤ 16 * 16 ^ h := by
  let Kd := differentialDivisor (k := F256) (F := SourceField h)
    (functionFieldDifferentialGenerator (k := F256) (F := SourceField h))
    functionFieldDifferentialGenerator_ne_zero
  have hdegK := MetricSelfDualCompletion.Completion.Host.AG.ag_dx0_divisor_degree h
  have hdegP := polar_deg h
  have hwne : algebraMap (RatFunc F256) (SourceField h) galoisBaseW ≠ 0 :=
    (map_ne_zero _).mpr w_ne_zero
  let Pw := GlobalPlace.principalDivisor (k := F256) (F := SourceField h) (Units.mk0 _ hwne)
  have hdegW : Divisor.degree (GlobalPlace.residueDegree (k := F256) (F := SourceField h)) Pw = 0 :=
    GlobalPlace.principalDivisor_degree_zero F256 (SourceField h) _
  obtain ⟨Qi, hQi⟩ : ∃ Qi : GlobalPlace F256 (SourceField h), Px h Qi ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hz : Px h = 0 := Finsupp.ext hcon
    rw [hz] at hdegP
    simp [Divisor.degree] at hdegP
    exact absurd hdegP.symm (pow_ne_zero _ (by norm_num))
  have hQineg : Qi.order (algebraMap (RatFunc F256) (SourceField h) RatFunc.X) < 0 := by
    rw [polar_apply h Qi] at hQi
    by_contra hc
    push_neg at hc
    exact hQi (max_eq_right (by linarith))
  let D := 2 • Pw + 32 • Px h - 2 • GlobalPlace.placeDivisor Qi - Kd
  have hDnn : Divisor.Nonnegative D := by
    intro Q
    have hpx := polar_apply h Q
    have hpw : Pw Q = Q.order (algebraMap (RatFunc F256) (SourceField h) galoisBaseW) :=
      GlobalPlace.principalDivisor_apply _ Q
    have hkd : Kd Q = differentialOrder Q
        (functionFieldDifferentialGenerator (k := F256) (F := SourceField h))
        functionFieldDifferentialGenerator_ne_zero :=
      differentialDivisor_apply _ _ Q
    have hDQ : D Q = 2 * Pw Q + 32 * Px h Q - 2 * GlobalPlace.placeDivisor Qi Q - Kd Q := by
      simp only [D, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
      push_cast
      ring
    rw [hDQ, hpx, hpw, hkd]
    rcases MetricSelfDualCompletion.Completion.Host.AG.ag_dx0_local_bound h Q with ⟨hx, hk⟩ | ⟨hx, hw, hk⟩
    · have hne : Qi ≠ Q := by
        rintro rfl
        linarith
      rw [GlobalPlace.placeDivisor_apply_of_ne Qi Q hne, max_eq_right (by linarith)]
      linarith
    · rw [hw, hk, max_eq_left (by linarith)]
      have hp : GlobalPlace.placeDivisor Qi Q ≤ 1 := by
        by_cases hq : Qi = Q
        · subst hq
          rw [GlobalPlace.placeDivisor_apply]
        · rw [GlobalPlace.placeDivisor_apply_of_ne Qi Q hq]
          norm_num
      linarith
  have hdegD := Divisor.degree_nonnegative (GlobalPlace.residueDegree (k := F256) (F := SourceField h)) D hDnn
  have hsplit : Divisor.degree (GlobalPlace.residueDegree (k := F256) (F := SourceField h)) D =
      2 * Divisor.degree (GlobalPlace.residueDegree (k := F256) (F := SourceField h)) Pw +
      32 * Divisor.degree (GlobalPlace.residueDegree (k := F256) (F := SourceField h)) (Px h) -
      2 * Divisor.degree (GlobalPlace.residueDegree (k := F256) (F := SourceField h))
        (GlobalPlace.placeDivisor Qi) -
      Divisor.degree (GlobalPlace.residueDegree (k := F256) (F := SourceField h)) Kd := by
    simp only [D, Divisor.degree, map_sub, map_add, map_nsmul, nsmul_eq_mul]
    push_cast
    ring
  rw [hsplit, hdegW, hdegP, GlobalPlace.placeDivisor_degree, hdegK] at hdegD
  have hr := residueDegree_pos h Qi
  have : (2 : ℤ) * (GlobalPlace.functionFieldGenus F256 (SourceField h) : ℤ) ≤ 32 * 16 ^ h := by
    push_cast at hdegD
    have : (1 : ℤ) ≤ (GlobalPlace.residueDegree (k := F256) (F := SourceField h) Qi : ℤ) := by
      exact_mod_cast hr
    linarith
  have h2 : (GlobalPlace.functionFieldGenus F256 (SourceField h) : ℤ) ≤ 16 * 16 ^ h := by linarith
  exact_mod_cast h2
end GenusProof
theorem solution (h : ℕ)
    [@IsFullConstantField F256 (SourceField h) _ _
      (@AffinePlace.constantAlgebra F256 (SourceField h) _ _ (MetricSelfDualCompletion.Completion.Host.AG.agPolyAlgebra h))] :
    GlobalPlace.functionFieldGenus F256 (SourceField h) ≤ 16 * 16 ^ h :=
  GenusProof.genus_bound h
