-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.KF.psUnitE_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:38:47.219528+00:00
-- url     : https://prove2.me/submissions/3822beca-591a-438c-b17f-364cb6e615d9

import Mathlib
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_70.hex_b2.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_mul
import Theorems.hex_84.hex_4c.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.KF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL Formalism.MainNotions.UnusedSlot80.ToolsR Formalism.MainNotions.WachCoordinates
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
namespace Formalism.MainNotions.UnusedSlot80.KF
theorem _root_.solution [NeZero n] (W : LocWach PD LL O v n) (hR : RingP W) (hT : ToolsAlg W) : PsUnitE W := by
  intro s
  obtain ⟨-, h2, -, -⟩ := hT
  obtain ⟨u, P, hu, hm, hdeg, hdiv, hpS⟩ := h2 s
  obtain ⟨-, -, ⟨w, hw⟩, -⟩ := hR
  have hb : IsUnit (algebraMap (LetA O n) W.EE W.π₀) := by
    rw [hw, map_mul, map_pow]
    exact (w.isUnit.map _).mul (W.EE_π.pow _)
  show IsUnit (algebraMap (LetA O n) W.EE (pS W s))
  rw [hpS, map_mul, ← Polynomial.aeval_algebraMap_apply]
  refine (hu.map _).mul ?_
  obtain ⟨ub, hub⟩ := hb
  rw [← hub, Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul]
  haveI := W.EE_complete
  have hz : (∑ i ∈ Finset.range P.natDegree, P.coeff i • (ub : W.EE) ^ i) ∈
      Ideal.span {((PD.p : ℕ) : W.EE)} := by
    refine Ideal.sum_mem _ (fun i hi => ?_)
    obtain ⟨d, hd⟩ := hdiv i (by rw [← hdeg]; exact Finset.mem_range.mp hi)
    rw [Ideal.mem_span_singleton, hd, Algebra.smul_def, map_mul, map_natCast, mul_assoc]
    exact dvd_mul_right _ _
  have hj := IsAdicComplete.le_jacobson_bot (I := Ideal.span {((PD.p : ℕ) : W.EE)}) hz
  rw [Ideal.mem_jacobson_bot] at hj
  have hN : ((ub : W.EE) * (↑ub⁻¹ : W.EE)) ^ P.natDegree = 1 := by
    rw [Units.mul_inv, one_pow]
  have key : (∑ i ∈ Finset.range P.natDegree, P.coeff i • (ub : W.EE) ^ i) + (ub : W.EE) ^ P.natDegree
      = (ub : W.EE) ^ P.natDegree * ((∑ i ∈ Finset.range P.natDegree, P.coeff i • (ub : W.EE) ^ i) *
        (↑ub⁻¹ : W.EE) ^ P.natDegree + 1) := by
    linear_combination (-(∑ i ∈ Finset.range P.natDegree, P.coeff i • (ub : W.EE) ^ i)) * hN
  rw [key]
  exact (ub.isUnit.pow _).mul (hj _)
end Formalism.MainNotions.UnusedSlot80.KF
