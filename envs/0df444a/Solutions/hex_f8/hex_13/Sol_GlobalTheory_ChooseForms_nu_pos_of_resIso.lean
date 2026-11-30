-- Prove2me | solution 1 for GlobalTheory.ChooseForms.nu_pos_of_resIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:45:25.137807+00:00
-- url     : https://prove2.me/submissions/43dea538-b17e-48e5-a083-f0f199afd6dd

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_d5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlternatingFormLeftCorankLeOneStatement
import Definitions.hex_11.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemilinearCoefficientMapCocycles
import Definitions.hex_89.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_ExistsCycZPowNeOne
import Definitions.hex_05.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsElementsSelmerFormsSmallCorank
import Theorems.hex_d7.hex_f8.Thm_GlobalTheory_ChooseForms_isCj_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_4e.Thm_Formalism_MainNotions_BlochKatoReduction_Gen_Tgl_coe
import Theorems.hex_62.hex_82.Thm_UpperTheory_KStar_nu_pos_of_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel
open GlobalTheory GlobalTheory.ChooseForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (bkP : BKPh X)
  (i : X.Tw) (s : X.Sig i)
open GlobalTheory.TwistDet
variable (K : Type) [Field K] [Algebra (X.O0 i) K] [TopologicalSpace K] [DiscreteTopology K]
omit [TopologicalSpace K] [DiscreteTopology K]
namespace GlobalTheory.ChooseForms
theorem _root_.solution (hsd : SelfDual i s) (h : ResIso i s K) : 0 < nu X i := by
  obtain ⟨A₀, hA₀⟩ := hsd
  obtain ⟨A, hu, hA⟩ := h
  refine UpperTheory.KStar.nu_pos_of_res X i K fun g => ?_
  have hc : IsCj X g (cConj X g) := isCj_iff.2 rfl
  have hT : IsUnit (Tmat i s g).det := by
    rw [← Tgl_coe, ← Matrix.isUnit_iff_isUnit_det]
    exact Units.isUnit _
  have e0 : (Tdual i s (cConj X g)).det =
      ((eps0 X i g : (X.O0 i)ˣ) : X.O0 i) ^ (D.R.t * D.R.r) * (Tmat i s g).det := by
    rw [hA₀ g _ hc, Matrix.det_mul_comm, ← mul_assoc, Units.inv_mul, one_mul, Matrix.det_smul, Fintype.card_fin, ← pow_mul]
  have e1 := congrArg Matrix.det (hA g _ hc)
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm A.det,
    mul_left_inj' ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero,
    ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_det, e0, map_mul, map_pow] at e1
  exact (mul_eq_right₀ (hT.map (algebraMap (X.O0 i) K)).ne_zero).1 e1
end GlobalTheory.ChooseForms
