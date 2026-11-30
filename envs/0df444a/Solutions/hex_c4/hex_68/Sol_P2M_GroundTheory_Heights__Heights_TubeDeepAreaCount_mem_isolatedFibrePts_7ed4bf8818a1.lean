-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_mem_isolatedFibrePts_7ed4bf8818a1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:21:40.987333+00:00
-- url     : https://prove2.me/submissions/54d9c45e-3a44-4e8e-b0b6-9469ce9b523b

import Mathlib
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_74.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StTubeDeepAreaCount
import Definitions.hex_de.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StIsolatedPointsCount
import Definitions.hex_51.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetAreaCompare
import Definitions.hex_2a.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaMultiplicityWeight
import Definitions.hex_68.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PTubeDeepAreaCount
import Theorems.hex_bc.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_differentiableOn_deepMap_cf3963c3aee3
import Theorems.hex_b3.hex_33.Thm_P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_eval_phiPoly_iff_425261674644
import Theorems.hex_8a.hex_1c.Thm_ReciprocityTheory_AnForm_Osgood_osgood


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.TubeDeepAreaCount
variable {n d : ℕ}
namespace GroundTheory.Heights₂.Heights.TubeDeepAreaCount
theorem _root_.solution {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin (d + 1)) (Fin n) ℂ}
    (P : MvPolynomial (Fin (d + 1)) ℂ) (I : Fin d → Fin n) {x : Fin n → ℂ}
    {s : (Fin (d + 1) → ℂ) → Fin n → ℂ} (hsh : IsSheetAt J A x s)
    (hdet : deepJacDet P s I (A *ᵥ x) ≠ 0) :
    x ∈ isolatedFibrePts J (phiPoly A P I) (deepMap P s I (A *ᵥ x)) := by
  obtain ⟨U, hU, hxU, hsd, hsx, hsec, V, hV, hVs⟩ := hsh
  have hFa : AnalyticAt ℂ (deepMap P s I) (A *ᵥ x) :=
    AnalyticAt.pi fun i => ReciprocityTheory.AnForm.Osgood.osgood (d + 1) U (fun w => deepMap P s I w i) hU
      (differentiableOn_pi.1 (differentiableOn_deepMap P I hsd) i) (A *ᵥ x) hxU
  have hdet' : (fderiv ℂ (deepMap P s I) (A *ᵥ x)).det ≠ 0 := hdet
  have hL : HasStrictFDerivAt (deepMap P s I)
      (((fderiv ℂ (deepMap P s I) (A *ᵥ x)).toContinuousLinearEquivOfDetNeZero hdet' :
        (Fin (d + 1) → ℂ) ≃L[ℂ] (Fin (d + 1) → ℂ)) : (Fin (d + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ))
      (A *ᵥ x) := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hFa.hasStrictFDerivAt
  have hye := hL.mem_toOpenPartialHomeomorph_source
  have hAc : Continuous fun z : Fin n → ℂ => A *ᵥ z := by fun_prop
  have hmap : ∀ w ∈ U, deepMap P s I w = vecCons (eval (A *ᵥ s w) P) (fun i => s w (I i)) := by
    intro w hw
    rw [(hsec w hw).1]
    rfl
  refine ⟨?_, (eval_phiPoly_iff A P I x _).2 ?_,
    V ∩ (fun z => A *ᵥ z) ⁻¹' ((hL.toOpenPartialHomeomorph (deepMap P s I)).source ∩ U), ?_, ?_⟩
  · rw [← hsx]
    exact (hsec _ hxU).2
  · rw [hmap _ hxU, hsx]
  · exact Filter.inter_mem hV
      ((((hL.toOpenPartialHomeomorph (deepMap P s I)).open_source.inter hU).preimage hAc).mem_nhds ⟨hye, hxU⟩)
  · rintro x' ⟨hx'Z, hx'V, hx'e, hx'U⟩ hx'
    have hx's : x' = s (A *ᵥ x') := hVs x' ⟨hx'Z, hx'V⟩ hx'U
    have hFeq : deepMap P s I (A *ᵥ x') = deepMap P s I (A *ᵥ x) := by
      calc deepMap P s I (A *ᵥ x') = vecCons (eval (A *ᵥ x') P) (fun i => x' (I i)) := by
            rw [hmap _ hx'U, ← hx's]
        _ = deepMap P s I (A *ᵥ x) := (eval_phiPoly_iff A P I x' _).1 hx'
    have hAx : A *ᵥ x' = A *ᵥ x :=
      (hL.toOpenPartialHomeomorph (deepMap P s I)).injOn hx'e hye (by simpa using hFeq)
    calc x' = s (A *ᵥ x') := hx's
      _ = s (A *ᵥ x) := by rw [hAx]
      _ = x := hsx
end GroundTheory.Heights₂.Heights.TubeDeepAreaCount
