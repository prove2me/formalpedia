-- Prove2me | solution 1 for Formalism.L2.SG.Pf.rp_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:26:17.525376+00:00
-- url     : https://prove2.me/submissions/e20390a3-d3b7-4b4d-9ec9-67f9b262245c

import Mathlib
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_c5.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RegUnitary
import Theorems.hex_48.hex_3f.Thm_Formalism_L2_SG_Pf_rp_map
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open MeasureTheory Set Filter Topology NumberField
open scoped ENNReal InnerProductSpace symmDiff
open Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
  {μ : Measure G} {Γ : Subgroup G} {D : Set G}
variable {R : G → (Lp ℂ 2 (μ.restrict D) →L[ℂ] Lp ℂ 2 (μ.restrict D))}
namespace Formalism.L2.SG.Pf
theorem _root_.solution [μ.IsMulLeftInvariant] [Countable Γ] (h : rr_FD μ Γ D)
    (hR : rr_IsReg μ Γ D R) {g : G} (hg : RPres μ g) (hgi : RPres μ g⁻¹) (F : Lp ℂ 2 (μ.restrict D)) :
    ‖R g F‖ = ‖F‖ := by
  obtain ⟨hmeas, hmap⟩ := rp_map h hg hgi
  have h1 : eLpNorm ((R g F : Lp ℂ 2 (μ.restrict D)) : G → ℂ) 2 (μ.restrict D)
      = eLpNorm (F : G → ℂ) 2 (μ.restrict D) := by
    rw [eLpNorm_congr_ae (hR g F)]
    have hF : AEStronglyMeasurable (F : G → ℂ)
        (Measure.map (fun x => rr_rep (Γ : Set G) D (x * g)) (μ.restrict D)) := by
      rw [hmap]
      exact Lp.aestronglyMeasurable F
    have key : eLpNorm (F : G → ℂ) 2 (Measure.map (fun x => rr_rep (Γ : Set G) D (x * g)) (μ.restrict D))
        = eLpNorm ((F : G → ℂ) ∘ fun x => rr_rep (Γ : Set G) D (x * g)) 2 (μ.restrict D) :=
      eLpNorm_map_measure hF hmeas
    rw [hmap] at key
    exact key.symm
  rw [Lp.norm_def, Lp.norm_def, h1]
end Formalism.L2.SG.Pf
