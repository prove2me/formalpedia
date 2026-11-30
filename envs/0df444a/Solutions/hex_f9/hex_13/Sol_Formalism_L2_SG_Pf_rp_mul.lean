-- Prove2me | solution 1 for Formalism.L2.SG.Pf.rp_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:26:16.61413+00:00
-- url     : https://prove2.me/submissions/829f5f74-81f4-42b4-9b1e-4c4d10fc798c

import Mathlib
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_c5.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RegUnitary
import Theorems.hex_48.hex_3f.Thm_Formalism_L2_SG_Pf_rp_map
import Theorems.hex_13.hex_2a.Thm_Formalism_L2_SG_Pf_rp_rep_comp
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
    (hR : rr_IsReg μ Γ D R) {g k : G} (hg : RPres μ g) (hgi : RPres μ g⁻¹) (hgk : RPres μ (g * k)) :
    R (g * k) = R g ∘L R k := by
  obtain ⟨hmeas, hmap⟩ := rp_map h hg hgi
  ext1 F
  apply Lp.ext
  have e1 := hR (g * k) F
  have e2 := hR g (R k F)
  have e3 : ∀ᵐ x ∂(μ.restrict D), ((R k F : Lp ℂ 2 (μ.restrict D)) : G → ℂ) (rr_rep (Γ : Set G) D (x * g))
      = (F : G → ℂ) (rr_rep (Γ : Set G) D (rr_rep (Γ : Set G) D (x * g) * k)) :=
    ae_of_ae_map (p := fun y => ((R k F : Lp ℂ 2 (μ.restrict D)) : G → ℂ) y
      = (F : G → ℂ) (rr_rep (Γ : Set G) D (y * k))) hmeas (by rw [hmap]; exact hR k F)
  have e4 : ∀ᵐ x ∂(μ.restrict D), rr_rep (Γ : Set G) D (rr_rep (Γ : Set G) D (x * g) * k)
      = rr_rep (Γ : Set G) D (x * (g * k)) :=
    ae_restrict_of_ae (rp_rep_comp h g k hgk)
  filter_upwards [e1, e2, e3, e4] with x h1 h2 h3 h4
  rw [ContinuousLinearMap.comp_apply, h2, h3, h4, h1]
end Formalism.L2.SG.Pf
