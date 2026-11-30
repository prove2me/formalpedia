-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ProdExChart.chartExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:19:24.860708+00:00
-- url     : https://prove2.me/submissions/8256a8dc-c675-4612-af73-65b1c71db53f

import Mathlib
import Definitions.hex_1e.hex_e7.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGap
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_95.hex_20.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_IwaCore
import Definitions.hex_48.hex_b7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ChartExistence
import Theorems.hex_0d.hex_11.Thm_GlobalTheory_CompanionTheory_ProdExChart_smooth_coeffs
import Theorems.hex_10.hex_37.Thm_GlobalTheory_CompanionTheory_ProdExChart_lie_conj
import Theorems.hex_b1.hex_ca.Thm_GlobalTheory_CompanionTheory_ProdExChart_contDiff_conj
import Theorems.hex_78.hex_72.Thm_GlobalTheory_CompanionTheory_ProdExChart_prodEx_mem
import Theorems.hex_38.hex_41.Thm_GlobalTheory_CompanionTheory_ProdExChart_contDiff_prodEx
import Theorems.hex_92.hex_98.Thm_GlobalTheory_CompanionTheory_ProdExChart_exists_fields

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants CompanionTheory.D.Upq.Sm CompanionTheory.Bmu
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ProdExChart
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.ProdExChart
theorem _root_.solution : ChartExists := by
  intro n Hm h d e X Q hX hQ hS
  obtain ⟨Z, h1, h2, h3, h4⟩ := exists_fields h X hX
  obtain ⟨U, hU, hU0, hsol⟩ := smooth_coeffs (lieSub Hm) Z Q h3 h1 hQ
    (fun y hy => by
      obtain ⟨a, b, hab⟩ := hS y hy
      exact ⟨a, b, by simpa only [h4, Complex.coe_smul] using hab⟩)
  have hm := prodEx_mem X hX
  refine ⟨U, hU, hU0, contDiff_prodEx X, hm, hQ, Z, h1, h2, fun Y hY => ?_⟩
  obtain ⟨a, b, ha, hb, hab⟩ := hsol (fun t => (prodEx X t)⁻¹ * Y * prodEx X t)
    (contDiff_conj h (contDiff_prodEx X) hm Y) (fun t => lie_conj h (hm t) hY)
  exact ⟨a, b, ha, hb, fun t ht => by simpa only [Complex.coe_smul] using hab t ht⟩
end GlobalTheory.CompanionTheory.ProdExChart
