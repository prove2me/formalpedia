-- Prove2me | solution 1 for GroundTheory.Global.tendstoUniformlyOn_tsum_adelicFourier_inv_smul_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:35:26.785427+00:00
-- url     : https://prove2.me/submissions/3ce86b86-69ea-4b56-b8c5-a12f409b125b

import Mathlib
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Theorems.hex_19.hex_43.Thm_GroundTheory_Global_exists_summable_bound_adelicFourier_inv_smul_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution {F : 𝔸[K] → ℂ}
    (hF : F ∈ schwartzBruhat K) {C : Set (IdeleGroup K)} (hC : IsCompact C) :
    TendstoUniformlyOn (fun (s : Finset K) (a : IdeleGroup K) ↦
        ∑ ξ ∈ s, adelicFourier K F (a⁻¹ • algebraMap K 𝔸[K] ξ))
      (fun a ↦ ∑' ξ : K, adelicFourier K F (a⁻¹ • algebraMap K 𝔸[K] ξ)) atTop C := by
  obtain ⟨u, hu, hFu⟩ := exists_summable_bound_adelicFourier_inv_smul_algebraMap hF hC
  exact tendstoUniformlyOn_tsum hu fun ξ a ha ↦ hFu a ha ξ
end GroundTheory.Global
