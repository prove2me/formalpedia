-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_smul_mem_span_extend_4ecd49c4e429
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:59:16.578706+00:00
-- url     : https://prove2.me/submissions/e9f84562-e6c7-483c-975b-83a1d6eaddb5

import Mathlib
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_35.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExtendTwist
import Theorems.hex_5c.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_mem_chartRing_extend_09d18153b28b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
open scoped Pointwise
noncomputable section
universe u w
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω} {F : Type u} [Field F] [Algebra S F] [Algebra F Ω] [IsScalarTower S F Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman
theorem _root_.solution {I : Chart x} (P : Set Ω) (a : chartRing S x I) {y : Ω}
    (hy : y ∈ Submodule.span (chartRing F x I) P) : a • y ∈ Submodule.span (chartRing F x I) P := by
  have : a • y = (⟨(a : Ω), mem_chartRing_extend a.2⟩ : chartRing F x I) • y := by
    rw [chartRing_smul_def, chartRing_smul_def]
  rw [this]
  exact Submodule.smul_mem _ _ hy
end GroundTheory.Heights₂.Heights.Kleiman
