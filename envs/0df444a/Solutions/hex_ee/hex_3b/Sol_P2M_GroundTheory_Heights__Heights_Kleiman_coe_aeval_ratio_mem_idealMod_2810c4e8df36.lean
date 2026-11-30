-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_coe_aeval_ratio_mem_idealMod_2810c4e8df36
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T08:19:43.787492+00:00
-- url     : https://prove2.me/submissions/d40dd736-991c-484e-8443-fe5d3fb21ec0

import Mathlib
import Definitions.hex_4c.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CutOneGeneratorSt
import Definitions.hex_ae.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationPoint
import Definitions.hex_9c.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCutNonempty
import Theorems.hex_d8.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_coe_aeval_ratio__8300418e303d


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
noncomputable section
universe u w
variable {k : Type u} [Field k] {Ω : Type w} [Field Ω] [Algebra k Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman
theorem _root_.solution {pp : Ideal (Poly k N)}
    (hh : ∀ p ∈ pp, ∀ d : ℕ, homogeneousComponent d p ∈ pp) {j : Fin (N + 1)} (hj : x j ≠ 0)
    {p : Poly k N} (hp : p ∈ pp) :
    ((aeval (ratio (S := k) hj) p : chartRing k x (singleChart hj)) : Ω) ∈
      idealMod (x := x) pp (singleChart hj) := by
  rw [← sum_homogeneousComponent p]
  rw [map_sum, AddSubmonoidClass.coe_finsetSum]
  refine Submodule.sum_mem _ fun d _ => Submodule.subset_span ?_
  exact ⟨homogeneousComponent d p, X j ^ d, d, hh p hp d,
    pow_mem (X_mem_monos (Finset.mem_singleton_self j)) d, homogeneousComponent_isHomogeneous d p,
    isHomogeneous_X_pow j d, coe_aeval_ratio' hj (homogeneousComponent_isHomogeneous d p)⟩
end GroundTheory.Heights₂.Heights.Kleiman
