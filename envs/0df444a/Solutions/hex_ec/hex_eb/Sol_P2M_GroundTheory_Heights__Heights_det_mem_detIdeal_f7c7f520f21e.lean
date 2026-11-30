-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_det_mem_detIdeal_f7c7f520f21e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:28:21.876362+00:00
-- url     : https://prove2.me/submissions/02bbc71c-3f3b-4ad0-b57e-2736438b2d6f

import Mathlib
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_3b.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeDetIdeal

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
open NumberField Matrix
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
omit [NumberField K]
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution {r : ℕ} (E : Submodule (𝓞 K) (Fin r → 𝓞 K)) (v : Fin r → Fin r → 𝓞 K)
    (hv : ∀ i, v i ∈ E) : (Matrix.of v).det ∈ detIdeal E :=
  Ideal.subset_span ⟨v, hv, rfl⟩
end GroundTheory.Heights₂.Heights
