-- Prove2me | solution 1 for Formalism.MainNotions.G.ChF.det_mem_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:06:32.790658+00:00
-- url     : https://prove2.me/submissions/66b1c7f2-d151-428e-b12b-db8678ae2e21

import Definitions.hex_05.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_SelfDualCongr
import Definitions.hex_1f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypTwA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChF
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.G.Cmp Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open scoped TensorProduct
namespace Formalism.MainNotions.G.ChF
theorem _root_.solution {K : Type} [CommRing K] (O : Subring K) {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (h : ∀ a b, A a b ∈ O) :
    A.det ∈ O := by
  rw [Matrix.det_apply]
  refine Subring.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (Subring.prod_mem _ fun a _ => h _ _) _
end Formalism.MainNotions.G.ChF
