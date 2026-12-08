-- Prove2me | solution 2 for MassDataIdxSplit.phi_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:44:42.796398+00:00
-- url     : https://prove2.me/submissions/60983fa7-aaea-4927-8f87-b395f5b752e4

import Mathlib
import Definitions.hex_7a.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StRedOfParts
import Definitions.hex_53.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_PhiBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSplit
open scoped TensorProduct
variable {F E K : Type} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K]
theorem solution (σ : E →ₐ[F] E) (ι : E →ₐ[F] K) (x : K) (e : E) :
    phi σ ι (x ⊗ₜ[F] e) = (x * ι e, x * ι (σ e)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
