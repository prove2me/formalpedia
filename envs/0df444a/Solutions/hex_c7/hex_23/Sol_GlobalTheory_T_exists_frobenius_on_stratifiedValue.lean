-- Prove2me | solution 1 for GlobalTheory.T.exists_frobenius_on_stratifiedValue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:01:12.719052+00:00
-- url     : https://prove2.me/submissions/e1feb9eb-ce25-4daa-bbed-91834b7178b8

import Mathlib
import Definitions.hex_c1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusOnStratifiedValue
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_ae.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusOnStratifiedValueStatement
import Theorems.hex_26.hex_d6.Thm_GlobalTheory_BSP_FrobValue_psi_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (d : ℕ) (S : Strat bk d) (B : Obj l ↥(OL K)) (N : Type) [AddCommGroup N] [Module B.A N] (V : Eval S B N) (t : B.A), t ∈ B.I → ∃ Ψ : N →ₛₗ[B.D.φ] N, IsPsi V t Ψ := by
  first | exact @GlobalTheory.BSP.FrobValue.psi_exists | exact GlobalTheory.BSP.FrobValue.psi_exists | (intros; apply GlobalTheory.BSP.FrobValue.psi_exists <;> assumption)
end _root_.GlobalTheory.T
