-- Prove2me | solution 1 for Formalism.MainNotions.S.fdegOf_pos_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:12:36.364951+00:00
-- url     : https://prove2.me/submissions/3637abb6-196f-4568-a3ae-9677f1e913f4

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_99.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DvPosC
import Theorems.hex_92.hex_68.Thm_Formalism_MainNotions_S_integral_coefOn_sq_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open Formalism Formalism.MainNotions Formalism.MainNotions.S
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Formalism.MainNotions.S
theorem _root_.solution {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hU : IsURepOn (UJset ε) σ)
    {w : H} (hw : w ≠ 0) (μ : Measure (Formalism.REAL.UJ ε)) (hμ : μ.IsOpenPosMeasure)
    (hI : Integrable (fun g => ‖coefOn (ε := ε) σ w w g‖ ^ 2) μ) : 0 < fdegOf μ σ w :=
  div_pos (pow_pos (norm_pos_iff.2 hw) 4) (integral_coefOn_sq_pos hU hw μ hμ hI)
end Formalism.MainNotions.S
