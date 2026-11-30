-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.ffg_equiv_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:20:25.522261+00:00
-- url     : https://prove2.me/submissions/aa833adf-c2a0-4950-b6f6-7f01c3765b64

import Definitions.hex_be.hex_f5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FfHasInfChar
import Definitions.hex_fc.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FfgZeroOfInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexOrder
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
variable {n : ℕ} {ε : Fin n → Bool}
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {H' H : Type} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {σ' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')}
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (h : ffg_Equiv ε σ' σ) : ffg_Equiv ε σ σ' := by
  obtain ⟨U, hU⟩ := h
  refine ⟨U.symm, fun g hg v => ?_⟩
  apply U.injective
  rw [U.apply_symm_apply, hU g hg, U.apply_symm_apply]
end Formalism.MainNotions.LeviCoordinates
