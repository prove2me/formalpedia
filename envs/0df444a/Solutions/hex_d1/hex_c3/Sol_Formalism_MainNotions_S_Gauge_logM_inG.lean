-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.logM_inG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:29:26.872734+00:00
-- url     : https://prove2.me/submissions/fae17ee4-5c60-4f2c-b337-e59b57c90b5b

import Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
import Definitions.hex_fb.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensL
import Theorems.hex_41.hex_da.Thm_Formalism_MainNotions_S_Gauge_eX_apply
import Theorems.hex_9b.hex_fb.Thm_Formalism_MainNotions_S_Gauge_exp_fJ
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}
open scoped Matrix.Norms.Operator
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution {ε : Fin n → Bool} {y : MxC n} (hy : y ∈ tOne ε) (hU : Formalism.REAL.inUJ ε y) :
    Formalism.REAL.inG ε (logM n y) ∧ NormedSpace.exp (logM n y) = y := by
  have hX := hy.2
  have hexp : NormedSpace.exp (logM n y) = y := (eX n).right_inv hy.1
  refine ⟨?_, hexp⟩
  set X := logM n y with hXdef
  have hf : NormedSpace.exp (fJ ε X) = NormedSpace.exp X := exp_fJ (by rw [hexp]; exact hU)
  have heq : X = fJ ε X := (eX n).injOn hX.1.1 hX.2 (by rw [eX_apply, eX_apply, hf])
  have hJ := Formalism.REAL.Jm_mul_self ε
  show Xᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * X = 0
  have : Formalism.REAL.Jm ε * X = -(Xᴴ * Formalism.REAL.Jm ε) := by
    conv_lhs => rw [heq, fJ]
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hJ, Matrix.one_mul]
  rw [this, add_neg_cancel]
end Formalism.MainNotions.S.Gauge
