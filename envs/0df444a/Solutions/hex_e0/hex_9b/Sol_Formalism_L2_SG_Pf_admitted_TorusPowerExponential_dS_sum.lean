-- Prove2me | solution 1 for Formalism.L2.SG.Pf.admitted.TorusPowerExponential.dS_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:51:41.051217+00:00
-- url     : https://prove2.me/submissions/0581837e-2b30-4d0b-bb40-892923c1fd46

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_06.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_GenApplyEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.admitted
open Formalism.MainNotions.S Formalism.REAL Formalism.MainNotions.BridgeCPX
open Formalism.L2.SG.Pf.admitted.TorusPowerExponential
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
namespace Formalism.L2.SG.Pf.admitted.TorusPowerExponential
theorem _root_.solution (hC : Calc ε σ D) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) {ι : Type}
    (s : Finset ι) (a : ι → ℂ) (w : ι → H) (hw : ∀ i ∈ s, w i ∈ D) :
    dS σ X (∑ i ∈ s, a i • w i) = ∑ i ∈ s, a i • dS σ X (w i) := by
  have h := HasDerivAt.fun_sum (u := s) (x := (0 : ℝ))
    (fun i hi => (hC.der X hX (w i) (hw i hi)).const_smul (a i))
  have e : (fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • X)) (∑ i ∈ s, a i • w i)) =
      fun t : ℝ => ∑ i ∈ s, a i • σ (NormedSpace.exp ((t : ℂ) • X)) (w i) := by
    funext t
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  show deriv (fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • X)) (∑ i ∈ s, a i • w i)) 0 = _
  rw [e]
  exact h.deriv
end Formalism.L2.SG.Pf.admitted.TorusPowerExponential
