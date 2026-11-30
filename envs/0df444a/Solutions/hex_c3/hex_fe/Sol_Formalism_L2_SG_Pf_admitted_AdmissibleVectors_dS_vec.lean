-- Prove2me | solution 1 for Formalism.L2.SG.Pf.admitted.AdmissibleVectors.dS_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:02:11.181795+00:00
-- url     : https://prove2.me/submissions/feed3888-2f12-4fdc-8681-e2e13847ab92

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_35.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_HasDerivAtDS
import Theorems.hex_6c.hex_e8.Thm_Formalism_MainNotions_BridgeCPX_expG_neg_inv
import Theorems.hex_b0.hex_72.Thm_Formalism_MainNotions_BridgeCPX_hasDerivAt_vec
import Theorems.hex_76.hex_a5.Thm_Formalism_MainNotions_BridgeCPX_inG_neg
import Theorems.hex_eb.hex_7f.Thm_Formalism_MainNotions_BridgeCPX_rep_vec
import Theorems.hex_73.hex_01.Thm_Formalism_MainNotions_BridgeCPX_umat_expG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.admitted
open Formalism.MainNotions.S Formalism.REAL Formalism.MainNotions.BridgeCPX
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.L2.SG.Pf.admitted.AdmissibleVectors
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace Formalism.L2.SG.Pf.admitted.AdmissibleVectors
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (w : H) {Φ : Matrix (Fin n) (Fin n) ℂ → ℂ} (hΦ : IsTest Φ)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) :
    dS σ X (Formalism.MainNotions.BridgeCPX.vec ε σ w Φ) = Formalism.MainNotions.BridgeCPX.vec ε σ w (der (-X) Φ) := by
  have h := hasDerivAt_vec hσ w hΦ (inG_neg hX)
  have h' : HasDerivAt (fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • X)) (Formalism.MainNotions.BridgeCPX.vec ε σ w Φ)) (Formalism.MainNotions.BridgeCPX.vec ε σ w (der (-X) Φ)) 0 := by
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    show σ (NormedSpace.exp ((t : ℂ) • X)) (Formalism.MainNotions.BridgeCPX.vec ε σ w Φ) = Formalism.MainNotions.BridgeCPX.vec ε σ w (ltr (NormedSpace.exp ((t : ℂ) • (-X))) Φ)
    rw [← umat_expG (inG_neg hX) t, ← rep_vec hσ w hΦ, expG_neg_inv hX, umat_expG hX]
  unfold dS
  exact h'.deriv
end Formalism.L2.SG.Pf.admitted.AdmissibleVectors
