-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.sc_central
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:53:52.188997+00:00
-- url     : https://prove2.me/submissions/9887b5ed-ac40-47a0-bb7d-a57a664e5efc

import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {P : M.Par} {L : LevelData (MA.A P (MA.DQ P)) P.r}
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (w : (MA.DQ P).Pr) (X : MA.A P (MA.DQ P)) (h : ∀ i j, ∃ z : ℂ, X i j = algebraMap ℂ _ z) :
    Commute X (MA.sc P (MA.DQ P) w) := by
  show X * _ = _ * X
  ext i j : 2
  rw [MA.sc, Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  obtain ⟨z, hz⟩ := h i j
  rw [hz, Algebra.commutes]
end Formalism.FourierDecayAlt.P.NormalFormRelations
