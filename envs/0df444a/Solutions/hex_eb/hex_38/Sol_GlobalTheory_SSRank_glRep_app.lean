-- Prove2me | solution 1 for GlobalTheory.SSRank.glRep_app
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:07:44.3608+00:00
-- url     : https://prove2.me/submissions/36fd4cd9-f6d1-4134-bb64-676755c5574b

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
import Theorems.hex_cc.hex_84.Thm_Formalism_MainNotions_SumRepresentations_glRep_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SSRank
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial
attribute [instance] FRep.acg FRep.mod FRep.fd
variable {K : Type} [Field K] {Γ : Type} [Group Γ]
namespace GlobalTheory.SSRank
theorem _root_.solution {m : ℕ} (ρ : Γ →* GL (Fin m) K) (g : Γ) (v : Fin m → K) :
    glRep ρ g v = ((ρ g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).mulVec v := by
  rw [Formalism.MainNotions.SumRepresentations.glRep_apply, Matrix.toLin'_apply]
end GlobalTheory.SSRank
