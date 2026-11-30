-- Prove2me | solution 1 for Formalism.IndefR.Eqv.atTauHom_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:21:36.625451+00:00
-- url     : https://prove2.me/submissions/50fe1b89-9ade-48d6-aafe-7c3a18e30fff

import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Theorems.hex_f3.hex_c6.Thm_Formalism_IndefR_Eqv_atTau_eq
import Theorems.hex_d3.hex_d7.Thm_Formalism_IndefR_Eqv_atH_one
import Theorems.hex_e4.hex_97.Thm_Formalism_IndefR_Eqv_atH_mul
import Theorems.hex_a0.hex_7a.Thm_Formalism_IndefR_Eqv_continuous_atH
import Theorems.hex_1f.hex_e2.Thm_Formalism_IndefR_Eqv_eq_thetaC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta NumberField Matrix
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
open Classical
variable (D : D7)
variable (V : HSp D)
namespace Formalism.IndefR.Eqv
theorem _root_.solution : AtTauHom D := by
  intro θ hθ V τ
  rw [eq_thetaC D hθ]
  refine ⟨?_, fun g g' hg hg' => ?_, ?_⟩
  · rw [atTau_eq D V τ 1 (unitary_one D V τ), atH_one]
  · rw [atTau_eq D V τ _ (unitary_mul D V τ hg hg'), atTau_eq D V τ g hg, atTau_eq D V τ g' hg', atH_mul]
  · rw [continuousOn_iff_continuous_domRestrict]
    have e : Set.domRestrict {g | gᴴ * gramAt D V τ * g = gramAt D V τ} (atTau (thetaC D) V τ) =
        fun u => atH D V τ u.1 u.2 := funext fun u => atTau_eq D V τ u.1 u.2
    rw [e]
    exact continuous_atH D V τ
end Formalism.IndefR.Eqv
