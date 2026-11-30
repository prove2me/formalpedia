-- Prove2me | solution 1 for PI.VolSemiDirect.W.closedStep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T22:03:39.636839+00:00
-- url     : https://prove2.me/submissions/00411609-b02d-4a54-a5fd-80a8fa30b580

import Mathlib
import Definitions.hex_5c.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ClosedStep
import Definitions.hex_01.hex_2a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_Closed
import Theorems.hex_17.hex_d2.Thm_PI_VolSemiDirect_W_isClosed_stabT
import Theorems.hex_db.hex_c5.Thm_PI_VolSemiDirect_W_isClosed_Nsub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct Matrix
namespace PI.VolSemiDirect.W
theorem _root_.solution (hT : TensTop) : ClosedStep := by
  intro F E _ _ _ _ _ σ _ M J _ r P T _ _
  obtain ⟨h1, h2, _, _⟩ := hT F E
  refine ⟨isClosed_stabT _ σ J _, ?_, isClosed_stabT _ σ J _⟩
  show IsClosed ((Nsub (AF F) σ J P ⊓ S0 (AF F) σ J P : Subgroup (HA (AF F) σ J)) : Set (HA (AF F) σ J))
  rw [Subgroup.coe_inf]
  exact (isClosed_Nsub _ σ J P).inter (isClosed_stabT _ σ J _)
end PI.VolSemiDirect.W
