-- Prove2me | Theorems.hex_14.hex_be.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_resT_sum
-- name    : Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf.resT_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:25:43.830578+00:00
-- url     : https://prove2.me/theorems/14be71cb-779f-5839-a84f-1faddf507fb7
-- title:
--   Levi Elt Pf: res T sum
-- statement:
--   The Levi Elt Pf construction uses the res T sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormStepsLeviElt.lean#L198-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormStepsLeviElt.lean#L198-L204

import Mathlib
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_d1.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoS
import Definitions.hex_61.hex_3e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SignActionMapComm
import Definitions.hex_1e.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviElt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Matrix Formalism.L2.SG.Pf.unitaryCongruence
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf
open Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} (TR : TypedRed X)

theorem Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf.resT_sum (v : TR.Pl) {k : ℕ} (f : Fin k → X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)
    (hf : ∀ l, f l ∈ IntAf X.B.I.F X.B.I.E) : resT TR v (∑ l, f l) = ∑ l, resT TR v (f l) := by sorry
