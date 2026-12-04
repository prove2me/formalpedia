-- Prove2me | Theorems.hex_12.hex_9a.Thm_Formalism_L2_G_iC_le
-- name    : Formalism.L2.G.iC_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:49:50.734454+00:00
-- url     : https://prove2.me/theorems/129af347-ef4d-5d77-ac72-372b00fcf489
-- title:
--   G: i C le
-- statement:
--   The G construction uses the i C le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/ICIntCp.lean#L24-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/ICIntCp.lean#L24-L35

import Definitions.hex_70.hex_93.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IntermediateMapWittQuadratic
import Definitions.hex_51.hex_47.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ICIntCp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [IsUltrametricDist C] [IsAlgClosed C]
  (f : K0 p →+* C)
variable (hf : ∀ x : WW p, ‖f (algebraMap (WW p) (K0 p) x)‖ ≤ 1)
include hf

theorem Formalism.L2.G.iC_le {x : Kc p} (hx : x ∈ Oc p) : ‖iC f x‖ ≤ 1 := by sorry
