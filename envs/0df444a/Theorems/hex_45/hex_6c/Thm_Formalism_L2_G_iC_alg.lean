-- Prove2me | Theorems.hex_45.hex_6c.Thm_Formalism_L2_G_iC_alg
-- name    : Formalism.L2.G.iC_alg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:36:20.158056+00:00
-- url     : https://prove2.me/theorems/456c312b-46a1-56d1-9434-48082a44ab8c
-- title:
--   G: i C alg
-- statement:
--   The G construction uses the i C alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/ICIntCp.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/ICIntCp.lean#L16-L18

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

theorem Formalism.L2.G.iC_alg (y : K0 p) : iC f (algebraMap (K0 p) (Kc p) y) = f y := by sorry
