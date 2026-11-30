-- Prove2me | Theorems.hex_12.hex_ec.Thm_Formalism_L2_PairingIndexBounds_F_ltC_ne_zero
-- name    : Formalism.L2.PairingIndexBounds.F.ltC_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:37:30.12457+00:00
-- url     : https://prove2.me/theorems/12ec2e04-fee9-5ce3-bfd2-c48c8d1661cf
-- title:
--   F: lt C ne zero
-- statement:
--   The F construction uses the lt C ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/OrthogonalChartLevels/LtCNeZero.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/OrthogonalChartLevels/LtCNeZero.lean#L13-L16

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_a1.hex_e6.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_LtCNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.F
open Formalism.L2.G.Pend Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [Fact p.Prime]

theorem Formalism.L2.PairingIndexBounds.F.ltC_ne_zero (g : Formalism.MainNotions.GL3Theta.G1 p) (hLT : LTIso g) : ltC g hLT ≠ 0 := by sorry
