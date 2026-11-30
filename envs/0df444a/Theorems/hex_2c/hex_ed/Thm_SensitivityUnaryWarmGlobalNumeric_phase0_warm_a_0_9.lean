-- Prove2me | Theorems.hex_2c.hex_ed.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_0_9
-- name    : SensitivityUnaryWarmGlobalNumeric.phase0_warm_a_0_9
-- status  : Proved
-- author  : @yousofy
-- created : 2026-11-24T16:02:46.964001+00:00
-- url     : https://prove2.me/theorems/2ced16a8-1156-4117-b418-a25cc1ea9b91
-- title:
--   Unary warm global gain certificate at ranks $(0,9)$
-- statement:
--   Fix ranks $(i,j)=(0,9)$ in the unary Paley recipe, with checkpoint input profile $v$ and first image $w$. Let $(L,T,T^*,E,I,\ell)$ be the stored prices: low-row, target-row, marked-target, external, and internal prices, together with a loss price $\ell(h)$ for each height. These prices satisfy all local constraints at every rejected enumerated warm state, $\ell(h)\le E$ for $0\le h\le12$, and
--
--   $$\max\{2659L,\ 1329L+T,\ 664L+T^*,\ 664L+E,\ 344L+I+E,\ 344L+3I\}\le A_w(0,9).$$
--
--   The local constraints bound low-row fees by $L$, target and marked-target fees by $T$ and $T^*$, individual high-guard charges by $\ell$, and an internal hard-row loss by $I$ whenever that case is possible. The displayed maximum is the common bound for the six global Paley population cases. This certificate supplies the numerical prices for the global unary gain coordinate $A_w(i,j)$.
-- source:
--   Formalization for https://prove2.me/campaigns/block-sensitivity-vs-sensitivity; task source lean/Solutions/UnaryWarmGlobalChecks/A00_09.lean lines 7–9; SHA256 a082e227be8dd6c7a39425b9f0d91b74ecb888f86b8f142e37b0208fef333eb4; original campaign checkpoint SHA256 ed463039fb45e15e0e62a99e149dc811ac44ae8f790a5ae03ea5a7501f0639df.

import Definitions.hex_c9.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LiteralProfileData
import Definitions.hex_ae.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LocalNumericRecurrence
import Definitions.hex_e0.hex_53.Def_Sensitivity214439_Phase0_Solutions_UnaryGainNumeric
import Definitions.hex_a4.hex_c8.Def_Sensitivity214439_Phase0_Solutions_UnaryWarmGlobalData
import Definitions.hex_12.hex_d6.Def_Sensitivity214439_Phase0_Solutions_UnaryWarmGlobalNumeric
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Range

namespace SensitivityUnaryWarmGlobalNumeric
end SensitivityUnaryWarmGlobalNumeric


open SensitivityUnaryWarmGlobalNumeric
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem SensitivityUnaryWarmGlobalNumeric.phase0_warm_a_0_9 :
    check SensitivityUnaryGainNumeric.phase0 SensitivityLiteralRay.rayData 0 9 prices_0_9
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 0 9) = true := by sorry
