-- Prove2me | Theorems.hex_0f.hex_0c.Thm_SensitivityUnaryWarmGlobalNumeric_phase0_warm_a_10_11
-- name    : SensitivityUnaryWarmGlobalNumeric.phase0_warm_a_10_11
-- status  : Proved
-- author  : @yousofy
-- created : 2026-11-24T16:05:24.461797+00:00
-- url     : https://prove2.me/theorems/0f0cbaae-4052-4b4d-9023-089505f30052
-- title:
--   Unary warm global gain certificate at ranks $(10,11)$
-- statement:
--   Fix ranks $(i,j)=(10,11)$ in the unary Paley recipe, with checkpoint input profile $v$ and first image $w$. Let $(L,T,T^*,E,I,\ell)$ be the stored prices: low-row, target-row, marked-target, external, and internal prices, together with a loss price $\ell(h)$ for each height. These prices satisfy all local constraints at every rejected enumerated warm state, $\ell(h)\le E$ for $0\le h\le12$, and
--
--   $$\max\{2659L,\ 1329L+T,\ 664L+T^*,\ 664L+E,\ 344L+I+E,\ 344L+3I\}\le A_w(10,11).$$
--
--   The local constraints bound low-row fees by $L$, target and marked-target fees by $T$ and $T^*$, individual high-guard charges by $\ell$, and an internal hard-row loss by $I$ whenever that case is possible. The displayed maximum is the common bound for the six global Paley population cases. This certificate supplies the numerical prices for the global unary gain coordinate $A_w(i,j)$.
-- source:
--   Formalization for https://prove2.me/campaigns/block-sensitivity-vs-sensitivity; task source lean/Solutions/UnaryWarmGlobalChecks/A10_11.lean lines 7–9; SHA256 e668d2e166d6e2381e73f168d16f23e241b9b5afb56f4b2ddbd35fce0e111a1a; original campaign checkpoint SHA256 ed463039fb45e15e0e62a99e149dc811ac44ae8f790a5ae03ea5a7501f0639df.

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

theorem SensitivityUnaryWarmGlobalNumeric.phase0_warm_a_10_11 :
    check SensitivityUnaryGainNumeric.phase0 SensitivityLiteralRay.rayData 10 11 prices_10_11
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 10 11) = true := by sorry
