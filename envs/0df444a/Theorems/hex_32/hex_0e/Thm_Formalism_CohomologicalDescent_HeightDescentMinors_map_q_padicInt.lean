-- Prove2me | Theorems.hex_32.hex_0e.Thm_Formalism_CohomologicalDescent_HeightDescentMinors_map_q_padicInt
-- name    : Formalism.CohomologicalDescent.HeightDescentMinors.map_q_padicInt
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:32:17.970371+00:00
-- url     : https://prove2.me/theorems/320edb50-436b-4a24-b584-bf5f8bf27014
-- title:
--   Height Descent Minors: map q padic Int
-- statement:
--   The Height Descent Minors construction uses the map q padic Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/HeightDescentMinors.lean#L207-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/HeightDescentMinors.lean#L207-L209

import Definitions.hex_f2.hex_32.Def_Formalism_PieriBlockIdeals_CapelliCentralEnveloping
import Definitions.hex_b0.hex_2f.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HeightDescentMinors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset PowerSeries
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors
variable (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [Algebra ℤ_[l] O]

theorem Formalism.CohomologicalDescent.HeightDescentMinors.map_q_padicInt : PowerSeries.map (algebraMap ℤ_[l] O) (q l ℤ_[l]) = q l O := by sorry
