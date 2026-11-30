-- Prove2me | Theorems.hex_3f.hex_cb.Thm_PositivityTheory_RgUd_T_Alg_Trall_sum_coeff_trace
-- name    : PositivityTheory.RgUd.T.Alg.Trall.sum_coeff_trace
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:50:01.778538+00:00
-- url     : https://prove2.me/theorems/3fcbf32e-0178-5ead-9535-a25f132f5389
-- title:
--   Trall: sum coeff trace
-- statement:
--   The Trall construction uses the sum coeff trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/TraceAlgebra/CoefficientTraces/TraceAllHolds.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/TraceAlgebra/CoefficientTraces/TraceAllHolds.lean#L13-L19

import Definitions.hex_d0.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_IsoOfTrace
import Definitions.hex_17.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_CoefficientTraces_TraceAllHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Alg PositivityTheory.RgUd.T.Alg.Trall
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Alg
variable (k : Type) [Field k] [CharZero k]

theorem PositivityTheory.RgUd.T.Alg.Trall.sum_coeff_trace {n : ℕ} (x z : Matrix (Fin n) (Fin n) k) (p : k[X]) (hp : aeval x p = 0) (m : ℕ) :
    ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * trace (z * x ^ (m + i)) = 0 := by sorry
