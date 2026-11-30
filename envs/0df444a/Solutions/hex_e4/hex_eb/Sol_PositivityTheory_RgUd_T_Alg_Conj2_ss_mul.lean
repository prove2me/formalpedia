-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Alg.Conj2.ss_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:11:42.778615+00:00
-- url     : https://prove2.me/submissions/9a0a753c-7f5b-42ee-a8b2-5ab8d13fc2c9

import Definitions.hex_d0.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_IsoOfTrace
import Definitions.hex_53.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_LinearConjugation_ToLinAlgEquivEq
import Theorems.hex_a9.hex_3b.Thm_P2M_PositivityTheory_RgUd_T_Alg_Conj2_toLinAlgEquiv__eq_797445aa7d18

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
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Alg PositivityTheory.RgUd.T.Alg.Conj2
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Alg
variable {k : Type} [Field k] [CharZero k] {n : ℕ}
namespace PositivityTheory.RgUd.T.Alg.Conj2
theorem _root_.solution {a b : Matrix (Fin n) (Fin n) k} (h : Commute a b) (ha : SS a) (hb : SS b) : SS (a * b) := by
  unfold SS
  rw [← toLinAlgEquiv'_eq, map_mul]
  exact Module.End.IsSemisimple.mul_of_commute (h.map Matrix.toLinAlgEquiv') ha hb
end PositivityTheory.RgUd.T.Alg.Conj2
