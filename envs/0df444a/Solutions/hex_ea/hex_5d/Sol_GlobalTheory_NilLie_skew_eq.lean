-- Prove2me | solution 1 for GlobalTheory.NilLie.skew_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:29:14.992992+00:00
-- url     : https://prove2.me/submissions/148c9313-2396-44d3-bb1c-d08685c8aab3

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoveringRadiiIff
import Definitions.hex_17.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsInStabilizerNilradicalLieTripleMulEqZero
import Theorems.hex_5d.hex_4f.Thm_GlobalTheory_CoverRadiiEq_skew_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.REAL Matrix NumberField Finset
noncomputable section
open GlobalTheory GlobalTheory.NilLie
open GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets Formalism.UG
variable {K : Type} [Field K] {n : ℕ} {s : K →+* K} {J : Matrix (Fin n) (Fin n) K}
  {W : Submodule K (Fin n → K)}
namespace GlobalTheory.NilLie
theorem _root_.solution {Y : Matrix (Fin n) (Fin n) K} (h : InNil s J W Y) : cT s Y * J = -(J * Y) :=
  eq_neg_of_add_eq_zero_left ((GlobalTheory.CoverRadiiEq.skew_iff s J Y).2 h.1)
end GlobalTheory.NilLie
