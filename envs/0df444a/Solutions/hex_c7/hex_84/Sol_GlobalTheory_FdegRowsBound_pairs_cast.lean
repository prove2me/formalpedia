-- Prove2me | solution 1 for GlobalTheory.FdegRowsBound.pairs_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:49:00.628322+00:00
-- url     : https://prove2.me/submissions/1b1a1351-cf09-4b5e-bc9d-f739687f3f26

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_62.hex_f4.Def_Formalism_FormalDegreeBessel_StatementDS
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_30.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FdegHCRowsMulSuperfactorialLeVandermonde

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
open GlobalTheory GlobalTheory.FdegRowsBound
open Finset
namespace GlobalTheory.FdegRowsBound
theorem _root_.solution {n n' : ℕ} (h : n = n') (f : Fin n' → Fin n' → ℝ) :
    ∏ a : Fin n, ∏ b ∈ univ.filter (fun b => a < b), f (Fin.cast h a) (Fin.cast h b) =
      ∏ a : Fin n', ∏ b ∈ univ.filter (fun b => a < b), f a b := by
  subst h; rfl
end GlobalTheory.FdegRowsBound
