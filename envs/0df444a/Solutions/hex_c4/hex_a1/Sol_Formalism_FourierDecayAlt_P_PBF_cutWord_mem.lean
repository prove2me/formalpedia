-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBF.cutWord_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:36:07.00265+00:00
-- url     : https://prove2.me/submissions/ded5a607-17a3-482d-ab8a-78b874978354

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.PBF
theorem _root_.solution {l0 : ℕ} {v : List C.Letter} (h : KB.CutWord P l0 v) {a : C.Letter} (ha : a ∈ v) :
    I.OnCut P.u P.u' l0 a.2 := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 ha
  exact h.1 i
end Formalism.FourierDecayAlt.P.PBF
