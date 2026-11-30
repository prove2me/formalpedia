-- Prove2me | solution 1 for LateralTheory.E.LineExPf.LineEx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:09:44.775404+00:00
-- url     : https://prove2.me/submissions/001cd41a-f98e-4e2a-a776-6c9ef1e0021f

import Definitions.hex_a3.hex_83.Def_Development_EtaleCohomology_EtaleSheaves_ChowLCut
import Definitions.hex_1e.hex_d1.Def_Development_EtaleCohomology_EtaleSheaves_LineExPf
import Theorems.hex_4e.hex_59.Thm_LateralTheory_E_LineExPf_projective_line_over_integers_isProper

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.LineExPf
attribute [local instance] MvPolynomial.gradedAlgebra
namespace LateralTheory.E.LineExPf
theorem _root_.solution : LateralTheory.E.ChowLCut.LineEx := by
  intro S
  refine ⟨pullback (terminal.from P1) (terminal.from S), pullback.snd _ _, ?_, pullback.fst _ _,
    IsPullback.of_hasPullback _ _⟩
  exact MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) projective_line_over_integers_isProper
end LateralTheory.E.LineExPf
