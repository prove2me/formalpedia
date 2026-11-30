-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.LC.momLin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T17:08:15.961053+00:00
-- url     : https://prove2.me/submissions/11426676-d276-4e74-813e-9b8211cb7d36

import Definitions.hex_8e.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_NullSecKAlg
import Definitions.hex_23.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_PolyExpBound
import Definitions.hex_7c.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_MomLin
import Theorems.hex_63.hex_42.Thm_PositivityTheory_Rg_Sw_LC_NullS_integrable_pg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial MeasureTheory
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC
open PositivityTheory.Rg.Sw
namespace PositivityTheory.Rg.Sw.LC
theorem _root_.solution : MomLin := by
  intro m n c hc P Q r
  have hP := NullS.integrable_pg c hc P
  have hQ := NullS.integrable_pg c hc Q
  constructor
  · unfold mom
    rw [← integral_add hP hQ]
    congr 1
    funext x
    simp only [evX, map_add, add_mul]
  · unfold mom
    rw [← integral_const_mul]
    congr 1
    funext x
    simp only [evX, MvPolynomial.smul_eval, mul_assoc]
end PositivityTheory.Rg.Sw.LC
