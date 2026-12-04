-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SA.closure_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:10:26.253042+00:00
-- url     : https://prove2.me/submissions/a9c3de8b-41fa-4c68-afc1-7f64305c6e51

import Definitions.hex_b5.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOp2
import Definitions.hex_0b.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAIsAdj
import Definitions.hex_a0.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOpModelAdj
import Theorems.hex_1e.hex_1d.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_lvL_hat
import Theorems.hex_fb.hex_83.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_lvL_bdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
noncomputable section
variable (P : M.Par)
variable {P}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SA
theorem _root_.solution {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) {a : A P (DQ P)}
    (ha : a ∈ Submonoid.closure (hatSet P L ∪ bddSet P L)) : ∀ π π', a π π' ∈ locSub P := by
  have hsub : Submonoid.closure (hatSet P L ∪ bddSet P L) ≤ (MSl P).toSubmonoid :=
    Submonoid.closure_le.2 fun x hx => by
      rcases hx with hx | hx
      · exact lvL_hat hL hx
      · exact lvL_bdd hL hx
  exact hsub ha
end Formalism.FourierDecayAlt.P.CutMP.JA.SA
