-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SA.evQ_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:48:41.615275+00:00
-- url     : https://prove2.me/submissions/33bbc8e8-93cc-4c7c-89d0-2589db097fd4

import Definitions.hex_b5.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOp2
import Definitions.hex_0b.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAIsAdj
import Definitions.hex_a0.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOpModelAdj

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
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SA
theorem _root_.solution (P : M.Par) {ι : Type*} (s : Finset ι) (g : ι → (DQ P).R) (q : Qp P.r P.TT) :
    MA.evQ P (∑ i ∈ s, g i) q = ∑ i ∈ s, MA.evQ P (g i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    have e1 : (∑ i ∈ insert a s, g i) = g a + ∑ i ∈ s, g i := Finset.sum_insert ha
    have e2 : MA.evQ P (∑ i ∈ insert a s, g i) q = MA.evQ P (g a + ∑ i ∈ s, g i) q :=
      congrArg (fun x => MA.evQ P x q) e1
    rw [e2, Finset.sum_insert ha, ← ih]
    rfl
end Formalism.FourierDecayAlt.P.CutMP.JA.SA
