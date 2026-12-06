-- Prove2me | solution 1 for GlobalTheory.UAut.CentralComm.hasDerivAt_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:36:07.847124+00:00
-- url     : https://prove2.me/submissions/2233538a-f16e-4e50-87e2-b125f7fa7dc7

import Mathlib
import Definitions.hex_84.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompFinEqZeroOfAt
import Definitions.hex_5b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralOperatorCommutesLineDerivative

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.UAut GlobalTheory.UAut.CentralComm
namespace GlobalTheory.UAut.CentralComm
theorem _root_.solution {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {H : ℝ × X → ℂ}
    (hH : Differentiable ℝ H) (x : X) : HasDerivAt (fun t => H (t, x)) (fderiv ℝ H (0, x) (1, 0)) 0 :=
  (hH (0, x)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x))
end GlobalTheory.UAut.CentralComm
