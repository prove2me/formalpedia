-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutMP.TVG.colsVm_castSucc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:04:53.313684+00:00
-- url     : https://prove2.me/submissions/23a42cf6-415a-4a6c-b3ba-0370a70a37aa

import Definitions.hex_ee.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVGrpCut
import Definitions.hex_20.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainX1
import Definitions.hex_f2.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.TVG
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C3 Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.SignAntidiagonal
theorem solution {k r m : ℕ} (hm : m + 1 ≤ r) :
    colsVm k r (m + 1) ∘ Fin.castSucc = colsVm k r m := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
