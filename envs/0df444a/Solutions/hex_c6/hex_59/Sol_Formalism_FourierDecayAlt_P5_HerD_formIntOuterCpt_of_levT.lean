-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerD.formIntOuterCpt_of_levT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:24:03.64539+00:00
-- url     : https://prove2.me/submissions/90db47ad-de8f-41c5-8424-5fab4e2d9f60

import Definitions.hex_8e.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SendsToAlgMulAlg
import Definitions.hex_f9.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueSquareIntegrablePositiveRank
import Theorems.hex_5f.hex_69.Thm_Formalism_FourierDecayAlt_P5_HerD_hermitian_all_of_transport
import Theorems.hex_d0.hex_14.Thm_Formalism_FourierDecayAlt_P5_HerD_outer_form_compact_of_square
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerD
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P5.HerD
theorem _root_.solution (hT : Formalism.FourierDecayAlt.P.PTie.LevTransportHer) : FormIntOuterCpt :=
  outer_form_compact_of_square (hermitian_all_of_transport hT)
end Formalism.FourierDecayAlt.P5.HerD
