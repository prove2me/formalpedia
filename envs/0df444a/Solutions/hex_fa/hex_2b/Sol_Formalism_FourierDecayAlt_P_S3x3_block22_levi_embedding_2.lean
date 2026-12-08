-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.S3x3.block22_levi_embedding
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:31:32.982863+00:00
-- url     : https://prove2.me/submissions/c4d16dc7-2060-4982-b292-f8976355f1c4

import Definitions.hex_df.hex_73.Def_Formalism_HermitianCurvature_MemParahoricTimesPrincipalCongruenceIff
import Definitions.hex_c9.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemIntegralGlOfMiddleBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3x3
open Matrix Formalism.FourierDecayAlt.S3
open Formalism.DoubleCosetMeasures (IsUpUni upUniG)
variable {A : Type} {r k : ℕ}
variable [CommRing A]
theorem solution (h : Matrix (Fin k) (Fin k) A) : b22 (hEmb r h) = midEmb h := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
