-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.S3x8.one_block21
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:48.430903+00:00
-- url     : https://prove2.me/submissions/b839e101-a623-49c1-b3ec-78cb6b8f8acb

import Definitions.hex_df.hex_73.Def_Formalism_HermitianCurvature_MemParahoricTimesPrincipalCongruenceIff
import Definitions.hex_3a.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CentreBlockStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3x8
open Matrix Finset
open Formalism.DoubleCosetMeasures (IsUpUni IsLowUni isUpUni_mul isUpUni_inv isUpUni_one isUpUni_det isLowUni_det)
open Formalism.FourierDecayAlt.S3
variable {A : Type} {r k : ℕ}
variable [CommRing A]
theorem solution : b21 (1 : Matrix (Idx r k) (Idx r k) A) = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
