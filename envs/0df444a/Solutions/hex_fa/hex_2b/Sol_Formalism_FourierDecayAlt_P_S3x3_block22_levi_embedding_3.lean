-- Prove2me | solution 3 for Formalism.FourierDecayAlt.P.S3x3.block22_levi_embedding
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:58:00.024023+00:00
-- url     : https://prove2.me/submissions/be663660-67f6-4e99-99c6-96ebdc311f2b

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold midEmb; first | rfl | omega | ring | norm_num | simp_all | grind)
