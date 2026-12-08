-- Prove2me | solution 3 for GlobalTheory.PureMatch.Transport.PrimFrameTr.row_trM
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:26:38.496126+00:00
-- url     : https://prove2.me/submissions/dd877dec-6932-4573-9932-f40567f66439

import Mathlib
import Definitions.hex_9f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousComplEquivSymm
import Definitions.hex_74.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveFrameMatrixTransportIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open scoped Pointwise
open GlobalTheory.SplitFlip GlobalTheory.FlipMatch GlobalTheory.FlipMatch.FieldTransport GlobalTheory.PureMatch.Transport
noncomputable section
open GlobalTheory GlobalTheory.PureMatch GlobalTheory.PureMatch.Transport
open GlobalTheory.PureMatch.Transport.PrimFrameTr
variable {k k' : Type} [Field k] [Field k']
theorem solution {A D A₂ D₂ : Type} (j : k ≃+* k') (rA : A₂ ≃ A) (cD : D₂ ≃ D) (Z : Matrix A D k) (r : A₂) :
    (trM j rA cD Z).row r = fun c => j (Z.row (rA r) (cD c)) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold trM; try unfold row; try unfold Z.row; first | rfl | ring | abel | norm_num | simp_all | grind)
