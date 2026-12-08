-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBK.continuous_psi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:07:47.097079+00:00
-- url     : https://prove2.me/submissions/92a8a7ca-a079-4da3-a97c-7321092c7741

import Definitions.hex_52.hex_3f.Def_Formalism_HermitianCurvature_StatementG
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Definitions.hex_8b.hex_b5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TendstoIntegralPsiMoving
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBK
open Formalism.FourierDecayAlt Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem solution (β : ℂ) : Continuous (G.psi β) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold G.psi; first | fun_prop | continuity | measurability | simp_all | aesop)
