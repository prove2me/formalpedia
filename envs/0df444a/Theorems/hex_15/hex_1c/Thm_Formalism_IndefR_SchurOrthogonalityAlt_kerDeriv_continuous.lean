-- Prove2me | Theorems.hex_15.hex_1c.Thm_Formalism_IndefR_SchurOrthogonalityAlt_kerDeriv_continuous
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.kerDeriv_continuous
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:39:47.147054+00:00
-- url     : https://prove2.me/theorems/151c2835-af44-50fc-b7bb-92e01ed152b4
-- title:
--   Schur Orthogonality Alt: ker Deriv continuous
-- statement:
--   The Schur Orthogonality Alt construction uses the ker Deriv continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L128-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L128-L135

import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Definitions.hex_38.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology Set Metric
open scoped ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PI.UpqRep PI.KFinSmoothW
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem Formalism.IndefR.SchurOrthogonalityAlt.kerDeriv_continuous {Φ : Matrix (Fin n) (Fin n) ℂ → ℂ} (hΦ : ContDiff ℝ ∞ Φ)
    (Z : Matrix (Fin n) (Fin n) ℂ) {X : Type*} [TopologicalSpace X] {a : X → ℝ}
    {m : X → Matrix (Fin n) (Fin n) ℂ} (ha : Continuous a) (hm : Continuous m) :
    Continuous fun x =>
      fderiv ℝ Φ (NormedSpace.exp (a x • -Z) * m x) (NormedSpace.exp (a x • -Z) * -Z * m x) := by sorry
