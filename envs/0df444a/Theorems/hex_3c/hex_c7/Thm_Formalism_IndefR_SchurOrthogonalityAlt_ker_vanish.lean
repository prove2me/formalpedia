-- Prove2me | Theorems.hex_3c.hex_c7.Thm_Formalism_IndefR_SchurOrthogonalityAlt_ker_vanish
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.ker_vanish
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T12:18:42.711375+00:00
-- url     : https://prove2.me/theorems/3cc72b43-3599-5518-ae1f-0bf881f23872
-- title:
--   Schur Orthogonality Alt: ker vanish
-- statement:
--   The Schur Orthogonality Alt construction uses the ker vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L145-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L145-L153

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

theorem Formalism.IndefR.SchurOrthogonalityAlt.ker_vanish {Φ : Matrix (Fin n) (Fin n) ℂ → ℂ} (Z m : Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (hne : fderiv ℝ Φ (NormedSpace.exp (t • -Z) * m) (NormedSpace.exp (t • -Z) * -Z * m) ≠ 0) :
    NormedSpace.exp (t • -Z) * m ∈ tsupport Φ := by sorry
