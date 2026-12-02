-- Prove2me | Theorems.hex_18.hex_e8.Thm_Formalism_IndefR_SchurOrthogonalityAlt_expS_entry_hasDerivAt
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.expS_entry_hasDerivAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T12:18:42.475169+00:00
-- url     : https://prove2.me/theorems/18e89203-854b-55cc-b9b8-13ec2349e30c
-- title:
--   Schur Orthogonality Alt: exp S entry has Deriv At
-- statement:
--   The Schur Orthogonality Alt construction uses the exp S entry has Deriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L58-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L58-L63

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
open scoped Matrix.Norms.Operator

theorem Formalism.IndefR.SchurOrthogonalityAlt.expS_entry_hasDerivAt (Z : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) (i j : Fin n) :
    HasDerivAt (fun u : ℝ => (NormedSpace.exp (u • Z)) i j) ((NormedSpace.exp (t • Z) * Z) i j) t := by sorry
