-- Prove2me | Theorems.hex_00.hex_d1.Thm_Formalism_IndefR_SchurOrthogonalityAlt_sum_gvT_le
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.sum_gvT_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T12:19:33.134155+00:00
-- url     : https://prove2.me/theorems/00d10f86-4ccd-5116-97ae-a960ed2330b4
-- title:
--   Schur Orthogonality Alt: sum gv T le
-- statement:
--   The Schur Orthogonality Alt construction uses the sum gv T le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L337-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L337-L347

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
attribute [local instance] Formalism.BasicNotions.Host.cmStar Matrix.normedAddCommGroup Matrix.normedSpace
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}

theorem Formalism.IndefR.SchurOrthogonalityAlt.sum_gvT_le (M : DSModel V S) (τ : D.what₂.Tau) {Φ : Matrix (Fin V.rank) (Fin V.rank) ℂ → ℂ}
    (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ) :
    ∀ (L : List (List (Matrix (Fin V.rank) (Fin V.rank) ℂ))), (∀ l ∈ L, ∀ X ∈ l, X ∈ lieAt V τ) →
      ∃ c : ℝ, ∀ w, (L.map fun l => ‖l.foldr (dRep (M.rep τ)) (gvT M τ Φ w)‖).sum ≤ c * ‖w‖
  := by sorry
