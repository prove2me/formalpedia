-- Prove2me | Theorems.hex_22.hex_f6.Thm_Formalism_IndefR_SchurOrthogonalityAlt_foldr_gvT_le
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.foldr_gvT_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T12:18:41.706531+00:00
-- url     : https://prove2.me/theorems/22f6aa0d-1656-5a23-8dc2-8afb37c78350
-- title:
--   Schur Orthogonality Alt: foldr gv T le
-- statement:
--   The Schur Orthogonality Alt construction uses the foldr gv T le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L330-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L330-L335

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

theorem Formalism.IndefR.SchurOrthogonalityAlt.foldr_gvT_le (M : DSModel V S) (τ : D.what₂.Tau) {Φ : Matrix (Fin V.rank) (Fin V.rank) ℂ → ℂ}
    (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ) (l : List (Matrix (Fin V.rank) (Fin V.rank) ℂ))
    (hl : ∀ X ∈ l, X ∈ lieAt V τ) :
    ∃ c : ℝ, ∀ w, ‖l.foldr (dRep (M.rep τ)) (gvT M τ Φ w)‖ ≤ c * ‖w‖ := by sorry
