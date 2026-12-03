-- Prove2me | Theorems.hex_2a.hex_60.Thm_Formalism_IndefR_SchurOrthogonalityAlt_foldr_gvT
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.foldr_gvT
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T17:10:30.094378+00:00
-- url     : https://prove2.me/theorems/2a603ef3-3e01-5a94-ada7-84007741a3a4
-- title:
--   Schur Orthogonality Alt: foldr gv T
-- statement:
--   The Schur Orthogonality Alt construction uses the foldr gv T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L318-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L318-L328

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

theorem Formalism.IndefR.SchurOrthogonalityAlt.foldr_gvT (M : DSModel V S) (τ : D.what₂.Tau) :
    ∀ (l : List (Matrix (Fin V.rank) (Fin V.rank) ℂ)), (∀ X ∈ l, X ∈ lieAt V τ) →
      ∀ Φ : Matrix (Fin V.rank) (Fin V.rank) ℂ → ℂ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
        ∃ Ψ : Matrix (Fin V.rank) (Fin V.rank) ℂ → ℂ, ContDiff ℝ ∞ Ψ ∧ HasCompactSupport Ψ ∧
          ∀ w, l.foldr (dRep (M.rep τ)) (gvT M τ Φ w) = gvT M τ Ψ w
  := by sorry
