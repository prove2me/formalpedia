-- Prove2me | Theorems.hex_1e.hex_bf.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gvT_bd
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.gvT_bd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T12:18:43.184665+00:00
-- url     : https://prove2.me/theorems/1ebf5ce3-235a-5f9b-93d8-5f7018d6f65c
-- title:
--   Schur Orthogonality Alt: gv T bd
-- statement:
--   The Schur Orthogonality Alt construction uses the gv T bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L349-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L349-L362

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

theorem Formalism.IndefR.SchurOrthogonalityAlt.gvT_bd (M : DSModel V S) (τ : D.what₂.Tau) {Φ : Matrix (Fin V.rank) (Fin V.rank) ℂ → ℂ}
    (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ) {ℓ : M.H τ →ₗ[ℂ] ℂ}
    {L : List (List (Matrix (Fin V.rank) (Fin V.rank) ℂ))} {C c : ℝ}
    (hC : ∀ w, SmoothVec (lieAt V τ) (M.rep τ) w →
      ‖ℓ w‖ ≤ C * (L.map fun l => ‖l.foldr (dRep (M.rep τ)) w‖).sum)
    (hc : ∀ w, (L.map fun l => ‖l.foldr (dRep (M.rep τ)) (gvT M τ Φ w)‖).sum ≤ c * ‖w‖) (w : M.H τ) :
    ‖ℓ (gvT M τ Φ w)‖ ≤ |C| * c * ‖w‖ := by sorry
