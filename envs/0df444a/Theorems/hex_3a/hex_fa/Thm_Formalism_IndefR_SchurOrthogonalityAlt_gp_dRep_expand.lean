-- Prove2me | Theorems.hex_3a.hex_fa.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gp_dRep_expand
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.gp_dRep_expand
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:36:53.641194+00:00
-- url     : https://prove2.me/theorems/3afa44c0-16b8-5ea9-9f53-8018da1ba2a4
-- title:
--   Schur Orthogonality Alt: gp d Rep expand
-- statement:
--   The Schur Orthogonality Alt construction uses the gp d Rep expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/GvPairOfOrbitDerivCont.lean#L568-L578
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/GvPairOfOrbitDerivCont.lean#L568-L578

import Definitions.hex_38.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport
import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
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

theorem Formalism.IndefR.SchurOrthogonalityAlt.gp_dRep_expand {M : DSModel V S} {τ : D.what₂.Tau} {u : M.H τ}
    (hu : SmoothVec (lieAt V τ) (M.rep τ) u) {Y : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hY : Y ∈ lieAt V τ) :
    dRep (M.rep τ) Y u = ∑ j, (((Module.finBasis ℝ (gpTan V τ)).repr ⟨Y, hY⟩ j : ℝ) : ℂ) •
      dRep (M.rep τ) ((Module.finBasis ℝ (gpTan V τ)) j : Matrix (Fin V.rank) (Fin V.rank) ℂ) u := by sorry
