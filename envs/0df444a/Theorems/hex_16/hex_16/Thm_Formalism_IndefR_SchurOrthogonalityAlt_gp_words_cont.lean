-- Prove2me | Theorems.hex_16.hex_16.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gp_words_cont
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.gp_words_cont
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:36:17.994209+00:00
-- url     : https://prove2.me/theorems/161602f6-2c38-5f00-8265-a80f1bebc34f
-- title:
--   Schur Orthogonality Alt: gp words cont
-- statement:
--   The Schur Orthogonality Alt construction uses the gp words cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/GvPairOfOrbitDerivCont.lean#L604-L636
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/GvPairOfOrbitDerivCont.lean#L604-L636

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

theorem Formalism.IndefR.SchurOrthogonalityAlt.gp_words_cont {Ω : Type*} [TopologicalSpace Ω] (M : DSModel V S) (τ : D.what₂.Tau)
    (ls : List (Ω → Matrix (Fin V.rank) (Fin V.rank) ℂ)) :
    (∀ Y ∈ ls, Continuous Y) → (∀ Y ∈ ls, ∀ p, Y p ∈ lieAt V τ) →
      ∀ u : M.H τ, SmoothVec (lieAt V τ) (M.rep τ) u →
        Continuous fun p => (ls.map fun Y => Y p).foldr (dRep (M.rep τ)) u := by sorry
