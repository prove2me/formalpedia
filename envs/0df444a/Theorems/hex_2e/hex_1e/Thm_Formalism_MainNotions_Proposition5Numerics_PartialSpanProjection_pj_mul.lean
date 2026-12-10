-- Prove2me | Theorems.hex_2e.hex_1e.Thm_Formalism_MainNotions_Proposition5Numerics_PartialSpanProjection_pj_mul
-- name    : Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection.pj_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T18:46:48.813327+00:00
-- url     : https://prove2.me/theorems/2e1eddf0-8631-5b8b-9ab4-806d80948144
-- title:
--   Partial Span Projection: pj mul
-- statement:
--   The Partial Span Projection construction uses the pj mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ProjectionMemPartialSpan.lean#L125-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ProjectionMemPartialSpan.lean#L125-L140

import Definitions.hex_2b.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDefs
import Definitions.hex_f9.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ProjectionMemPartialSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection
variable {O : Type} [CommRing O] {σ : Type}
variable {ι : Type} (π : σ → ι)

theorem Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection.pj_mul (j : ι) (q : MvPolynomial σ O →ₗ[O] MvPolynomial σ O) {A M : MvPolynomial σ O}
    (hA : A ∈ supported O {v | π v = j}) (hM : M ∈ supported O {v | π v ≠ j}) :
    pj π j q (A * M) = q A * M := by sorry
