-- Prove2me | Theorems.hex_09.hex_b2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseOp_mul
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.hasseOp_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:58:26.535172+00:00
-- url     : https://prove2.me/theorems/09b27c4a-eaa0-5265-8df9-acb9a8f71da5
-- title:
--   Etale Weight Gaps: hasse Op mul
-- statement:
--   The Etale Weight Gaps construction uses the hasse Op mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L559-L560
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L559-L560

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
open Finset.HasAntidiagonal
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ)
variable {N}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.hasseOp_mul (β : Idx D j N →₀ ℕ) (x y : Op X la N) : hasseOp X la N β (x * y) =
    ∑ q ∈ antidiagonal β, hasseOp X la N q.1 x * hasseOp X la N q.2 y := by sorry
