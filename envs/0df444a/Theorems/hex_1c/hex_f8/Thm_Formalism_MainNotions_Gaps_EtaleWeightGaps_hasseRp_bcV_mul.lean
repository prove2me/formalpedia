-- Prove2me | Theorems.hex_1c.hex_f8.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseRp_bcV_mul
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.hasseRp_bcV_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:58:29.866252+00:00
-- url     : https://prove2.me/theorems/1cf8a853-ba5f-5fba-a27d-0279ed857e88
-- title:
--   Etale Weight Gaps: hasse Rp bc V mul
-- statement:
--   The Etale Weight Gaps construction uses the hasse Rp bc V mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L665-L666
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L665-L666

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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.hasseRp_bcV_mul (β : Idx D j N →₀ ℕ) (v : X.Vl la) (x : Rp X la N) :
    hasseRp X la N β (bcV X la N v * x) = bcV X la N v * hasseRp X la N β x := by sorry
