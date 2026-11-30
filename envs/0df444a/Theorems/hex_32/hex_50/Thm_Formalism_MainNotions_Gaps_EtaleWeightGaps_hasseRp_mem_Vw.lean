-- Prove2me | Theorems.hex_32.hex_50.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseRp_mem_Vw
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.hasseRp_mem_Vw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:38:20.94176+00:00
-- url     : https://prove2.me/theorems/3250be8a-835f-5e43-a751-b9ec55f4a05c
-- title:
--   Etale Weight Gaps: hasse Rp mem Vw
-- statement:
--   The Etale Weight Gaps construction uses the hasse Rp mem Vw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L728-L733
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L728-L733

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
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.hasseRp_mem_Vw {u : WeightFamilies.Wt D j} {x : Rp X la N} (hx : x ∈ Vw X la N u) (β : Idx D j N →₀ ℕ) :
    hasseRp X la N β x ∈ Vw X la N u := by sorry
