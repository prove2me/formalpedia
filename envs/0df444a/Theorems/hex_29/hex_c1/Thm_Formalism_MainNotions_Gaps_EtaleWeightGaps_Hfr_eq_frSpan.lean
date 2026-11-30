-- Prove2me | Theorems.hex_29.hex_c1.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Hfr_eq_frSpan
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Hfr_eq_frSpan
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:57:56.453549+00:00
-- url     : https://prove2.me/theorems/29c183a2-c5bd-5bf2-b431-ce7612ce1cd0
-- title:
--   Etale Weight Gaps: Hfr eq fr Span
-- statement:
--   The Etale Weight Gaps construction uses the Hfr eq fr Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RestrictionEqZeroIffMemVanishingFiltration.lean#L169-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RestrictionEqZeroIffMemVanishingFiltration.lean#L169-L170

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_76.hex_1d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RestrictionEqZeroIffMemVanishingFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Hfr_eq_frSpan (u : WeightFamilies.Wt D j) :
    Hfr X la w u = frSpan (sec X la w 0) (Lw X la w) fun k => Vw X la N (addL u wL k) := by sorry
