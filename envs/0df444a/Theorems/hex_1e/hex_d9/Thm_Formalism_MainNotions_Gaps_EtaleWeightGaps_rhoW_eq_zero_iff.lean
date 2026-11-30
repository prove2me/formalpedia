-- Prove2me | Theorems.hex_1e.hex_d9.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_rhoW_eq_zero_iff
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.rhoW_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:58:50.222129+00:00
-- url     : https://prove2.me/theorems/1ed94f49-941c-55ec-91d2-6b3042b1ee93
-- title:
--   Etale Weight Gaps: rho W eq zero iff
-- statement:
--   The Etale Weight Gaps construction uses the rho W eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RestrictionEqZeroIffMemVanishingFiltration.lean#L607-L613
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RestrictionEqZeroIffMemVanishingFiltration.lean#L607-L613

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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.rhoW_eq_zero_iff (u : WeightFamilies.Wt D j) (a : ℕ) (f : ↥(Vw X la N u)) :
    rhoW X la w u a f = 0 ↔ (f : Rp X la N) ∈ Fil X la w u a := by sorry
