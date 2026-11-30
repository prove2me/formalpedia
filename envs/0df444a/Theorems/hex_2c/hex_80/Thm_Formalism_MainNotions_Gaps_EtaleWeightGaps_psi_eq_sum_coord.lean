-- Prove2me | Theorems.hex_2c.hex_80.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_psi_eq_sum_coord
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.psi_eq_sum_coord
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:03:23.5794+00:00
-- url     : https://prove2.me/theorems/2c80acd8-876e-5d2e-a263-428885f6ad2b
-- title:
--   Etale Weight Gaps: psi eq sum coord
-- statement:
--   The Etale Weight Gaps construction uses the psi eq sum coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ExistsGlobalFamilyZeroChoice.lean#L90-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ExistsGlobalFamilyZeroChoice.lean#L90-L111

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_4c.hex_09.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IteratedWeightAtVanishingOrder
import Definitions.hex_c9.hex_d8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WedgeDetNz
import Definitions.hex_57.hex_0e.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsGlobalFamilyZeroChoice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ)

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.psi_eq_sum_coord (ka : WeightFamilies.Wt D j) {d : ℕ} (b : Basis (Fin d) B.KO (B.Cusp j ka))
    (p : MvPolynomial (Idx D j N) X.Forms) (zc : (Idx D j N →₀ ℕ) →₀ B.Cusp j ka)
    (h : ∀ β, X.inc ka (zc β) = p.coeff β) :
    psi X la N p = ∑ l, jF X la N (SizeBoundsAlt.polyOf (b.coord l) zc) • emb X la N (X.inc ka (b l)) := by sorry
