-- Prove2me | Theorems.hex_11.hex_19.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_zFam_linearIndependent
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.zFam_linearIndependent
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:00:24.319316+00:00
-- url     : https://prove2.me/theorems/1119a174-4f49-5a10-914e-78b5c4293e5a
-- title:
--   Etale Weight Gaps: z Fam linear Independent
-- statement:
--   The Etale Weight Gaps construction uses the z Fam linear Independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ExistsGlobalFamilyZeroChoice.lean#L234-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ExistsGlobalFamilyZeroChoice.lean#L234-L275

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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.zFam_linearIndependent (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N ρ : ℕ} {wL w0 : WeightFamilies.Wt D j}
    (w : Fin N → B.Cusp j wL) (ka : WeightFamilies.Wt D j) (al : Fin ρ → Fin (WeightFamilies.dimY D j) → ℕ) (th : Fin ρ → B.Cusp j w0)
    (zc : Fin ρ → (Idx D j N →₀ ℕ) →₀ B.Cusp j ka)
    (hzc : ∀ k β, X.inc ka (zc k β) = (SizeBoundsAlt.zPoly X w (al k) (th k)).coeff β)
    (hdet : ∃ φ : Fin ρ → B.Cusp j ka →ₗ[B.KO] B.KO, SizeBoundsAlt.detPoly φ zc ≠ 0) :
    LinearIndependent (Kp X la N) fun k => secPow X la w (al k) * emb X la N (X.inc w0 (th k)) := by sorry
