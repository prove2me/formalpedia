-- Prove2me | Theorems.hex_3a.hex_6e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_exists_zChoice
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.exists_zChoice
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:31:22.082645+00:00
-- url     : https://prove2.me/theorems/3a6e4b68-628f-50ae-aa01-b0bda28ef5cd
-- title:
--   Etale Weight Gaps: exists z Choice
-- statement:
--   The Etale Weight Gaps construction uses the exists z Choice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ExistsGlobalFamilyZeroChoice.lean#L138-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ExistsGlobalFamilyZeroChoice.lean#L138-L197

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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.exists_zChoice (X : PJ D B P j) (ka wL wF : WeightFamilies.Wt D j) (T : ℕ)
    (hwt : SizeBoundsAlt.wtIter wadd wL (X.wF0 wL wF) (a0 D j T) = ka) {N : ℕ} (w : Fin N → B.Cusp j wL)
    (Sh : Finset (B.Cusp j (X.wF0 wL wF))) :
    ∃ (rz : ℕ) (alz : Fin rz → Fin (WeightFamilies.dimY D j) → ℕ) (th0 : Fin rz → B.Cusp j (X.wF0 wL wF))
      (zc : Fin rz → ((Fin (WeightFamilies.dimY D j + 1) × Fin N) →₀ ℕ) →₀ B.Cusp j ka),
      (∀ k, ∑ i, alz k i = a0 D j T) ∧ (∀ k, th0 k ∈ Sh) ∧
      (∀ k β, X.inc ka (zc k β) = (SizeBoundsAlt.zPoly X w (alz k) (th0 k)).coeff β) ∧
      (∃ φ : Fin rz → B.Cusp j ka →ₗ[B.KO] B.KO, SizeBoundsAlt.detPoly φ zc ≠ 0) ∧
      ∀ la : HeightOneSpectrum (𝓞 B.KO),
        Submodule.span (Kp X la N)
            {v | ∃ (al : Fin (WeightFamilies.dimY D j) → ℕ) (θ : B.Cusp j (X.wF0 wL wF)), ∑ i, al i = a0 D j T ∧
              θ ∈ Submodule.span B.KO (Sh : Set (B.Cusp j (X.wF0 wL wF))) ∧
              v = secPow X la w al * emb X la N (X.inc _ θ)} ≤
          Submodule.span (Kp X la N)
            (Set.range fun k => secPow X la w (alz k) * emb X la N (X.inc _ (th0 k))) := by sorry
