-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.exists_zChoice_addL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:14:18.482774+00:00
-- url     : https://prove2.me/submissions/54df5336-88cd-4023-9c49-5351b6e11633

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_4c.hex_09.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IteratedWeightAtVanishingOrder
import Definitions.hex_c9.hex_d8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WedgeDetNz
import Definitions.hex_57.hex_0e.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsGlobalFamilyZeroChoice
import Theorems.hex_3a.hex_6e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_exists_zChoice
import Theorems.hex_58.hex_a3.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_iterated_weight_at_vanishingOrder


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
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (X : PJ D B P j) (wL wF : WeightFamilies.Wt D j) (T : ℕ) (hDT : WeightFamilies.dimY D j ≤ T) {N : ℕ}
    (w : Fin N → B.Cusp j wL) (Sh : Finset (B.Cusp j (X.wF0 wL wF))) :
    ∃ (rz : ℕ) (alz : Fin rz → Fin (WeightFamilies.dimY D j) → ℕ) (th0 : Fin rz → B.Cusp j (X.wF0 wL wF))
      (zc : Fin rz → ((Fin (WeightFamilies.dimY D j + 1) × Fin N) →₀ ℕ) →₀ B.Cusp j (addL wF wL T)),
      (∀ k, ∑ i, alz k i = a0 D j T) ∧ (∀ k, th0 k ∈ Sh) ∧
      (∀ k β, X.inc _ (zc k β) = (SizeBoundsAlt.zPoly X w (alz k) (th0 k)).coeff β) ∧
      (∃ φ : Fin rz → B.Cusp j (addL wF wL T) →ₗ[B.KO] B.KO, SizeBoundsAlt.detPoly φ zc ≠ 0) ∧
      ∀ la : HeightOneSpectrum (𝓞 B.KO),
        Submodule.span (Kp X la N)
            {v | ∃ (al : Fin (WeightFamilies.dimY D j) → ℕ) (θ : B.Cusp j (X.wF0 wL wF)), ∑ i, al i = a0 D j T ∧
              θ ∈ Submodule.span B.KO (Sh : Set (B.Cusp j (X.wF0 wL wF))) ∧
              v = secPow X la w al * emb X la N (X.inc _ θ)} ≤
          Submodule.span (Kp X la N)
            (Set.range fun k => secPow X la w (alz k) * emb X la N (X.inc _ (th0 k))) :=
  exists_zChoice X (addL wF wL T) wL wF T (iterated_weight_at_vanishingOrder X wL wF T hDT) w Sh
end Formalism.MainNotions.Gaps.EtaleWeightGaps
