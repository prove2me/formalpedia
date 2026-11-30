-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.jK_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:52:18.783253+00:00
-- url     : https://prove2.me/submissions/3eacf1af-57f4-4dbc-86a9-26fe785e1697

import Definitions.hex_d5.hex_2a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SectionMonomialGenerators
import Definitions.hex_4c.hex_09.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IteratedWeightAtVanishingOrder
import Theorems.hex_51.hex_df.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_jK_C
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (q : Pol X la N) : jK X la N (MvPolynomial.map (algebraMap (X.Ol la) (X.Kl la)) q) =
    algebraMap (Op X la N) (Kp X la N) (algebraMap (Pol X la N) (Op X la N) q) := by
  have h : (jK X la N).comp (MvPolynomial.map (algebraMap (X.Ol la) (X.Kl la))) =
      (algebraMap (Op X la N) (Kp X la N)).comp (algebraMap (Pol X la N) (Op X la N)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_C, jK_C,
        ← IsScalarTower.algebraMap_apply (X.Ol la) (X.Kl la) (Kp X la N), ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply (X.Ol la) (Pol X la N) (Op X la N),
        ← IsScalarTower.algebraMap_apply (X.Ol la) (Op X la N) (Kp X la N)]
    · intro p
      rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_X]
      unfold jK; rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]; rfl
  exact RingHom.congr_fun h q
end Formalism.MainNotions.Gaps.EtaleWeightGaps
