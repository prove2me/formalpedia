-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.jF_C_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:52:13.51011+00:00
-- url     : https://prove2.me/submissions/8c790fda-3038-4031-bb3c-cfd5a91f8fa4

import Definitions.hex_d5.hex_2a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SectionMonomialGenerators
import Definitions.hex_4c.hex_09.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IteratedWeightAtVanishingOrder
import Theorems.hex_12.hex_99.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_jF_C
import Theorems.hex_16.hex_c9.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_val_algebraMap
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
theorem _root_.solution (a : B.KO) (ha : la.valuation B.KO a ≤ 1) :
    jF X la N (MvPolynomial.C a) ∈ Set.range (algebraMap (Op X la N) (Kp X la N)) := by
  have hm : algebraMap B.KO (X.Kl la) a ∈ la.adicCompletionIntegers B.KO := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, val_algebraMap]; exact ha
  refine ⟨algebraMap (X.Ol la) (Op X la N) ⟨_, hm⟩, ?_⟩
  rw [jF_C, ← IsScalarTower.algebraMap_apply (X.Ol la) (Op X la N) (Kp X la N),
    IsScalarTower.algebraMap_apply (X.Ol la) (X.Kl la) (Kp X la N)]
  rfl
end Formalism.MainNotions.Gaps.EtaleWeightGaps
