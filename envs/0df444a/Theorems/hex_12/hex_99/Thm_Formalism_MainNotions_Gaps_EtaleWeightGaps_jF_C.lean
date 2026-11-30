-- Prove2me | Theorems.hex_12.hex_99.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_jF_C
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.jF_C
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:02:06.082266+00:00
-- url     : https://prove2.me/theorems/129951c0-616e-5803-a4ec-74e0e4f1961a
-- title:
--   Etale Weight Gaps: j F C
-- statement:
--   The Etale Weight Gaps construction uses the j F C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/IteratedWeightAtVanishingOrder.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/IteratedWeightAtVanishingOrder.lean#L24-L26

import Definitions.hex_d5.hex_2a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SectionMonomialGenerators
import Definitions.hex_4c.hex_09.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IteratedWeightAtVanishingOrder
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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.jF_C (a : B.KO) :
    jF X la N (MvPolynomial.C a) = algebraMap (X.Kl la) (Kp X la N) (algebraMap B.KO (X.Kl la) a) := by sorry
