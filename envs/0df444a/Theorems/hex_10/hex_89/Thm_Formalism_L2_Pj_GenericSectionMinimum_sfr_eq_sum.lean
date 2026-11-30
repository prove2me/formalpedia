-- Prove2me | Theorems.hex_10.hex_89.Thm_Formalism_L2_Pj_GenericSectionMinimum_sfr_eq_sum
-- name    : Formalism.L2.Pj.GenericSectionMinimum.sfr_eq_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:38:43.620262+00:00
-- url     : https://prove2.me/theorems/1089a566-c3a1-5008-a4cc-4078e7fa0137
-- title:
--   Generic Section Minimum: sfr eq sum
-- statement:
--   The Generic Section Minimum construction uses the sfr eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SumT0MulRatioEqOne.lean#L263-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SumT0MulRatioEqOne.lean#L263-L274

import Definitions.hex_66.hex_f4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PowMapMemOfPowMulMem
import Definitions.hex_76.hex_1d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RestrictionEqZeroIffMemVanishingFiltration
import Definitions.hex_b5.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_SumT0MulRatioEqOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.GenericSectionMinimum
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain TensorProduct
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j)
  (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ)
variable {N} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL) (l : Fin N)

theorem Formalism.L2.Pj.GenericSectionMinimum.sfr_eq_sum (i : Fin (WeightFamilies.dimY D j)) : sfr X la w i.succ =
    ∑ k, algebraMap (Kp X la N) (Frac0 X la w) (algebraMap (Op X la N) (Kp X la N) (Tv X la N (i.succ, k))) * xr X la w k := by sorry
