-- Prove2me | Theorems.hex_3b.hex_01.Thm_P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_pdLc_mk__527879e8d259
-- name    : P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_pdLc_mk__527879e8d259
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:23:00.460492+00:00
-- url     : https://prove2.me/theorems/3b0186bb-55bc-580c-a50c-04e3f1138520
-- title:
--   P2 M Formalism Main Notions Gaps Etale Weight Gaps pd Lc mk  527879e8d259: P2 M Formalism Main Notions Gaps Etale Weight Gaps pd Lc mk  527879e8d259
-- statement:
--   The P2 M Formalism Main Notions Gaps Etale Weight Gaps pd Lc mk  527879e8d259 construction uses the P2 M Formalism Main Notions Gaps Etale Weight Gaps pd Lc mk  527879e8d259 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L864-L873
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L864-L873

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
open Finset.HasAntidiagonal
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)

theorem P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_pdLc_mk__527879e8d259 (p : Idx D j N) (x : Rp X la N) (s : Submonoid.powers (sec X la w 0)) :
    algebraMap (Rp X la N) (Lc X la w) (s * s) * pdLc X la w p (IsLocalization.mk' (Lc X la w) x s) =
      algebraMap (Rp X la N) (Lc X la w) (s * pdRp X la N p x - x * pdRp X la N p s) := by sorry

alias «Formalism».«MainNotions».«Gaps».«EtaleWeightGaps».«pdLc_mk'» := P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_pdLc_mk__527879e8d259
