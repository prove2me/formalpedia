-- Prove2me | Theorems.hex_21.hex_8e.Thm_P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasse_zero__f729528891d7
-- name    : P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasse_zero__f729528891d7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:21:45.62313+00:00
-- url     : https://prove2.me/theorems/218ec47f-56a0-5b2d-9afe-7842c4a6156b
-- title:
--   P2 M Formalism Main Notions Gaps Etale Weight Gaps hasse zero  f729528891d7: P2 M Formalism Main Notions Gaps Etale Weight Gaps hasse zero  f729528891d7
-- statement:
--   The P2 M Formalism Main Notions Gaps Etale Weight Gaps hasse zero  f729528891d7 construction uses the P2 M Formalism Main Notions Gaps Etale Weight Gaps hasse zero  f729528891d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L776-L776
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L776-L776

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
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

theorem P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasse_zero__f729528891d7 : hasse X la w 0 = LinearMap.id := by sorry

alias «Formalism».«MainNotions».«Gaps».«EtaleWeightGaps».«hasse_zero'» := P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasse_zero__f729528891d7
