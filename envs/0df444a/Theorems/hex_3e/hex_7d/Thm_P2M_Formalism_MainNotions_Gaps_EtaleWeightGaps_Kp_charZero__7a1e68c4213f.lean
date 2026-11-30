-- Prove2me | Theorems.hex_3e.hex_7d.Thm_P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Kp_charZero__7a1e68c4213f
-- name    : P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Kp_charZero__7a1e68c4213f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:03:56.993687+00:00
-- url     : https://prove2.me/theorems/3e7d0348-1120-53ac-853e-07c1a531b26a
-- title:
--   P2 M Formalism Main Notions Gaps Etale Weight Gaps Kp char Zero  7a1e68c4213f: P2 M Formalism Main Notions Gaps Etale Weight Gaps Kp char Zero  7a1e68c4213f
-- statement:
--   The P2 M Formalism Main Notions Gaps Etale Weight Gaps Kp char Zero  7a1e68c4213f construction uses the P2 M Formalism Main Notions Gaps Etale Weight Gaps Kp char Zero  7a1e68c4213f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ExistsCoeffOfMemSpan.lean#L293-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ExistsCoeffOfMemSpan.lean#L293-L295

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_9d.hex_6b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseJidPow
import Definitions.hex_09.hex_1c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsCoeffOfMemSpan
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
open MvPolynomial
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
  (wF : WeightFamilies.Wt D j) (T : ℕ)

theorem P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Kp_charZero__7a1e68c4213f : CharZero (Kp X la N) := by sorry

alias «Formalism».«MainNotions».«Gaps».«EtaleWeightGaps».«Kp_charZero'» := P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Kp_charZero__7a1e68c4213f
